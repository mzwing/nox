use std::io::{self, BufRead, Write};

use serde_json::{Map, Value};

pub(crate) const PARSE_ERROR: i32 = -32700;
pub(crate) const INVALID_REQUEST: i32 = -32600;
pub(crate) const METHOD_NOT_FOUND: i32 = -32601;
pub(crate) const INVALID_PARAMS: i32 = -32602;
pub(crate) const SERVER_NOT_INITIALIZED: i32 = -32002;
pub(crate) const REQUEST_CANCELLED: i32 = -32800;
pub(crate) const CONTENT_MODIFIED: i32 = -32801;
pub(crate) const MAX_HEADER_LINE_BYTES: usize = 8 * 1024;
pub(crate) const MAX_HEADERS: usize = 32;
pub(crate) const MAX_FRAME_BODY_BYTES: usize = 64 * 1024 * 1024;

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Frame {
    Message(String),
    Malformed(String),
    EndOfInput,
}

enum HeaderLineStatus {
    Eof,
    Line,
    TooLong,
}

fn read_bounded_header_line<R: BufRead>(reader: &mut R, buf: &mut Vec<u8>) -> HeaderLineStatus {
    buf.clear();
    let mut too_long = false;
    loop {
        let available = match reader.fill_buf() {
            Ok([]) | Err(_) => return HeaderLineStatus::Eof,
            Ok(bytes) => bytes,
        };
        if let Some(nl) = available.iter().position(|&byte| byte == b'\n') {
            let take = nl + 1;
            if !too_long && buf.len() + take <= MAX_HEADER_LINE_BYTES {
                buf.extend_from_slice(&available[..take]);
                reader.consume(take);
                return HeaderLineStatus::Line;
            }
            reader.consume(take);
            return HeaderLineStatus::TooLong;
        }
        let len = available.len();
        if !too_long {
            if buf.len() + len <= MAX_HEADER_LINE_BYTES {
                buf.extend_from_slice(available);
            } else {
                too_long = true;
                buf.clear();
            }
        }
        reader.consume(len);
    }
}

fn drain_exact<R: BufRead>(reader: &mut R, count: usize) -> bool {
    use std::io::Read;

    let target = count as u64;
    matches!(io::copy(&mut Read::take(reader, target), &mut io::sink()), Ok(read) if read == target)
}

pub(crate) fn read_frame<R: BufRead>(reader: &mut R) -> Frame {
    let mut length: Option<usize> = None;
    let mut malformed: Option<&'static str> = None;
    let mut started = false;
    let mut header_count = 0_usize;
    let mut line_bytes = Vec::new();

    loop {
        match read_bounded_header_line(reader, &mut line_bytes) {
            HeaderLineStatus::Eof => return Frame::EndOfInput,
            HeaderLineStatus::TooLong => {
                started = true;
                malformed.get_or_insert("header line exceeds maximum length");
            }
            HeaderLineStatus::Line => match std::str::from_utf8(&line_bytes) {
                Ok(raw_line) if raw_line.trim().is_empty() => break,
                Ok(raw_line) => {
                    started = true;
                    if let Some((name, value)) = raw_line.trim().split_once(':')
                        && name.trim().eq_ignore_ascii_case("content-length")
                    {
                        match value.trim().parse::<usize>() {
                            Ok(count) if count > MAX_FRAME_BODY_BYTES => {
                                malformed
                                    .get_or_insert("Content-Length exceeds maximum frame size");
                            }
                            Ok(count) if length.is_some_and(|prev| prev != count) => {
                                malformed.get_or_insert("conflicting Content-Length headers");
                            }
                            Ok(count) => length = Some(count),
                            Err(_) => {
                                malformed.get_or_insert("missing or invalid Content-Length header");
                            }
                        }
                    }
                }
                Err(_) => {
                    started = true;
                    malformed.get_or_insert("invalid UTF-8 header");
                }
            },
        }
        header_count += 1;
        if header_count > MAX_HEADERS {
            return Frame::Malformed("too many headers".to_owned());
        }
    }

    if let Some(reason) = malformed {
        if let Some(len) = length
            && len <= MAX_FRAME_BODY_BYTES
            && !drain_exact(reader, len)
        {
            return Frame::EndOfInput;
        }
        return Frame::Malformed(reason.to_owned());
    }

    let Some(content_length) = length else {
        if !started {
            return Frame::Malformed("empty header".to_owned());
        }
        return Frame::Malformed("missing or invalid Content-Length header".to_owned());
    };

    if content_length == 0 {
        return Frame::Message(String::new());
    }

    let mut body = vec![0_u8; content_length];
    if reader.read_exact(&mut body).is_err() {
        return Frame::EndOfInput;
    }

    String::from_utf8(body).map_or_else(
        |_| Frame::Malformed("invalid UTF-8 message body".to_owned()),
        Frame::Message,
    )
}

pub(crate) fn queue_message<W: Write>(writer: &mut W, message: &Value) -> io::Result<()> {
    let body = serde_json::to_string(message).map_err(io::Error::other)?;
    write!(writer, "Content-Length: {}\r\n\r\n{body}", body.len())
}

pub(crate) fn write_message<W: Write>(writer: &mut W, message: &Value) -> io::Result<()> {
    queue_message(writer, message)?;
    writer.flush()
}

pub(crate) fn make_response(id: Value, result: Value) -> Value {
    let mut map = Map::new();
    map.insert("jsonrpc".to_owned(), Value::String("2.0".to_owned()));
    map.insert("id".to_owned(), id);
    map.insert("result".to_owned(), result);
    Value::Object(map)
}

pub(crate) fn make_error(id: Value, code: i32, message: &str) -> Value {
    let mut err = Map::new();
    err.insert("code".to_owned(), Value::from(code));
    err.insert("message".to_owned(), Value::String(message.to_owned()));

    let mut map = Map::new();
    map.insert("jsonrpc".to_owned(), Value::String("2.0".to_owned()));
    map.insert("id".to_owned(), id);
    map.insert("error".to_owned(), Value::Object(err));
    Value::Object(map)
}

pub(crate) fn make_notification(method: &str, params: Value) -> Value {
    let mut map = Map::new();
    map.insert("jsonrpc".to_owned(), Value::String("2.0".to_owned()));
    map.insert("method".to_owned(), Value::String(method.to_owned()));
    map.insert("params".to_owned(), params);
    Value::Object(map)
}

pub(crate) fn make_request(id: i64, method: &str, params: Value) -> Value {
    let mut map = Map::new();
    map.insert("jsonrpc".to_owned(), Value::String("2.0".to_owned()));
    map.insert("id".to_owned(), Value::from(id));
    map.insert("method".to_owned(), Value::String(method.to_owned()));
    map.insert("params".to_owned(), params);
    Value::Object(map)
}

pub(crate) fn id_key(id: &Value) -> String {
    match id {
        Value::Number(num) => format!("n:{num}"),
        Value::String(text) => format!("s:{text}"),
        Value::Null => "null".to_owned(),
        other => format!("o:{other}"),
    }
}

#[cfg(test)]
mod tests {
    use std::io::BufReader;

    use super::*;

    #[test]
    fn reads_valid_and_rejects_oversized_or_too_many_headers() {
        let valid = b"Content-Length: 2\r\n\r\n{}";
        assert_eq!(
            read_frame(&mut BufReader::new(&valid[..])),
            Frame::Message("{}".to_owned())
        );

        let oversized_len = format!("Content-Length: {}\r\n\r\n", MAX_FRAME_BODY_BYTES + 1);
        assert!(matches!(
            read_frame(&mut BufReader::new(oversized_len.as_bytes())),
            Frame::Malformed(_)
        ));

        let mut long_header = format!(
            "X-Pad: {}\r\nContent-Length: 2\r\n\r\n{{}}",
            "a".repeat(MAX_HEADER_LINE_BYTES + 64)
        );
        long_header.push_str("Content-Length: 2\r\n\r\n[]");
        let mut frame_reader = BufReader::new(long_header.as_bytes());
        assert!(matches!(read_frame(&mut frame_reader), Frame::Malformed(_)));
        assert_eq!(
            read_frame(&mut frame_reader),
            Frame::Message("[]".to_owned())
        );

        let exact_max_headers = format!(
            "{}Content-Length: 2\r\n\r\n{{}}",
            "X-Header: v\r\n".repeat(MAX_HEADERS - 1)
        );
        assert_eq!(
            read_frame(&mut BufReader::new(exact_max_headers.as_bytes())),
            Frame::Message("{}".to_owned())
        );

        let too_many = format!("{}\r\n", "X-Header: v\r\n".repeat(MAX_HEADERS + 1));
        assert!(matches!(
            read_frame(&mut BufReader::new(too_many.as_bytes())),
            Frame::Malformed(_)
        ));

        assert_eq!(
            read_frame(&mut BufReader::new(&b"Content-Length: 2\r\n\r\n{"[..])),
            Frame::EndOfInput
        );
    }
}

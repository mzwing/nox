//! File URIs and UTF-8 / UTF-16 position helpers, ported from `tools/lspserver.nra`

pub use nox_project::textops::{
    clean_owned_path, clean_path_key, clean_windows_path, strip_verbatim_drive,
};
pub use nox_syntax::line_index::{PositionEncoding, count_units, offset_at};

const HEX_DIGITS: &[u8; 16] = b"0123456789ABCDEF";

const fn get_hex_value(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'A'..=b'F' => Some(byte - b'A' + 10),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        _ => None,
    }
}

fn read_escaped_byte(text: &[u8], index: usize) -> Option<u8> {
    if index + 2 >= text.len() || text[index] != b'%' {
        return None;
    }
    Some(get_hex_value(text[index + 1])? * 16 + get_hex_value(text[index + 2])?)
}

/// The code point of the escapes at `index` and the index after them
fn read_escaped_char(text: &[u8], index: usize) -> Option<(u32, usize)> {
    let first = read_escaped_byte(text, index)?;
    if first < 128 {
        return Some((u32::from(first), index + 3));
    }
    let (mut code_point, extra) = match first {
        240..248 => (u32::from(first - 240), 3),
        224.. => (u32::from(first - 224), 2),
        192.. => (u32::from(first - 192), 1),
        _ => return None,
    };
    let mut next = index + 3;
    for _ in 0..extra {
        let continuation = read_escaped_byte(text, next)?;
        if !(128..192).contains(&continuation) {
            return None;
        }
        code_point = code_point * 64 + u32::from(continuation - 128);
        next += 3;
    }
    Some((code_point, next))
}

fn decode_percent(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut decoded = String::with_capacity(text.len());
    let mut run_start = 0;
    let mut index = 0;
    while index < bytes.len() {
        if bytes[index] == b'%'
            && let Some((code_point, next)) = read_escaped_char(bytes, index)
            && let Some(character) = char::from_u32(code_point)
        {
            decoded.push_str(&text[run_start..index]);
            decoded.push(character);
            index = next;
            run_start = next;
            continue;
        }
        index += 1;
    }
    decoded.push_str(&text[run_start..]);
    decoded
}

/// The path of a `file://` URI, or `None` for any other scheme
#[must_use]
pub fn uri_to_path(uri: &str) -> Option<String> {
    let mut rest = uri.strip_prefix("file://")?;
    if !rest.starts_with('/') {
        // A host name before the path (`file://localhost/a`) is dropped
        rest = &rest[rest.find('/')?..];
    }
    let path = decode_percent(rest);
    if path.contains('\0') {
        return None;
    }
    let bytes = path.as_bytes();
    if cfg!(windows)
        && bytes.len() >= 3
        && bytes[0] == b'/'
        && bytes[1].is_ascii_alphabetic()
        && bytes[2] == b':'
        && (bytes.len() == 3 || bytes[3] == b'/')
    {
        return Some(path[1..].to_owned());
    }
    Some(path)
}

/// Encodes a filesystem path as a percent-escaped `file://` URI
#[must_use]
pub fn path_to_uri(path: &str) -> String {
    let path = strip_verbatim_drive(path);
    let bytes = path.as_bytes();
    let has_drive =
        cfg!(windows) && bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':';
    let mut uri = String::with_capacity(path.len() + if has_drive { 8 } else { 7 });
    uri.push_str(if has_drive { "file:///" } else { "file://" });
    for (index, &raw) in bytes.iter().enumerate() {
        let byte = if cfg!(windows) && raw == b'\\' {
            b'/'
        } else {
            raw
        };
        if byte.is_ascii_alphanumeric()
            || matches!(byte, b'-' | b'.' | b'/' | b'_' | b'~')
            || (has_drive && index == 1)
        {
            uri.push(char::from(byte));
        } else {
            uri.push('%');
            uri.push(char::from(HEX_DIGITS[usize::from(byte / 16)]));
            uri.push(char::from(HEX_DIGITS[usize::from(byte % 16)]));
        }
    }
    uri
}

#[cfg(test)]
mod tests {
    use super::{PositionEncoding, count_units, offset_at, path_to_uri, uri_to_path};

    #[test]
    fn round_trips_escaped_paths() {
        let path = "/tmp/a b/é😀.nra";
        let uri = path_to_uri(path);
        assert_eq!(
            uri, "file:///tmp/a%20b/%C3%A9%F0%9F%98%80.nra",
            "escaped uri"
        );
        assert_eq!(uri_to_path(&uri).as_deref(), Some(path), "decoded path");
    }

    #[test]
    fn keeps_invalid_escapes_and_drops_hosts() {
        assert_eq!(
            uri_to_path("file://localhost/a%2/b%41").as_deref(),
            Some("/a%2/bA"),
            "host dropped"
        );
        assert_eq!(uri_to_path("untitled:1"), None, "other scheme");
        assert_eq!(uri_to_path("file:///tmp/a%00b"), None, "nul byte rejected");
    }

    #[test]
    fn counts_utf8_and_utf16_units() {
        let line = "aé😀b";
        assert_eq!(
            count_units(line, 0, PositionEncoding::Utf8),
            0,
            "start utf8"
        );
        assert_eq!(
            count_units(line, 2, PositionEncoding::Utf8),
            3,
            "after é utf8"
        );
        assert_eq!(
            count_units(line, 3, PositionEncoding::Utf8),
            7,
            "after emoji utf8"
        );
        assert_eq!(
            count_units(line, 6, PositionEncoding::Utf8),
            10,
            "past eol utf8"
        );

        assert_eq!(
            count_units(line, 2, PositionEncoding::Utf16),
            2,
            "after é utf16"
        );
        assert_eq!(
            count_units(line, 3, PositionEncoding::Utf16),
            4,
            "after emoji utf16"
        );
        assert_eq!(
            count_units(line, 6, PositionEncoding::Utf16),
            7,
            "past eol utf16"
        );
    }

    #[test]
    fn resolves_byte_offsets_across_lines_and_encodings() {
        let text = "aé😀\r\ncd\n";
        assert_eq!(
            offset_at(text, 0, 0, PositionEncoding::Utf8),
            0,
            "line 0 start"
        );
        assert_eq!(
            offset_at(text, 0, 3, PositionEncoding::Utf8),
            3,
            "after é utf8"
        );
        assert_eq!(
            offset_at(text, 0, 4, PositionEncoding::Utf8),
            3,
            "mid-emoji utf8 clamps back"
        );
        assert_eq!(
            offset_at(text, 0, 99, PositionEncoding::Utf8),
            7,
            "crlf clamps before cr"
        );

        assert_eq!(
            offset_at(text, 0, 2, PositionEncoding::Utf16),
            3,
            "after é utf16"
        );
        assert_eq!(
            offset_at(text, 0, 3, PositionEncoding::Utf16),
            3,
            "mid-surrogate utf16 clamps back"
        );
        assert_eq!(
            offset_at(text, 0, 4, PositionEncoding::Utf16),
            7,
            "after emoji utf16"
        );

        assert_eq!(
            offset_at(text, 1, 1, PositionEncoding::Utf16),
            10,
            "line 1 col 1"
        );
        assert_eq!(
            offset_at(text, 2, 0, PositionEncoding::Utf16),
            12,
            "trailing empty line"
        );
        assert_eq!(
            offset_at(text, 5, 0, PositionEncoding::Utf16),
            12,
            "past eof"
        );
    }
}

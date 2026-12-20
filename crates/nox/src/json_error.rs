//! Port of `std/json.nra`'s error reporter so malformed JSON matches upstream messages

const MAX_DEPTH: usize = 512;

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

/// Return `<line>:<column>: <reason>` for the first syntax error in `text`
pub(crate) fn locate_json_error(text: &str) -> Option<String> {
    let mut parser = Parser {
        bytes: text.as_bytes(),
        pos: 0,
    };
    parser.skip_space();
    if let Err(err) = parser.parse_value(0) {
        return Some(err);
    }
    parser.skip_space();
    if parser.pos < parser.bytes.len() {
        return Some(parser.fail(parser.pos, "unexpected character after the value"));
    }
    None
}

impl Parser<'_> {
    fn fail(&self, position: usize, reason: &str) -> String {
        let mut line = 1_usize;
        let mut column = 1_usize;
        let limit = position.min(self.bytes.len());
        for &byte in &self.bytes[..limit] {
            if byte == b'\n' {
                line += 1;
                column = 1;
            } else if !(128..192).contains(&byte) {
                column += 1;
            }
        }
        if position >= self.bytes.len() {
            format!("{line}:{column}: unexpected end of input")
        } else {
            format!("{line}:{column}: {reason}")
        }
    }

    const fn skip_space(&mut self) {
        while self.pos < self.bytes.len() {
            if matches!(self.bytes[self.pos], b' ' | b'\t' | b'\n' | b'\r') {
                self.pos += 1;
            } else {
                return;
            }
        }
    }

    fn read_word(&mut self, word: &[u8]) -> bool {
        if self.pos + word.len() > self.bytes.len() {
            return false;
        }
        if &self.bytes[self.pos..self.pos + word.len()] != word {
            return false;
        }
        self.pos += word.len();
        true
    }

    fn parse_value(&mut self, depth: usize) -> Result<(), String> {
        if self.pos >= self.bytes.len() {
            return Err(self.fail(self.pos, "expected a value"));
        }
        match self.bytes[self.pos] {
            b'{' => self.parse_record(depth + 1),
            b'[' => self.parse_list(depth + 1),
            b'"' => self.parse_string(),
            b'-' | b'0'..=b'9' => self.parse_number(),
            _ => {
                if self.read_word(b"true") || self.read_word(b"false") || self.read_word(b"null") {
                    Ok(())
                } else {
                    Err(self.fail(self.pos, "expected a value"))
                }
            }
        }
    }

    fn parse_list(&mut self, depth: usize) -> Result<(), String> {
        if depth > MAX_DEPTH {
            return Err(self.fail(self.pos, "nesting is deeper than 512"));
        }
        self.pos += 1;
        self.skip_space();
        if self.pos < self.bytes.len() && self.bytes[self.pos] == b']' {
            self.pos += 1;
            return Ok(());
        }
        loop {
            self.skip_space();
            self.parse_value(depth)?;
            self.skip_space();
            if self.pos >= self.bytes.len() {
                return Err(self.fail(self.pos, "expected , or ]"));
            }
            let byte = self.bytes[self.pos];
            self.pos += 1;
            if byte == b']' {
                return Ok(());
            }
            if byte != b',' {
                return Err(self.fail(self.pos - 1, "expected , or ]"));
            }
        }
    }

    fn parse_record(&mut self, depth: usize) -> Result<(), String> {
        if depth > MAX_DEPTH {
            return Err(self.fail(self.pos, "nesting is deeper than 512"));
        }
        self.pos += 1;
        self.skip_space();
        if self.pos < self.bytes.len() && self.bytes[self.pos] == b'}' {
            self.pos += 1;
            return Ok(());
        }
        loop {
            self.skip_space();
            if self.pos >= self.bytes.len() || self.bytes[self.pos] != b'"' {
                return Err(self.fail(self.pos, "expected a string key"));
            }
            self.parse_string()?;
            self.skip_space();
            if self.pos >= self.bytes.len() || self.bytes[self.pos] != b':' {
                return Err(self.fail(self.pos, "expected :"));
            }
            self.pos += 1;
            self.skip_space();
            self.parse_value(depth)?;
            self.skip_space();
            if self.pos >= self.bytes.len() {
                return Err(self.fail(self.pos, "expected , or }"));
            }
            let byte = self.bytes[self.pos];
            self.pos += 1;
            if byte == b'}' {
                return Ok(());
            }
            if byte != b',' {
                return Err(self.fail(self.pos - 1, "expected , or }"));
            }
        }
    }

    const fn skip_digits(&mut self) -> usize {
        let mut count = 0;
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
            self.pos += 1;
            count += 1;
        }
        count
    }

    fn parse_number(&mut self) -> Result<(), String> {
        let start = self.pos;
        if self.bytes[self.pos] == b'-' {
            self.pos += 1;
        }
        if self.pos < self.bytes.len() && self.bytes[self.pos] == b'0' {
            self.pos += 1;
        } else if self.skip_digits() == 0 {
            return Err(self.fail(self.pos, "invalid number"));
        }
        if self.pos < self.bytes.len() && self.bytes[self.pos] == b'.' {
            self.pos += 1;
            if self.skip_digits() == 0 {
                return Err(self.fail(self.pos, "invalid number"));
            }
        }
        if self.pos < self.bytes.len() && matches!(self.bytes[self.pos], b'e' | b'E') {
            self.pos += 1;
            if self.pos < self.bytes.len() && matches!(self.bytes[self.pos], b'+' | b'-') {
                self.pos += 1;
            }
            if self.skip_digits() == 0 {
                return Err(self.fail(self.pos, "invalid number"));
            }
        }
        let digits = std::str::from_utf8(&self.bytes[start..self.pos]).unwrap_or("");
        if let Ok(parsed) = digits.parse::<f64>()
            && !parsed.is_finite()
        {
            return Err(self.fail(start, "number does not fit in 64 bits"));
        }
        Ok(())
    }

    fn read_hex4(&mut self) -> Result<u32, String> {
        let mut code = 0_u32;
        for _ in 0..4 {
            if self.pos >= self.bytes.len() {
                return Err(self.fail(self.pos, ""));
            }
            let byte = self.bytes[self.pos];
            let digit = match byte {
                b'0'..=b'9' => u32::from(byte - b'0'),
                b'a'..=b'f' => u32::from(byte - b'a' + 10),
                b'A'..=b'F' => u32::from(byte - b'A' + 10),
                _ => return Err(self.fail(self.pos, "invalid \\u escape")),
            };
            code = code * 16 + digit;
            self.pos += 1;
        }
        Ok(code)
    }

    fn parse_string(&mut self) -> Result<(), String> {
        self.pos += 1;
        loop {
            if self.pos >= self.bytes.len() {
                return Err(self.fail(self.pos, ""));
            }
            let byte = self.bytes[self.pos];
            if byte == b'"' {
                self.pos += 1;
                return Ok(());
            }
            if byte < 32 {
                return Err(self.fail(self.pos, "control character in string"));
            }
            if byte != b'\\' {
                self.pos += 1;
                continue;
            }
            self.pos += 1;
            if self.pos >= self.bytes.len() {
                return Err(self.fail(self.pos, ""));
            }
            let escape = self.bytes[self.pos];
            let escape_at = self.pos - 1;
            self.pos += 1;
            if escape == b'u' {
                let unit = self.read_hex4()?;
                if (0xdc00..=0xdfff).contains(&unit) {
                    return Err(self.fail(escape_at, "lone surrogate"));
                }
                if (0xd800..=0xdbff).contains(&unit) {
                    if !self.read_word(b"\\u") {
                        return Err(self.fail(escape_at, "lone surrogate"));
                    }
                    let low = self.read_hex4()?;
                    if !(0xdc00..=0xdfff).contains(&low) {
                        return Err(self.fail(escape_at, "lone surrogate"));
                    }
                }
            } else if !matches!(
                escape,
                b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't'
            ) {
                return Err(self.fail(escape_at, "invalid escape"));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::locate_json_error;

    #[test]
    fn reports_upstream_style_json_errors() {
        assert_eq!(
            locate_json_error("{bad").as_deref(),
            Some("1:2: expected a string key")
        );
        assert_eq!(
            locate_json_error("{\"a\":1} trailing").as_deref(),
            Some("1:9: unexpected character after the value")
        );
        assert_eq!(locate_json_error("{\"a\":1}"), None);
    }
}

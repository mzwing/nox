//! Lexer, ported from `syntax/lexer.nra`

use std::hint;

use smol_str::SmolStr;

use crate::ast::Pos;
use crate::fixes::{self, Fix};
use crate::simd_scan;
use crate::trivia::{Comment, CommentKind};

/// Coarse lexical category of a Narra token
#[expect(
    clippy::enum_variant_names,
    reason = "matches upstream Narra syntax/lexer.nra token kind names"
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TokenKind {
    /// Synthetic sentinel marking end of input
    TokEof,
    /// Line break significant for statement separation
    TokNewline,
    /// Non-keyword identifier
    TokIdent,
    /// Integer literal
    TokInt,
    /// Floating-point literal
    TokFloat,
    /// Double-quoted string literal
    TokString,
    /// Single-quoted character literal
    TokChar,
    /// Backtick template literal text (including `${...}` interpolation spans)
    TokTemplate,
    /// Reserved language keyword
    TokKeyword,
    /// Operator or punctuation token
    TokPunct,
}

/// Pre-classified punctuation or keyword discriminant stored on each `Token`
#[repr(u8)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Symbol {
    /// Non-symbol token such as an identifier, literal, newline, or EOF
    #[default]
    None = 0,
    /// `!` prefix negation operator
    Bang = 1,
    /// `!=` inequality operator
    NotEqual = 2,
    /// `!==` unsupported strict inequality token
    NotDoubleEqual = 3,
    /// `#[` tuple literal or pattern opener
    HashBracket = 4,
    /// `%` remainder operator
    Percent = 5,
    /// `&` bitwise AND operator
    Ampersand = 6,
    /// `&&` logical AND operator
    And = 7,
    /// `(` opening parenthesis
    LeftParen = 8,
    /// `)` closing parenthesis
    RightParen = 9,
    /// `*` multiplication operator or generator marker
    Star = 10,
    /// `+` addition operator
    Plus = 11,
    /// `,` item separator
    Comma = 12,
    /// `-` subtraction or unary negation operator
    Minus = 13,
    /// `.` member access dot
    Dot = 14,
    /// `...` spread or rest operator
    Ellipsis = 15,
    /// `/` division operator
    Slash = 16,
    /// `:` type annotation, field, or map separator
    Colon = 17,
    /// `;` C-style `for` separator or stray semicolon
    Semicolon = 18,
    /// `<` less-than operator or generic opener
    Less = 19,
    /// `<<` left-shift operator
    ShiftLeft = 20,
    /// `<=` less-than-or-equal operator
    LessEqual = 21,
    /// `=` assignment or binding initializer
    Equals = 22,
    /// `==` equality operator
    EqualEqual = 23,
    /// `===` unsupported strict equality token
    TripleEqual = 24,
    /// `=>` arrow function or match arm separator
    Arrow = 25,
    /// `>` greater-than operator or generic closer
    Greater = 26,
    /// `>=` greater-than-or-equal operator
    GreaterEqual = 27,
    /// `>>` right-shift operator
    ShiftRight = 28,
    /// `?` ternary conditional operator
    Question = 29,
    /// `[` opening bracket
    LeftBracket = 30,
    /// `]` closing bracket
    RightBracket = 31,
    /// `^` bitwise XOR operator
    Caret = 32,
    /// `as` import rename keyword
    KeywordAs = 33,
    /// `break` loop exit keyword
    KeywordBreak = 34,
    /// `const` immutable binding or declaration keyword
    KeywordConst = 35,
    /// `continue` loop next-iteration keyword
    KeywordContinue = 36,
    /// `derives` trait derivation clause keyword
    KeywordDerives = 37,
    /// `else` alternative branch keyword
    KeywordElse = 38,
    /// `enum` enum declaration keyword
    KeywordEnum = 39,
    /// `export` visibility modifier keyword
    KeywordExport = 40,
    /// `false` boolean literal keyword
    KeywordFalse = 41,
    /// `for` loop and trait-impl target keyword
    KeywordFor = 42,
    /// `from` import source, `extern` library, or dependent-result keyword
    KeywordFrom = 43,
    /// `function` function declaration keyword
    KeywordFunction = 44,
    /// `if` conditional and match guard keyword
    KeywordIf = 45,
    /// `implement` trait implementation block keyword
    KeywordImplement = 46,
    /// `implements` type conformance clause keyword
    KeywordImplements = 47,
    /// `import` module import keyword
    KeywordImport = 48,
    /// `@` attribute prefix
    At = 49,
    /// `is` pattern test operator keyword
    KeywordIs = 50,
    /// `let` mutable local binding keyword
    KeywordLet = 51,
    /// `match` pattern-matching expression keyword
    KeywordMatch = 52,
    /// `mutable` reference parameter or loop-item modifier keyword
    KeywordMutable = 53,
    /// `of` iterator loop keyword
    KeywordOf = 54,
    /// `return` function return keyword
    KeywordReturn = 55,
    /// `struct` struct declaration keyword
    KeywordStruct = 56,
    /// `test` test declaration keyword
    KeywordTest = 57,
    /// `trait` trait declaration keyword
    KeywordTrait = 58,
    /// `true` boolean literal keyword
    KeywordTrue = 59,
    /// `uses` effect clause keyword
    KeywordUses = 60,
    /// `while` loop keyword
    KeywordWhile = 61,
    /// `yield` generator yield keyword
    KeywordYield = 62,
    /// `{` opening brace
    LeftBrace = 63,
    /// `|` bitwise OR or pattern alternative separator
    Pipe = 64,
    /// `||` logical OR operator
    Or = 65,
    /// `}` closing brace
    RightBrace = 66,
    /// `~` bitwise NOT operator
    Tilde = 67,
    /// `async` asynchronous function or expression keyword
    KeywordAsync = 68,
    /// `await` asynchronous wait keyword
    KeywordAwait = 69,
}

impl Symbol {
    /// Maps a token's exact punctuation or keyword lexeme to its `Symbol`, returning `Symbol::None` otherwise
    #[must_use]
    pub fn from_text(text: &str) -> Self {
        match text {
            "!" => Self::Bang,
            "!=" => Self::NotEqual,
            "!==" => Self::NotDoubleEqual,
            "#[" => Self::HashBracket,
            "%" => Self::Percent,
            "&" => Self::Ampersand,
            "&&" => Self::And,
            "(" => Self::LeftParen,
            ")" => Self::RightParen,
            "*" => Self::Star,
            "+" => Self::Plus,
            "," => Self::Comma,
            "-" => Self::Minus,
            "." => Self::Dot,
            "..." => Self::Ellipsis,
            "/" => Self::Slash,
            ":" => Self::Colon,
            ";" => Self::Semicolon,
            "<" => Self::Less,
            "<<" => Self::ShiftLeft,
            "<=" => Self::LessEqual,
            "=" => Self::Equals,
            "==" => Self::EqualEqual,
            "===" => Self::TripleEqual,
            "=>" => Self::Arrow,
            ">" => Self::Greater,
            ">=" => Self::GreaterEqual,
            ">>" => Self::ShiftRight,
            "?" => Self::Question,
            "@" => Self::At,
            "[" => Self::LeftBracket,
            "]" => Self::RightBracket,
            "^" => Self::Caret,
            "as" => Self::KeywordAs,
            "async" => Self::KeywordAsync,
            "await" => Self::KeywordAwait,
            "break" => Self::KeywordBreak,
            "const" => Self::KeywordConst,
            "continue" => Self::KeywordContinue,
            "derives" => Self::KeywordDerives,
            "else" => Self::KeywordElse,
            "enum" => Self::KeywordEnum,
            "export" => Self::KeywordExport,
            "false" => Self::KeywordFalse,
            "for" => Self::KeywordFor,
            "from" => Self::KeywordFrom,
            "function" => Self::KeywordFunction,
            "if" => Self::KeywordIf,
            "implement" => Self::KeywordImplement,
            "implements" => Self::KeywordImplements,
            "import" => Self::KeywordImport,
            "is" => Self::KeywordIs,
            "let" => Self::KeywordLet,
            "match" => Self::KeywordMatch,
            "mutable" => Self::KeywordMutable,
            "of" => Self::KeywordOf,
            "return" => Self::KeywordReturn,
            "struct" => Self::KeywordStruct,
            "test" => Self::KeywordTest,
            "trait" => Self::KeywordTrait,
            "true" => Self::KeywordTrue,
            "uses" => Self::KeywordUses,
            "while" => Self::KeywordWhile,
            "yield" => Self::KeywordYield,
            "{" => Self::LeftBrace,
            "|" => Self::Pipe,
            "||" => Self::Or,
            "}" => Self::RightBrace,
            "~" => Self::Tilde,
            _ => Self::None,
        }
    }

    /// Returns the canonical source lexeme for this symbol, or `""` for `Symbol::None`
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::None => "",
            Self::Bang => "!",
            Self::NotEqual => "!=",
            Self::NotDoubleEqual => "!==",
            Self::HashBracket => "#[",
            Self::Percent => "%",
            Self::Ampersand => "&",
            Self::And => "&&",
            Self::LeftParen => "(",
            Self::RightParen => ")",
            Self::Star => "*",
            Self::Plus => "+",
            Self::Comma => ",",
            Self::Minus => "-",
            Self::Dot => ".",
            Self::Ellipsis => "...",
            Self::Slash => "/",
            Self::Colon => ":",
            Self::Semicolon => ";",
            Self::Less => "<",
            Self::ShiftLeft => "<<",
            Self::LessEqual => "<=",
            Self::Equals => "=",
            Self::EqualEqual => "==",
            Self::TripleEqual => "===",
            Self::Arrow => "=>",
            Self::Greater => ">",
            Self::GreaterEqual => ">=",
            Self::ShiftRight => ">>",
            Self::Question => "?",
            Self::LeftBracket => "[",
            Self::RightBracket => "]",
            Self::Caret => "^",
            Self::KeywordAs => "as",
            Self::KeywordBreak => "break",
            Self::KeywordConst => "const",
            Self::KeywordContinue => "continue",
            Self::KeywordDerives => "derives",
            Self::KeywordElse => "else",
            Self::KeywordEnum => "enum",
            Self::KeywordExport => "export",
            Self::KeywordFalse => "false",
            Self::KeywordFor => "for",
            Self::KeywordFrom => "from",
            Self::KeywordFunction => "function",
            Self::KeywordIf => "if",
            Self::KeywordImplement => "implement",
            Self::KeywordImplements => "implements",
            Self::KeywordImport => "import",
            Self::At => "@",
            Self::KeywordIs => "is",
            Self::KeywordLet => "let",
            Self::KeywordMatch => "match",
            Self::KeywordMutable => "mutable",
            Self::KeywordOf => "of",
            Self::KeywordReturn => "return",
            Self::KeywordStruct => "struct",
            Self::KeywordTest => "test",
            Self::KeywordTrait => "trait",
            Self::KeywordTrue => "true",
            Self::KeywordUses => "uses",
            Self::KeywordWhile => "while",
            Self::KeywordYield => "yield",
            Self::LeftBrace => "{",
            Self::Pipe => "|",
            Self::Or => "||",
            Self::RightBrace => "}",
            Self::Tilde => "~",
            Self::KeywordAsync => "async",
            Self::KeywordAwait => "await",
        }
    }
}

/// Single lexed token with 1-based scalar line/column bounds and byte offsets
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    /// Coarse category of the token
    pub kind: TokenKind,
    /// Decoded value for string/char literals, raw slice otherwise
    pub text: SmolStr,
    /// Inclusive 1-based start line
    pub line: i32,
    /// Inclusive 1-based start scalar column
    pub column: i32,
    /// Exclusive 1-based end line
    pub end_line: i32,
    /// Exclusive 1-based end scalar column
    pub end_column: i32,
    /// Inclusive UTF-8 byte offset in the input source
    pub start: usize,
    /// Exclusive UTF-8 byte offset in the input source
    pub end: usize,
    /// Classified keyword or punctuation tag, or `Symbol::None`
    pub symbol: Symbol,
}

/// Lexical diagnostic emitted when scanning fails
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LexError {
    /// Stable diagnostic code such as `E0005`
    pub code: &'static str,
    /// 1-based line where the error occurred
    pub line: i32,
    /// 1-based scalar column where the error occurred
    pub column: i32,
    /// Human-readable error message
    pub message: String,
    /// Suggested quick fixes attached to this error
    pub fixes: Vec<Fix>,
}

/// The effect pass packs line and column into 20 bits each
pub const POSITION_LIMIT: i32 = 1_048_576;

const MAX_TEMPLATE_DEPTH: usize = 800;

/// Formats a `LexError` as `line:column: message`
#[must_use]
pub fn format_lex_error(error: &LexError) -> String {
    format!("{}:{}: {}", error.line, error.column, error.message)
}

/// Returns the dump label for a `TokenKind`
#[must_use]
pub const fn get_kind_name(kind: TokenKind) -> &'static str {
    match kind {
        TokenKind::TokEof => "eof",
        TokenKind::TokNewline => "newline",
        TokenKind::TokIdent => "ident",
        TokenKind::TokInt => "int",
        TokenKind::TokFloat => "float",
        TokenKind::TokString => "string",
        TokenKind::TokChar => "char",
        TokenKind::TokTemplate => "template",
        TokenKind::TokKeyword => "keyword",
        TokenKind::TokPunct => "punct",
    }
}

/// Escapes backslashes, CR/LF/tabs, and control characters for single-line dumps
#[must_use]
pub fn escape_text(text: &str) -> String {
    let mut builder = String::with_capacity(text.len());
    for character in text.chars() {
        match character {
            '\\' => builder.push_str("\\\\"),
            '\n' => builder.push_str("\\n"),
            '\t' => builder.push_str("\\t"),
            '\r' => builder.push_str("\\r"),
            c if c < ' ' || c == '\x7f' => {
                use std::fmt::Write;
                let _ = write!(builder, "\\u{{{:x}}}", c as u32);
            }
            c => builder.push(c),
        }
    }
    builder
}

/// Formats a token slice as one `line:column kind escaped-text` line per token
#[must_use]
pub fn dump_tokens(tokens: &[Token]) -> String {
    use std::fmt::Write;
    let mut out = String::new();
    for token in tokens {
        let _ = writeln!(
            out,
            "{}:{} {} {}",
            token.line,
            token.column,
            get_kind_name(token.kind),
            escape_text(&token.text)
        );
    }
    out
}

/// Formats `value` as lowercase hexadecimal zero-padded to at least `width` digits
#[must_use]
pub fn hex(value: u32, width: usize) -> String {
    format!("{value:0width$x}")
}

/// # Errors
/// Returns `LexError` on malformed tokens, unterminated literals, or positions past `POSITION_LIMIT`
pub fn lex(source: &str) -> Result<Vec<Token>, LexError> {
    let mut lexer = Lexer::new(source, false, true);
    lexer.run()?;
    Ok(lexer.tokens)
}

/// # Errors
/// Returns `LexError` on lexical failure, with positions shifted to start at `line:column`
pub fn lex_from(source: &str, line: i32, column: i32) -> Result<Vec<Token>, LexError> {
    let mut lexer = Lexer::new(source, false, true);
    lexer.line = line;
    lexer.column = column;
    lexer.run()?;
    Ok(lexer.tokens)
}

/// # Errors
/// Returns `LexError` on lexical failure
pub fn lex_with_comments(source: &str) -> Result<(Vec<Token>, Vec<Comment>), LexError> {
    let mut lexer = Lexer::new(source, true, true);
    lexer.run()?;
    Ok((lexer.tokens, lexer.comments))
}

/// Extracts line, doc, and block comments without allocating a token vector
#[must_use]
pub fn lex_comments(source: &str) -> Vec<Comment> {
    let mut lexer = Lexer::new(source, true, false);
    lexer.scan_comments_only();
    lexer.comments
}

/// Result of decoding one backslash escape sequence
#[derive(Clone, Debug)]
pub struct Escape {
    /// Decoded UTF-8 text produced by the escape
    pub text: String,
    /// Index of the first character after the escape sequence
    pub end: usize,
}

/// Decodes a template string escape at `index` identically to a string literal
///
/// # Errors
/// Returns `LexError` on unterminated, invalid unicode, or unknown escape sequences
pub fn decode_escape(
    source: &[char],
    index: usize,
    line: i32,
    column: i32,
) -> Result<Escape, LexError> {
    if index + 1 >= source.len() {
        return Err(error_at(line, column, "E0005", "unterminated escape"));
    }
    let character = source[index + 1];
    if character != 'u' {
        if let Some(text) = decode_simple_escape(character) {
            return Ok(Escape {
                text: String::from(text),
                end: index + 2,
            });
        }
        return Err(error_at(
            line,
            column,
            "E0008",
            format!("unknown escape \\{character}"),
        ));
    }
    let mut cursor = index + 2;
    if cursor >= source.len() || source[cursor] != '{' {
        return Err(error_at(line, column, "E0006", "expected { after \\u"));
    }
    cursor += 1;
    let mut value: u64 = 0;
    while cursor >= source.len() || source[cursor] != '}' {
        if cursor >= source.len() || !source[cursor].is_ascii_hexdigit() {
            return Err(error_at(line, column, "E0007", "invalid \\u escape"));
        }
        value = value
            .wrapping_mul(16)
            .wrapping_add(u64::from(hex_value(source[cursor] as u8)));
        cursor += 1;
    }
    Ok(Escape {
        text: String::from(convert_rune(value)),
        end: cursor + 1,
    })
}

struct Lexer<'a> {
    source: &'a str,
    bytes: &'a [u8],
    index: usize,
    line: i32,
    column: i32,
    depth: usize,
    saved_depths: Vec<usize>,
    tokens: Vec<Token>,
    keep_comments: bool,
    comments: Vec<Comment>,
    template_depth: usize,
}

#[derive(Clone, Copy)]
enum ByteClass {
    Newline,
    Blank,
    IdentStart,
    Digit,
    Slash,
    DoubleQuote,
    SingleQuote,
    Backtick,
    Other,
}

const fn build_byte_class() -> [ByteClass; 256] {
    let mut table = [ByteClass::Other; 256];
    let mut byte = 0_u8;
    loop {
        table[byte as usize] = match byte {
            b'\n' => ByteClass::Newline,
            b' ' | b'\t' | b'\r' => ByteClass::Blank,
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => ByteClass::IdentStart,
            b'0'..=b'9' => ByteClass::Digit,
            b'/' => ByteClass::Slash,
            b'"' => ByteClass::DoubleQuote,
            b'\'' => ByteClass::SingleQuote,
            b'`' => ByteClass::Backtick,
            _ => ByteClass::Other,
        };
        if byte == u8::MAX {
            break;
        }
        byte += 1;
    }
    table
}

const BYTE_CLASS: [ByteClass; 256] = build_byte_class();

impl<'a> Lexer<'a> {
    fn new(source: &'a str, keep_comments: bool, tokenize: bool) -> Self {
        Self {
            source,
            bytes: source.as_bytes(),
            index: 0,
            line: 1,
            column: 1,
            depth: 0,
            saved_depths: Vec::new(),
            tokens: if tokenize {
                Vec::with_capacity(source.len() / 4 + 2)
            } else {
                Vec::new()
            },
            keep_comments,
            comments: Vec::new(),
            template_depth: 0,
        }
    }

    fn peek(&self, offset: usize) -> u8 {
        self.bytes.get(self.index + offset).copied().unwrap_or(0)
    }

    const fn advance(&mut self) -> u8 {
        let byte = self.bytes[self.index];
        self.index += 1;
        if byte == b'\n' {
            self.line += 1;
            self.column = 1;
        } else if (byte & 0xc0) != 0x80 {
            self.column += 1;
        }
        byte
    }

    /// Consumes one full scalar character while keeping `index` at a UTF-8 boundary
    const fn advance_char(&mut self) {
        if self.index >= self.bytes.len() {
            return;
        }
        let first = self.bytes[self.index];
        if first < 0x80 {
            self.advance();
            return;
        }
        self.index += 1;
        self.column += 1;
        while self.index < self.bytes.len() && (self.bytes[self.index] & 0xc0) == 0x80 {
            self.index += 1;
        }
    }

    fn emit(
        &mut self,
        kind: TokenKind,
        symbol: Symbol,
        text: SmolStr,
        pos: Pos,
        start: usize,
        end: usize,
    ) {
        self.tokens.push(Token {
            kind,
            text,
            line: pos.line,
            column: pos.column,
            end_line: self.line,
            end_column: self.column,
            start,
            end,
            symbol,
        });
    }

    fn record_comment(&mut self, first: usize, line: i32, column: i32) {
        let text = &self.source[first..self.index];
        let kind = if text.starts_with("///") {
            CommentKind::Doc
        } else if text.starts_with("//") {
            CommentKind::Line
        } else {
            CommentKind::Block
        };
        let mut own_line = true;
        let mut back = first;
        while back > 0 && self.bytes[back - 1] != b'\n' {
            back -= 1;
            if !matches!(self.bytes[back], b' ' | b'\t' | b'\r') {
                own_line = false;
                break;
            }
        }
        self.comments.push(Comment {
            kind,
            text: String::from(text),
            pos: Pos { line, column },
            end: Pos {
                line: self.line,
                column: self.column,
            },
            own_line,
        });
    }

    fn last_ends_statement(&self) -> bool {
        let Some(last) = self.tokens.last() else {
            return false;
        };
        match last.kind {
            TokenKind::TokIdent
            | TokenKind::TokInt
            | TokenKind::TokFloat
            | TokenKind::TokString
            | TokenKind::TokChar
            | TokenKind::TokTemplate => true,
            TokenKind::TokKeyword => matches!(
                last.symbol,
                Symbol::KeywordReturn
                    | Symbol::KeywordBreak
                    | Symbol::KeywordContinue
                    | Symbol::KeywordTrue
                    | Symbol::KeywordFalse
            ),
            TokenKind::TokPunct => {
                matches!(
                    last.symbol,
                    Symbol::RightParen | Symbol::RightBracket | Symbol::RightBrace
                ) || self.ends_increment()
            }
            TokenKind::TokEof | TokenKind::TokNewline => false,
        }
    }

    fn ends_increment(&self) -> bool {
        if self.tokens.len() < 3 {
            return false;
        }
        let last = &self.tokens[self.tokens.len() - 1];
        let before = &self.tokens[self.tokens.len() - 2];
        let operand = &self.tokens[self.tokens.len() - 3];
        if !matches!(last.symbol, Symbol::Plus | Symbol::Minus) {
            return false;
        }
        if before.symbol != last.symbol {
            return false;
        }
        if before.line != last.line || before.column + 1 != last.column {
            return false;
        }
        operand.kind == TokenKind::TokIdent
            || matches!(operand.symbol, Symbol::RightParen | Symbol::RightBracket)
    }

    fn skip_horizontal_blanks(&mut self) {
        let start = self.index;
        let run = if self
            .bytes
            .get(start + 1)
            .is_some_and(|&b| matches!(b, b' ' | b'\t' | b'\r'))
        {
            1 + simd_scan::blank_run(self.bytes, start + 1)
        } else {
            1
        };
        self.column = self
            .column
            .saturating_add(i32::try_from(run).unwrap_or(i32::MAX));
        self.index = start + run;
    }

    fn scan_ident(&mut self, line: i32, column: i32) {
        let start = self.index;
        let run = 1 + simd_scan::ident_cont_run(self.bytes, start + 1);
        let end = start + run;
        self.column = self
            .column
            .saturating_add(i32::try_from(run).unwrap_or(i32::MAX));
        self.index = end;
        let word = &self.source[start..end];
        let (kind, symbol, text) = keyword_symbol(word).map_or_else(
            || (TokenKind::TokIdent, Symbol::None, SmolStr::new(word)),
            |symbol| {
                (
                    TokenKind::TokKeyword,
                    symbol,
                    SmolStr::new_static(symbol.as_str()),
                )
            },
        );
        self.emit(kind, symbol, text, Pos { line, column }, start, end);
    }

    #[rustc_align(64)]
    fn run(&mut self) -> Result<(), LexError> {
        while self.index < self.bytes.len() {
            let character = self.bytes[self.index];
            let class = BYTE_CLASS[character as usize];
            let line = self.line;
            let column = self.column;
            if hint::unlikely(
                (line | column) >= POSITION_LIMIT
                    && !matches!(class, ByteClass::Newline | ByteClass::Blank),
            ) {
                hint::cold_path();
                return Err(error_at(
                    line,
                    column,
                    "E1004",
                    format!(
                        "a source line or column must be below {POSITION_LIMIT}; split the file or the line"
                    ),
                ));
            }
            match class {
                ByteClass::Newline => {
                    let start = self.index;
                    self.advance();
                    if self.depth == 0 && self.last_ends_statement() {
                        self.emit(
                            TokenKind::TokNewline,
                            Symbol::None,
                            SmolStr::new_static("\n"),
                            Pos { line, column },
                            start,
                            self.index,
                        );
                    }
                }
                ByteClass::Blank => self.skip_horizontal_blanks(),
                ByteClass::IdentStart => self.scan_ident(line, column),
                ByteClass::Digit => self.lex_number(line, column),
                ByteClass::Slash if self.peek(1) == b'/' => {
                    let comment_start = self.index;
                    self.advance_line_comment();
                    if self.keep_comments {
                        self.record_comment(comment_start, line, column);
                    }
                }
                ByteClass::Slash if self.peek(1) == b'*' => {
                    let comment_start = self.index;
                    if !self.advance_block_comment() {
                        return Err(error_at(
                            line,
                            column,
                            "E0001",
                            "unterminated block comment",
                        ));
                    }
                    if self.keep_comments {
                        self.record_comment(comment_start, line, column);
                    }
                }
                ByteClass::DoubleQuote => {
                    let start = self.index;
                    let literal = self.lex_quoted(b'"', line, column)?;
                    self.emit(
                        TokenKind::TokString,
                        Symbol::None,
                        literal,
                        Pos { line, column },
                        start,
                        self.index,
                    );
                }
                ByteClass::SingleQuote => {
                    let quote_start = self.index;
                    let literal = self.lex_quoted(b'\'', line, column)?;
                    if literal.chars().count() != 1 {
                        let close_quote = Pos {
                            line: self.line,
                            column: self.column - 1,
                        };
                        return Err(error_with_fixes_at(
                            line,
                            column,
                            "E0002",
                            fixes::build_quote_fix(
                                Pos { line, column },
                                close_quote,
                                &self.source[quote_start..self.index],
                            ),
                            "a character literal holds exactly one character; use double quotes for strings",
                        ));
                    }
                    self.emit(
                        TokenKind::TokChar,
                        Symbol::None,
                        literal,
                        Pos { line, column },
                        quote_start,
                        self.index,
                    );
                }
                ByteClass::Backtick => {
                    let start = self.index;
                    let literal = self.lex_template(line, column)?;
                    self.emit(
                        TokenKind::TokTemplate,
                        Symbol::None,
                        SmolStr::new(literal),
                        Pos { line, column },
                        start,
                        self.index,
                    );
                }
                ByteClass::Slash | ByteClass::Other => self.lex_punctuation(line, column)?,
            }
        }
        let pos = Pos {
            line: self.line,
            column: self.column,
        };
        let end = self.source.len();
        if self.last_ends_statement() {
            self.emit(
                TokenKind::TokNewline,
                Symbol::None,
                SmolStr::new_static("\n"),
                pos,
                end,
                end,
            );
        }
        self.emit(
            TokenKind::TokEof,
            Symbol::None,
            SmolStr::new_static(""),
            pos,
            end,
            end,
        );
        Ok(())
    }

    fn lex_punctuation(&mut self, line: i32, column: i32) -> Result<(), LexError> {
        if let Some((punctuation, symbol)) = self.match_punctuation() {
            let start = self.index;
            let length = punctuation.len();
            self.index += length;
            self.column += i32::try_from(length).unwrap_or(i32::MAX);
            if symbol == Symbol::Semicolon && self.depth == 0 {
                return Err(error_with_fixes_at(
                    line,
                    column,
                    "E0003",
                    self.build_statement_semicolon_fix(Pos { line, column }),
                    "semicolons are not used; end the statement with a line break",
                ));
            }
            match symbol {
                Symbol::LeftParen | Symbol::LeftBracket | Symbol::HashBracket => self.depth += 1,
                Symbol::LeftBrace => {
                    self.saved_depths.push(self.depth);
                    self.depth = 0;
                }
                Symbol::RightBrace => {
                    if let Some(outer) = self.saved_depths.pop() {
                        self.depth = outer;
                    }
                }
                Symbol::RightParen | Symbol::RightBracket => {
                    self.depth = self.depth.saturating_sub(1);
                }
                _ => {}
            }
            self.emit(
                TokenKind::TokPunct,
                symbol,
                SmolStr::new_static(punctuation),
                Pos { line, column },
                start,
                self.index,
            );
            return Ok(());
        }
        let unexpected = self.source[self.index..].chars().next().unwrap_or('\0');
        Err(error_at(
            line,
            column,
            "E0004",
            format!("unexpected character {}", quote_char(unexpected)),
        ))
    }

    fn match_punctuation(&self) -> Option<(&'static str, Symbol)> {
        let candidates: &[(&str, Symbol)] = match self.peek(0) {
            b'=' => &[
                ("===", Symbol::TripleEqual),
                ("=>", Symbol::Arrow),
                ("==", Symbol::EqualEqual),
                ("=", Symbol::Equals),
            ],
            b'!' => &[
                ("!==", Symbol::NotDoubleEqual),
                ("!=", Symbol::NotEqual),
                ("!", Symbol::Bang),
            ],
            b'.' => &[("...", Symbol::Ellipsis), (".", Symbol::Dot)],
            b'#' => &[("#[", Symbol::HashBracket)],
            b'<' => &[
                ("<=", Symbol::LessEqual),
                ("<<", Symbol::ShiftLeft),
                ("<", Symbol::Less),
            ],
            b'>' => &[
                (">=", Symbol::GreaterEqual),
                (">>", Symbol::ShiftRight),
                (">", Symbol::Greater),
            ],
            b'&' => &[("&&", Symbol::And), ("&", Symbol::Ampersand)],
            b'|' => &[("||", Symbol::Or), ("|", Symbol::Pipe)],
            b'+' => &[("+", Symbol::Plus)],
            b'-' => &[("-", Symbol::Minus)],
            b'*' => &[("*", Symbol::Star)],
            b'/' => &[("/", Symbol::Slash)],
            b'%' => &[("%", Symbol::Percent)],
            b'^' => &[("^", Symbol::Caret)],
            b'~' => &[("~", Symbol::Tilde)],
            b'(' => &[("(", Symbol::LeftParen)],
            b')' => &[(")", Symbol::RightParen)],
            b'{' => &[("{", Symbol::LeftBrace)],
            b'}' => &[("}", Symbol::RightBrace)],
            b'[' => &[("[", Symbol::LeftBracket)],
            b']' => &[("]", Symbol::RightBracket)],
            b',' => &[(",", Symbol::Comma)],
            b':' => &[(":", Symbol::Colon)],
            b';' => &[(";", Symbol::Semicolon)],
            b'?' => &[("?", Symbol::Question)],
            b'@' => &[("@", Symbol::At)],
            _ => return None,
        };
        candidates
            .iter()
            .copied()
            .find(|&(punct, _)| self.bytes[self.index..].starts_with(punct.as_bytes()))
    }

    fn build_statement_semicolon_fix(&self, pos: Pos) -> Vec<Fix> {
        let mut offset = 0_usize;
        while matches!(self.peek(offset), b' ' | b'\t') {
            offset += 1;
        }
        let mut cursor = offset;
        while self.peek(cursor) == b'/' && self.peek(cursor + 1) == b'*' {
            let mut close = cursor + 2;
            while self.peek(close) != 0
                && !(self.peek(close) == b'*' && self.peek(close + 1) == b'/')
            {
                close += 1;
            }
            if self.peek(close) == 0 {
                return fixes::build_remove_semicolon_fix(pos);
            }
            cursor = close + 2;
            while matches!(self.peek(cursor), b' ' | b'\t') {
                cursor += 1;
            }
        }
        let next = self.peek(cursor);
        if matches!(next, 0 | b'\n' | b'\r' | b'/' | b'}') {
            return fixes::build_remove_semicolon_fix(pos);
        }
        let mut end = cursor;
        while is_letter(self.peek(end)) || self.peek(end).is_ascii_digit() {
            end += 1;
        }
        let name_end = end;
        while matches!(self.peek(end), b' ' | b'\t') {
            end += 1;
        }
        if name_end > cursor && self.peek(end) == b':' && self.peek(end + 1) != b':' {
            let mut word_start = end + 1;
            while matches!(self.peek(word_start), b' ' | b'\t') {
                word_start += 1;
            }
            let mut word_end = word_start;
            while is_letter(self.peek(word_end)) || self.peek(word_end).is_ascii_digit() {
                word_end += 1;
            }
            if !self.is_loop_keyword(word_start, word_end) {
                return fixes::build_semicolon_to_comma_fix(pos);
            }
        }
        fixes::build_semicolon_to_line_break_fix(
            pos,
            i32::try_from(offset).unwrap_or(i32::MAX),
            self.read_line_indent(),
        )
    }

    fn is_loop_keyword(&self, start: usize, end: usize) -> bool {
        let slice = &self.bytes[self.index + start..self.index + end];
        slice == b"for" || slice == b"while"
    }

    fn read_line_indent(&self) -> &str {
        let semicolon_idx = self.index - 1;
        let mut line_start = semicolon_idx;
        while line_start > 0 && self.bytes[line_start - 1] != b'\n' {
            line_start -= 1;
        }
        let mut index = line_start;
        while index < semicolon_idx && matches!(self.bytes[index], b' ' | b'\t') {
            index += 1;
        }
        &self.source[line_start..index]
    }

    fn lex_number(&mut self, line: i32, column: i32) {
        let start = self.index;
        let mut is_float = false;
        if self.peek(0) == b'0' && matches!(self.peek(1), b'x' | b'b' | b'o') {
            self.advance();
            self.advance();
            while self.peek(0).is_ascii_hexdigit() || self.peek(0) == b'_' {
                self.advance();
            }
        } else {
            while self.peek(0).is_ascii_digit() || self.peek(0) == b'_' {
                self.advance();
            }
            if self.peek(0) == b'.' && self.peek(1).is_ascii_digit() {
                is_float = true;
                self.advance();
                while self.peek(0).is_ascii_digit() || self.peek(0) == b'_' {
                    self.advance();
                }
            }
            if matches!(self.peek(0), b'e' | b'E') {
                is_float = true;
                self.advance();
                if matches!(self.peek(0), b'+' | b'-') {
                    self.advance();
                }
                while self.peek(0).is_ascii_digit() {
                    self.advance();
                }
            }
        }
        let raw = &self.source[start..self.index];
        let text = if raw.contains('_') {
            SmolStr::new(raw.replace('_', ""))
        } else {
            SmolStr::new(raw)
        };
        let kind = if is_float {
            TokenKind::TokFloat
        } else {
            TokenKind::TokInt
        };
        self.emit(
            kind,
            Symbol::None,
            text,
            Pos { line, column },
            start,
            self.index,
        );
    }

    fn lex_escape(&mut self, line: i32, column: i32) -> Result<EscapeResult, LexError> {
        self.advance();
        if self.index >= self.bytes.len() {
            return Err(error_at(line, column, "E0005", "unterminated escape"));
        }
        if self.peek(0) == b'u' {
            self.advance();
            return self
                .lex_unicode_escape(line, column)
                .map(EscapeResult::Char);
        }
        let character = self.source[self.index..].chars().next().unwrap_or('\0');
        self.advance_char();
        if let Some(text) = decode_simple_escape(character) {
            return Ok(EscapeResult::Slice(text));
        }
        Err(error_at(
            line,
            column,
            "E0008",
            format!("unknown escape \\{character}"),
        ))
    }

    fn lex_unicode_escape(&mut self, line: i32, column: i32) -> Result<char, LexError> {
        if self.peek(0) != b'{' {
            return Err(error_at(line, column, "E0006", "expected { after \\u"));
        }
        self.advance();
        let mut value: u64 = 0;
        while self.peek(0) != b'}' {
            if self.index >= self.bytes.len() || !self.peek(0).is_ascii_hexdigit() {
                return Err(error_at(line, column, "E0007", "invalid \\u escape"));
            }
            let digit = self.advance();
            value = value
                .wrapping_mul(16)
                .wrapping_add(u64::from(hex_value(digit)));
        }
        self.advance();
        Ok(convert_rune(value))
    }

    fn skip_ascii_quoted_run(&mut self, quote: u8) {
        let run = simd_scan::quoted_ascii_run(self.bytes, self.index, quote);
        self.column = self
            .column
            .saturating_add(i32::try_from(run).unwrap_or(i32::MAX));
        self.index += run;
    }

    fn lex_quoted(&mut self, quote: u8, line: i32, column: i32) -> Result<SmolStr, LexError> {
        self.advance();
        let mut builder = String::new();
        let mut run_start = self.index;
        let mut has_escape = false;
        loop {
            self.skip_ascii_quoted_run(quote);
            if self.index >= self.bytes.len() || self.peek(0) == b'\n' {
                hint::cold_path();
                return Err(error_at(line, column, "E0009", "unterminated literal"));
            }
            let character = self.peek(0);
            if character == quote {
                let run = &self.source[run_start..self.index];
                self.advance();
                if !has_escape {
                    return Ok(SmolStr::new(run));
                }
                builder.push_str(run);
                return Ok(SmolStr::new(builder));
            }
            if character == b'\\' {
                builder.push_str(&self.source[run_start..self.index]);
                has_escape = true;
                match self.lex_escape(line, column)? {
                    EscapeResult::Slice(text) => builder.push_str(text),
                    EscapeResult::Char(ch) => builder.push(ch),
                }
                run_start = self.index;
            } else {
                self.advance();
            }
        }
    }

    fn advance_line_comment(&mut self) {
        let (end, chars) = simd_scan::scan_to_newline_counting_chars(self.bytes, self.index);
        self.column = self
            .column
            .saturating_add(i32::try_from(chars).unwrap_or(i32::MAX));
        self.index = end;
    }

    fn advance_block_comment(&mut self) -> bool {
        self.advance();
        self.advance();
        loop {
            let run = simd_scan::block_comment_ascii_run(self.bytes, self.index);
            self.column = self
                .column
                .saturating_add(i32::try_from(run).unwrap_or(i32::MAX));
            self.index += run;
            if self.index >= self.bytes.len() {
                return false;
            }
            if self.peek(0) == b'*' && self.peek(1) == b'/' {
                self.advance();
                self.advance();
                return true;
            }
            self.advance();
        }
    }

    fn scan_comments_only(&mut self) {
        while self.index < self.bytes.len() {
            let character = self.peek(0);
            let line = self.line;
            let column = self.column;
            if character == b'/' && self.peek(1) == b'/' {
                let comment_start = self.index;
                self.advance_line_comment();
                self.record_comment(comment_start, line, column);
            } else if character == b'/' && self.peek(1) == b'*' {
                let comment_start = self.index;
                let _closed = self.advance_block_comment();
                self.record_comment(comment_start, line, column);
            } else if character == b'"' || character == b'\'' {
                self.advance();
                let _ignored = self.skip_quoted(character, line, column, false);
            } else if character == b'`' {
                self.advance();
                let _ignored = self.skip_template_body(line, column, false);
            } else {
                self.advance_char();
            }
        }
    }

    fn lex_template(&mut self, line: i32, column: i32) -> Result<&'a str, LexError> {
        self.advance();
        let start = self.index;
        self.skip_template_body(line, column, true)?;
        Ok(&self.source[start..self.index - 1])
    }

    fn skip_template_body(&mut self, line: i32, column: i32, strict: bool) -> Result<(), LexError> {
        stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
            loop {
                if self.index >= self.bytes.len() {
                    if !strict {
                        return Ok(());
                    }
                    return Err(error_at(
                        line,
                        column,
                        "E0010",
                        "unterminated template string",
                    ));
                }
                let character = self.peek(0);
                if character == b'\\' {
                    self.advance();
                    self.advance_char();
                } else if character == b'`' {
                    self.advance();
                    return Ok(());
                } else if character == b'$' && self.peek(1) == b'{' {
                    self.advance();
                    self.advance();
                    self.skip_interpolation(line, column, strict)?;
                } else {
                    self.advance();
                }
            }
        })
    }

    fn skip_interpolation(&mut self, line: i32, column: i32, strict: bool) -> Result<(), LexError> {
        let mut depth = 1_usize;
        while depth > 0 {
            if self.index >= self.bytes.len() {
                if !strict {
                    return Ok(());
                }
                return Err(error_at(
                    line,
                    column,
                    "E0010",
                    "unterminated template string",
                ));
            }
            let character = self.peek(0);
            let inner_line = self.line;
            let inner_column = self.column;
            if character == b'{' {
                self.advance();
                depth += 1;
            } else if character == b'}' {
                self.advance();
                depth -= 1;
            } else if character == b'"' || character == b'\'' {
                self.advance();
                self.skip_quoted(character, inner_line, inner_column, strict)?;
            } else if character == b'/' && self.peek(1) == b'/' {
                self.advance_line_comment();
            } else if character == b'/' && self.peek(1) == b'*' {
                if !self.advance_block_comment() && strict {
                    return Err(error_at(
                        inner_line,
                        inner_column,
                        "E0001",
                        "unterminated block comment",
                    ));
                }
            } else if character == b'`' {
                self.advance();
                self.template_depth += 1;
                if self.template_depth > MAX_TEMPLATE_DEPTH {
                    self.template_depth -= 1;
                    if !strict {
                        return Ok(());
                    }
                    return Err(error_at(
                        inner_line,
                        inner_column,
                        "E0048",
                        format!(
                            "templates are nested more than {MAX_TEMPLATE_DEPTH} levels deep; split it into smaller parts"
                        ),
                    ));
                }
                let result = self.skip_template_body(inner_line, inner_column, strict);
                self.template_depth -= 1;
                result?;
            } else {
                self.advance_char();
            }
        }
        Ok(())
    }

    fn skip_quoted(
        &mut self,
        quote: u8,
        line: i32,
        column: i32,
        strict: bool,
    ) -> Result<(), LexError> {
        loop {
            self.skip_ascii_quoted_run(quote);
            if self.index >= self.bytes.len() || self.peek(0) == b'\n' {
                if !strict {
                    return Ok(());
                }
                return Err(error_at(line, column, "E0009", "unterminated literal"));
            }
            let character = self.advance();
            if character == quote {
                return Ok(());
            }
            if character == b'\\' && self.index < self.bytes.len() && self.peek(0) != b'\n' {
                self.advance_char();
            }
        }
    }
}

enum EscapeResult {
    Slice(&'static str),
    Char(char),
}

#[cold]
#[inline(never)]
fn error_at(line: i32, column: i32, code: &'static str, message: impl Into<String>) -> LexError {
    LexError {
        code,
        line,
        column,
        message: message.into(),
        fixes: Vec::new(),
    }
}

#[cold]
#[inline(never)]
fn error_with_fixes_at(
    line: i32,
    column: i32,
    code: &'static str,
    fixes: Vec<Fix>,
    message: impl Into<String>,
) -> LexError {
    LexError {
        code,
        line,
        column,
        message: message.into(),
        fixes,
    }
}

const fn decode_simple_escape(character: char) -> Option<&'static str> {
    match character {
        'n' => Some("\n"),
        't' => Some("\t"),
        'r' => Some("\r"),
        '0' => Some("\0"),
        '\\' => Some("\\"),
        '"' => Some("\""),
        '\'' => Some("'"),
        '`' => Some("`"),
        '$' => Some("$"),
        _ => None,
    }
}

const fn convert_rune(value: u64) -> char {
    let code = (value & 0xffff_ffff) as u32;
    if code < 0x8000_0000
        && let Some(character) = char::from_u32(code)
    {
        return character;
    }
    '\u{FFFD}'
}

fn quote_char(character: char) -> String {
    match character {
        '\'' => String::from("'\\''"),
        '\\' => String::from("'\\\\'"),
        '\u{7}' => String::from("'\\a'"),
        '\u{8}' => String::from("'\\b'"),
        '\u{c}' => String::from("'\\f'"),
        '\n' => String::from("'\\n'"),
        '\r' => String::from("'\\r'"),
        '\t' => String::from("'\\t'"),
        '\u{b}' => String::from("'\\v'"),
        c if c < ' ' || c == '\x7f' => format!("'\\x{}'", hex(c as u32, 2)),
        c => format!("'{c}'"),
    }
}

const fn is_letter(byte: u8) -> bool {
    byte == b'_' || byte.is_ascii_alphabetic()
}

const fn hex_value(byte: u8) -> u8 {
    if byte.is_ascii_digit() {
        byte - b'0'
    } else if byte.is_ascii_lowercase() {
        byte - b'a' + 10
    } else {
        byte - b'A' + 10
    }
}

fn keyword_symbol(word: &str) -> Option<Symbol> {
    let bytes = word.as_bytes();
    match (bytes.len(), bytes[0]) {
        (2, b'a') if word == "as" => Some(Symbol::KeywordAs),
        (2, b'i') if word == "if" => Some(Symbol::KeywordIf),
        (2, b'i') if word == "is" => Some(Symbol::KeywordIs),
        (2, b'o') if word == "of" => Some(Symbol::KeywordOf),
        (3, b'f') if word == "for" => Some(Symbol::KeywordFor),
        (3, b'l') if word == "let" => Some(Symbol::KeywordLet),
        (4, b'e') if word == "else" => Some(Symbol::KeywordElse),
        (4, b'e') if word == "enum" => Some(Symbol::KeywordEnum),
        (4, b'f') if word == "from" => Some(Symbol::KeywordFrom),
        (4, b't') if word == "test" => Some(Symbol::KeywordTest),
        (4, b't') if word == "true" => Some(Symbol::KeywordTrue),
        (4, b'u') if word == "uses" => Some(Symbol::KeywordUses),
        (5, b'a') if word == "async" => Some(Symbol::KeywordAsync),
        (5, b'a') if word == "await" => Some(Symbol::KeywordAwait),
        (5, b'b') if word == "break" => Some(Symbol::KeywordBreak),
        (5, b'c') if word == "const" => Some(Symbol::KeywordConst),
        (5, b'f') if word == "false" => Some(Symbol::KeywordFalse),
        (5, b'm') if word == "match" => Some(Symbol::KeywordMatch),
        (5, b't') if word == "trait" => Some(Symbol::KeywordTrait),
        (5, b'w') if word == "while" => Some(Symbol::KeywordWhile),
        (5, b'y') if word == "yield" => Some(Symbol::KeywordYield),
        (6, b'e') if word == "export" => Some(Symbol::KeywordExport),
        (6, b'i') if word == "import" => Some(Symbol::KeywordImport),
        (6, b'r') if word == "return" => Some(Symbol::KeywordReturn),
        (6, b's') if word == "struct" => Some(Symbol::KeywordStruct),
        (7, b'd') if word == "derives" => Some(Symbol::KeywordDerives),
        (7, b'm') if word == "mutable" => Some(Symbol::KeywordMutable),
        (8, b'c') if word == "continue" => Some(Symbol::KeywordContinue),
        (8, b'f') if word == "function" => Some(Symbol::KeywordFunction),
        (9, b'i') if word == "implement" => Some(Symbol::KeywordImplement),
        (10, b'i') if word == "implements" => Some(Symbol::KeywordImplements),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use std::simd::u8x16;

    use super::{Symbol, TokenKind, lex_comments, lex_with_comments};
    use crate::simd_scan;

    #[test]
    fn simd_ident_cont_matches_lookup_table_for_all_256_bytes() {
        for byte in 0_u8..=u8::MAX {
            let uniform = u8x16::splat(byte);
            let expected = simd_scan::is_ident_cont_byte(byte);
            assert_eq!(
                simd_scan::ident_cont_mask(uniform).all(),
                expected,
                "ident_cont_mask mismatch at byte {byte:#x}"
            );
            let mut lanes = [b'a'; 16];
            lanes[15] = byte;
            assert_eq!(
                simd_scan::ident_cont_mask(u8x16::from_array(lanes)).all(),
                expected,
                "ident_cont_mask lane-15 mismatch at byte {byte:#x}"
            );
        }
    }

    #[test]
    fn swar_scanning_preserves_multibyte_columns_and_keywords() {
        let source = "          \t\r\nconst long_identifier_1234567890 = \"abcdefgh文字ijkl\" // comment 文字12345678\n/* block 文字 * 12345678 */\n";
        let (tokens, comments) =
            lex_with_comments(source).unwrap_or_else(|err| panic!("lex failed: {}", err.message));
        assert_eq!(tokens[0].kind, TokenKind::TokKeyword);
        assert_eq!(tokens[0].symbol, Symbol::KeywordConst);
        assert_eq!(tokens[0].text, "const");
        assert_eq!((tokens[0].line, tokens[0].column), (2, 1));
        assert_eq!(tokens[1].text, "long_identifier_1234567890");
        assert_eq!(tokens[3].text, "abcdefgh文字ijkl");
        assert_eq!(
            (tokens[3].line, tokens[3].column, tokens[3].end_column),
            (2, 36, 52)
        );
        assert_eq!(comments.len(), 2);
        assert_eq!(
            (
                comments[0].pos.line,
                comments[0].pos.column,
                comments[0].end.column
            ),
            (2, 53, 74)
        );
        assert_eq!(
            (
                comments[1].pos.line,
                comments[1].pos.column,
                comments[1].end.column
            ),
            (3, 1, 26)
        );
    }

    #[test]
    fn lex_comments_matches_lex_with_comments_across_tricky_literals() {
        let source = "\
/// doc comment
const s1 = \"// not a comment /* neither */ \\\" // still string\"
const s2 = \"escaped trailing backslash \\\\\" // real line comment
const c1 = '/'
const c2 = '\\'' // after char escape
/* block comment
   spanning lines */
const t = `prefix \\` // not comment
  ${
      /* } inside comment */
      1 + {
          const inner = \"/* nested } */\"
          // } inside interpolation line comment
          `nested ${ \"}`\" /* } */ } end`
      }
  }
  suffix // not comment` /* trailing block */ // trailing line
// unicode comment 文字
";
        let (_, expected) =
            lex_with_comments(source).unwrap_or_else(|err| panic!("lex failed: {}", err.message));
        let got = lex_comments(source);
        assert_eq!(
            got, expected,
            "lex_comments must match lex_with_comments exactly"
        );
        assert_eq!(got.len(), 7, "expected 7 top-level comments, got {got:?}");
    }

    #[test]
    fn lex_comments_survives_unterminated_inputs_and_crlf() {
        let unclosed =
            "// first\r\nconst a = \"unclosed\r\n/* unclosed block\r\n// hidden inside block";
        let comments = lex_comments(unclosed);
        assert_eq!(comments.len(), 2, "expected line + unclosed block comments");
        assert_eq!(comments[0].text, "// first\r", "expected CRLF line comment");
    }
}

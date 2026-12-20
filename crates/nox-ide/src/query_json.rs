//! JSON formatting for `narrac query`, ported from `tools/queryjson.nra`

pub(crate) use nox_check::driver::diagnostics::quote_json;
use nox_syntax::ast::Pos;

/// Source range in a package file; `end` is one column past the last character
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Location {
    pub(crate) file: String,
    pub(crate) start: Pos,
    pub(crate) end: Pos,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct InterfaceEntry {
    pub name: String,
    pub kind: String,
    pub signature: String,
    pub doc: String,
    pub location: Option<Location>,
    pub functions: Vec<String>,
}

#[must_use]
pub(crate) fn write_interface(json: bool, path: &str, entries: &[InterfaceEntry]) -> String {
    let mut parts = Vec::with_capacity(entries.len());
    for entry in entries {
        if json {
            let location_text = entry
                .location
                .as_ref()
                .map_or_else(|| "null".to_owned(), write_location);
            let doc_text = if entry.doc.is_empty() {
                String::new()
            } else {
                format!(", \"doc\": {}", quote_json(&entry.doc))
            };
            let functions_text = if entry.functions.is_empty() {
                String::new()
            } else {
                format!(", \"functions\": {}", write_string_list(&entry.functions))
            };
            parts.push(format!(
                "{{\"name\": {}, \"kind\": {}, \"signature\": {}{}{}, \"location\": {}}}",
                quote_json(&entry.name),
                quote_json(&entry.kind),
                quote_json(&entry.signature),
                doc_text,
                functions_text,
                location_text,
            ));
        } else {
            parts.push(format!("{}\n", entry.signature));
        }
    }
    if json {
        return format!(
            "{{\"query\": \"interface\", \"module\": {}, \"declarations\": [{}]}}\n",
            quote_json(path),
            parts.join(", "),
        );
    }
    if parts.is_empty() {
        return "(none)\n".to_owned();
    }
    parts.concat()
}

#[must_use]
pub(crate) fn split_lines(text: &str) -> Vec<&str> {
    text.split('\n').collect()
}

#[must_use]
pub(crate) fn find_doc_comment(lines: &[&str], line: i32) -> String {
    let mut last = usize::try_from(line - 1).unwrap_or(0).min(lines.len());
    while last > 0 && lines[last - 1].trim().starts_with('@') {
        last -= 1;
    }
    let mut first = last;
    while first > 0 && lines[first - 1].trim().starts_with("///") {
        first -= 1;
    }
    let mut parts = Vec::new();
    for &doc_line in &lines[first..last] {
        let trimmed = doc_line.trim();
        let part = trimmed.strip_prefix("///").unwrap_or(trimmed).trim();
        if !part.is_empty() {
            parts.push(part);
        }
    }
    parts.join(" ")
}

#[must_use]
pub(crate) fn write_string_list(items: &[String]) -> String {
    let quoted: Vec<String> = items.iter().map(|item| quote_json(item)).collect();
    format!("[{}]", quoted.join(", "))
}

fn write_pair(pos: Pos) -> String {
    format!("[{}, {}]", pos.line, pos.column)
}

#[must_use]
pub(crate) fn write_location(location: &Location) -> String {
    format!(
        "{{\"file\": {}, \"range\": {{\"start\": {}, \"end\": {}}}}}",
        quote_json(&location.file),
        write_pair(location.start),
        write_pair(location.end),
    )
}

#[must_use]
pub(crate) fn write_location_text(location: &Location) -> String {
    format!(
        "{}:{}:{}",
        location.file, location.start.line, location.start.column
    )
}

#[must_use]
pub(crate) fn write_diagnostic(file: &str, pos: Pos, code: &str, message: &str) -> String {
    let shown_code = if code.is_empty() { "E0000" } else { code };
    let head = format!(
        "{{\"code\": {}, \"severity\": \"error\", \"message\": {}",
        quote_json(shown_code),
        quote_json(message),
    );
    if file.is_empty() && pos.line == 0 {
        return format!("{head}, \"fixes\": []}}");
    }
    let pair = write_pair(pos);
    format!(
        "{head}, \"file\": {}, \"range\": {{\"start\": {pair}, \"end\": {pair}}}, \"fixes\": []}}",
        quote_json(file),
    )
}

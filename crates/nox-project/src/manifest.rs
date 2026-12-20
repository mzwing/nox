//! The `narra.toml` reader
//!
//! Reads the same subset of TOML as upstream: tables, arrays of tables, `key = value` with basic or
//! literal strings and arrays of strings, and comments. Bytes are compared as upstream does, and
//! white space is ASCII only

use nox_syntax::fixes::Fix;
use nox_syntax::parser;
use rustc_hash::FxHashSet;

use crate::textops;

/// One `[[binary]]` entry in `narra.toml`
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Binary {
    /// Binary output name
    pub name: String,
    /// `cli.run`: module path inside the package, then the function
    pub entry: String,
}

/// One entry in `[dependencies]` or `[overrides]`
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Dependency {
    /// The key in `[dependencies]`, also the import path prefix
    pub name: String,
    /// A URL or a local path
    pub git: String,
    /// `1.2.0`: the minimum version, tag `v1.2.0`
    pub version: String,
    /// `{ workspace = true }`: a member of this workspace; git and version are empty
    pub workspace: bool,
    /// 1-based line number of the entry in `narra.toml`
    pub line: i32,
}

/// One key-to-module mapping in `[exports]`
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExportEntry {
    /// The import path other packages write: the package name or `<name>/...`
    pub key: String,
    /// `src/streaming/reader.nra`: the module file the key stands for
    pub file: String,
    /// 1-based line number of the entry in `narra.toml`
    pub line: i32,
}

/// One `[c]` table, or one `[c.os.<name>]` table when `os` is set. The paths are as written,
/// relative to the package folder
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CTable {
    /// Empty for `[c]`, else the `Os` variant of `[c.os.<name>]`
    pub os: String,
    /// C source file paths or glob patterns, including `!` exclusions
    pub sources: Vec<String>,
    /// Header include directories relative to the C root
    pub include: Vec<String>,
    /// Preprocessor macro definitions
    pub defines: Vec<String>,
    /// `[c]` only: the upstream repository the paths are relative to; empty for the package folder
    pub git: String,
    /// `[c]` only: the tag of the upstream repository
    pub tag: String,
    /// The line of the table header
    pub line: i32,
}

/// The upstream repository and tag of a C package, both empty when its C files are in the package
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Upstream<'a> {
    /// Upstream repository URL, or empty when C files live in the package
    pub git: &'a str,
    /// Upstream git tag, or empty when C files live in the package
    pub tag: &'a str,
}

/// Parsed `narra.toml` manifest
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Manifest {
    /// Package name from `[package]`, or empty for a workspace root without a package
    pub name: String,
    /// Package version in `MAJOR.MINOR.PATCH` form, or empty when omitted
    pub version: String,
    /// `[[binary]]` targets declared in the manifest
    pub binaries: Vec<Binary>,
    /// Library search paths from `[link] search`
    pub search: Vec<String>,
    /// `[dependencies]` entries
    pub dependencies: Vec<Dependency>,
    /// `[overrides]`: read for every manifest, allowed in the root of a build only
    pub overrides: Vec<Dependency>,
    /// `[exports]`: empty when the package exposes every module
    pub exports: Vec<ExportEntry>,
    /// `[c]` and `[c.os.*]`, in file order
    pub c_tables: Vec<CTable>,
    /// Whether the manifest declares a `[workspace]` table
    pub is_workspace: bool,
    /// `[workspace]` `members`: the entries as written, `!` entries included
    pub members: Vec<String>,
}

/// An error of the loader. An empty file and line 0 print as a bare message
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LoadError {
    /// Empty for an error that is not a diagnostic
    pub code: String,
    /// File path associated with the error, or empty for a bare message
    pub file: String,
    /// 1-based line number, or 0 when unlocated
    pub line: i32,
    /// 1-based column number, or 0 when unlocated
    pub column: i32,
    /// Human-readable error message
    pub message: String,
    /// Optional quick fixes attached to the error
    pub fixes: Vec<Fix>,
}

impl LoadError {
    /// Creates a located [`LoadError`] with no quick fixes
    #[must_use]
    pub fn new(
        code: &str,
        file: impl Into<String>,
        line: i32,
        column: i32,
        message: String,
    ) -> Self {
        Self {
            code: code.to_owned(),
            file: file.into(),
            line,
            column,
            message,
            fixes: Vec::new(),
        }
    }

    /// An error that is not a diagnostic
    #[must_use]
    pub fn plain(message: String) -> Self {
        Self::new("", "", 0, 0, message)
    }
}

enum Value {
    Str(String),
    List(Vec<String>),
    Table(Vec<TableEntry>),
}

struct TableEntry {
    key: String,
    value: String,
    bare: bool,
}

fn to_line(line: usize) -> i32 {
    i32::try_from(line).unwrap_or(i32::MAX)
}

fn create_error(line: usize, code: &str, message: String) -> LoadError {
    LoadError::new(code, "narra.toml", to_line(line), 1, message)
}

fn is_c_table(table: &str) -> bool {
    table == "c" || table.starts_with("c.os.")
}

/// Parses a `narra.toml` manifest
///
/// # Errors
///
/// Returns a [`LoadError`] matching upstream `manifest.nra` codes and messages on invalid TOML,
/// missing required fields, or invalid values
pub fn parse_manifest(text: &str) -> Result<Manifest, LoadError> {
    let mut manifest = Manifest::default();
    let mut has_package = false;
    let mut has_members = false;
    let mut table = String::new();
    let mut in_binary = false;
    let mut binary_name = String::new();
    let mut binary_entry = String::new();
    let mut seen_tables = FxHashSet::default();
    let mut seen_keys = FxHashSet::default();
    let lines: Vec<&str> = text.split('\n').collect();
    let mut index = 0;
    while index < lines.len() {
        let line_number = index + 1;
        let line = textops::trim(strip_comment(lines[index]));
        index += 1;
        if line.is_empty() {
            continue;
        }
        if line.starts_with("[[") {
            if !line.ends_with("]]") {
                return Err(create_error(
                    line_number,
                    "E0405",
                    "expected `]]`".to_owned(),
                ));
            }
            if in_binary {
                manifest.binaries.push(Binary {
                    name: std::mem::take(&mut binary_name),
                    entry: std::mem::take(&mut binary_entry),
                });
            }
            table = format!("[[{}]]", textops::trim(&line[2..line.len() - 2]));
            in_binary = table == "[[binary]]";
            binary_name.clear();
            binary_entry.clear();
            seen_keys.clear();
            continue;
        }
        if line.starts_with('[') {
            if !line.ends_with(']') {
                return Err(create_error(
                    line_number,
                    "E0406",
                    "expected `]`".to_owned(),
                ));
            }
            if in_binary {
                manifest.binaries.push(Binary {
                    name: std::mem::take(&mut binary_name),
                    entry: std::mem::take(&mut binary_entry),
                });
                in_binary = false;
            }
            textops::trim(&line[1..line.len() - 1]).clone_into(&mut table);
            if !seen_tables.insert(table.clone()) {
                return Err(create_error(
                    line_number,
                    "E0407",
                    format!("the table [{table}] is written twice"),
                ));
            }
            seen_keys.clear();
            if is_c_table(&table) {
                manifest.c_tables.push(create_c_table(&table, line_number)?);
            }
            if table == "workspace" {
                manifest.is_workspace = true;
            }
            if table == "package" {
                has_package = true;
            }
            continue;
        }
        let known = matches!(
            table.as_str(),
            "package"
                | "link"
                | "dependencies"
                | "overrides"
                | "exports"
                | "workspace"
                | "[[binary]]"
        ) || is_c_table(&table);
        let Some(equals_at) = line.find('=') else {
            if !known {
                continue;
            }
            return Err(create_error(
                line_number,
                "E0408",
                "expected `key = value`".to_owned(),
            ));
        };
        let key = textops::trim(&line[..equals_at]);
        let mut raw = textops::trim(&line[equals_at + 1..]).to_owned();
        // An array may continue over several lines
        while raw.starts_with('[') && !is_closed_array(&raw) && index < lines.len() {
            raw.push(' ');
            raw.push_str(textops::trim(strip_comment(lines[index])));
            index += 1;
        }
        if !known {
            continue;
        }
        // [dependencies], [overrides] and [exports] have their own error for a repeated name
        let owns_repeats = matches!(table.as_str(), "dependencies" | "overrides" | "exports");
        if !seen_keys.insert(key.to_owned()) && !owns_repeats {
            return Err(create_error(
                line_number,
                "E0407",
                format!("the key {key} is written twice in [{table}]"),
            ));
        }
        let value = match parse_value(&raw) {
            Ok(value) => value,
            Err(error) if table == "dependencies" || table == "overrides" => {
                return Err(create_error(
                    line_number,
                    "E0435",
                    format!("dependency {key} is not a valid inline table: {error}"),
                ));
            }
            Err(error) => {
                return Err(create_error(
                    line_number,
                    "E0409",
                    format!("{key}: {error}"),
                ));
            }
        };
        match (table.as_str(), key) {
            ("workspace", "members") => {
                let Value::List(items) = value else {
                    return Err(create_error(
                        line_number,
                        "E0480",
                        "[workspace] members must be an array of strings".to_owned(),
                    ));
                };
                manifest.members = items;
                has_members = true;
            }
            ("workspace", _) => {
                return Err(create_error(
                    line_number,
                    "E0480",
                    format!("[workspace] has the unknown key {key}; it takes members"),
                ));
            }
            ("exports", _) => manifest.exports.push(read_export(key, value, line_number)?),
            ("dependencies", _) => {
                manifest
                    .dependencies
                    .push(read_dependency(key, value, line_number, true)?);
            }
            ("overrides", _) => {
                manifest
                    .overrides
                    .push(read_dependency(key, value, line_number, false)?);
            }
            ("package", "version") => {
                let Value::Str(version) = value else {
                    return Err(create_error(
                        line_number,
                        "E0412",
                        format!("{key} must be a string"),
                    ));
                };
                if !is_version(&version) {
                    return Err(create_error(
                        line_number,
                        "E0431",
                        format!(
                            "version {} is not MAJOR.MINOR.PATCH",
                            parser::quote_go(&version)
                        ),
                    ));
                }
                manifest.version = version;
            }
            ("package", "name") => {
                let package_name = match value {
                    Value::Str(name) if is_valid_package_name(&name) => name,
                    _ => {
                        return Err(create_error(
                            line_number,
                            "E0410",
                            "package name must be a string of letters, digits and `_`, starting with a letter"
                                .to_owned(),
                        ));
                    }
                };
                if package_name == "std" {
                    return Err(create_error(
                        line_number,
                        "E0411",
                        "package name \"std\" is reserved for the standard library".to_owned(),
                    ));
                }
                manifest.name = package_name;
            }
            ("[[binary]]", "name" | "entry") => {
                let Value::Str(text) = value else {
                    return Err(create_error(
                        line_number,
                        "E0412",
                        format!("{key} must be a string"),
                    ));
                };
                if key == "name" {
                    binary_name = text;
                } else {
                    binary_entry = text;
                }
            }
            ("link", "search") => {
                let Value::List(items) = value else {
                    return Err(create_error(
                        line_number,
                        "E0413",
                        format!("{key} must be an array of strings"),
                    ));
                };
                manifest.search = items;
            }
            (table, _) if is_c_table(table) => {
                if let Some(last) = manifest.c_tables.last_mut() {
                    if key == "git" || key == "tag" {
                        let upstream = read_upstream_key(table, key, value, line_number)?;
                        if key == "git" {
                            last.git = upstream;
                        } else {
                            last.tag = upstream;
                        }
                        continue;
                    }
                    let items = read_c_list(table, key, value, line_number)?;
                    match key {
                        "sources" => last.sources = items,
                        "include" => last.include = items,
                        _ => last.defines = items,
                    }
                }
            }
            // The libraries come from the `from` of extern blocks, so [link] holds only search
            ("link", _) => {
                return Err(create_error(
                    line_number,
                    "E1000",
                    format!("unknown key {key} in [link]; [link] takes search"),
                ));
            }
            _ => {}
        }
    }
    if in_binary {
        manifest.binaries.push(Binary {
            name: binary_name,
            entry: binary_entry,
        });
    }
    if manifest.is_workspace && !has_members {
        return Err(create_error(
            0,
            "E0480",
            "[workspace] needs members".to_owned(),
        ));
    }
    if manifest.name.is_empty() && (!manifest.is_workspace || has_package) {
        return Err(create_error(
            0,
            "E0414",
            "[package] needs a name".to_owned(),
        ));
    }
    let mut seen = FxHashSet::default();
    for binary in &manifest.binaries {
        if binary.name.is_empty() || binary.entry.is_empty() {
            return Err(create_error(
                0,
                "E0415",
                "each [[binary]] needs a name and an entry such as \"cli.run\"".to_owned(),
            ));
        }
        if !seen.insert(binary.name.as_str()) {
            return Err(create_error(
                0,
                "E0416",
                format!(
                    "two [[binary]] entries are named {}",
                    parser::quote_go(&binary.name)
                ),
            ));
        }
    }
    check_dependency_names(&manifest.dependencies, &manifest.name)?;
    check_dependency_names(&manifest.overrides, &manifest.name)?;
    check_export_keys(&manifest.exports, &manifest.name)?;
    check_upstreams(&manifest.c_tables)?;
    Ok(manifest)
}

const C_SYSTEMS: [&str; 4] = ["MacOS", "Linux", "Windows", "Wasi"];

fn create_c_table(table: &str, line: usize) -> Result<CTable, LoadError> {
    let os = table.strip_prefix("c.os.").unwrap_or_default();
    if table != "c" && !C_SYSTEMS.contains(&os) {
        return Err(create_error(
            line,
            "E1000",
            format!(
                "unknown system {} in [{table}]; the systems are {}",
                parser::quote_go(os),
                C_SYSTEMS.join(", ")
            ),
        ));
    }
    Ok(CTable {
        os: os.to_owned(),
        sources: Vec::new(),
        include: Vec::new(),
        defines: Vec::new(),
        git: String::new(),
        tag: String::new(),
        line: to_line(line),
    })
}

fn read_upstream_key(
    table: &str,
    key: &str,
    value: Value,
    line: usize,
) -> Result<String, LoadError> {
    if table != "c" {
        return Err(create_error(
            line,
            "E1000",
            format!("[{table}] has no key {key}; only [c] names an upstream"),
        ));
    }
    match value {
        Value::Str(text) if !text.is_empty() => Ok(text),
        _ => Err(create_error(
            line,
            "E0412",
            format!("{key} must be a non-empty string"),
        )),
    }
}

fn check_upstreams(tables: &[CTable]) -> Result<(), LoadError> {
    // `git` and `tag` come as a pair
    for table in tables {
        if table.git.is_empty() != table.tag.is_empty() {
            return Err(LoadError::new(
                "E1000",
                "narra.toml",
                table.line,
                1,
                "[c] needs both git and tag, or neither of them".to_owned(),
            ));
        }
    }
    Ok(())
}

/// Returns the upstream `git`/`tag` pair from the first `[c]` table that specifies one, or empty strings
#[must_use]
pub fn find_upstream(tables: &[CTable]) -> Upstream<'_> {
    tables.iter().find(|table| !table.git.is_empty()).map_or(
        Upstream { git: "", tag: "" },
        |table| Upstream {
            git: &table.git,
            tag: &table.tag,
        },
    )
}

fn read_c_list(
    table: &str,
    key: &str,
    value: Value,
    line: usize,
) -> Result<Vec<String>, LoadError> {
    if !matches!(key, "sources" | "include" | "defines") {
        return Err(create_error(
            line,
            "E1000",
            format!("unknown key {key} in [{table}]; [{table}] takes sources, include, defines"),
        ));
    }
    match value {
        Value::List(items) => Ok(items),
        _ => Err(create_error(
            line,
            "E0413",
            format!("{key} must be an array of strings"),
        )),
    }
}

fn read_export(key: &str, value: Value, line: usize) -> Result<ExportEntry, LoadError> {
    let export_key = if key.starts_with('"') || key.starts_with('\'') {
        match parse_string(key) {
            Ok((text, _)) => text,
            Err(error) => {
                return Err(create_error(
                    line,
                    "E0471",
                    format!("export key {key}: {error}"),
                ));
            }
        }
    } else {
        key.to_owned()
    };
    let Value::Str(file) = value else {
        return Err(create_error(
            line,
            "E0471",
            format!(
                "export {} must be a string, the module file such as \"src/index.nra\"",
                parser::quote_go(&export_key)
            ),
        ));
    };
    if !file.starts_with("src/") || file.strip_suffix(".nra").is_none() || file.len() <= 8 {
        return Err(create_error(
            line,
            "E0471",
            format!(
                "export {} names {}, which is not a module file; write a path such as \"src/index.nra\"",
                parser::quote_go(&export_key),
                parser::quote_go(&file)
            ),
        ));
    }
    Ok(ExportEntry {
        key: export_key,
        file,
        line: to_line(line),
    })
}

fn is_export_key(key: &str, package_name: &str) -> bool {
    key == package_name
        || key
            .strip_prefix(package_name)
            .and_then(|rest| rest.strip_prefix('/'))
            .is_some_and(|rest| !rest.is_empty())
}

fn check_export_keys(entries: &[ExportEntry], package_name: &str) -> Result<(), LoadError> {
    let mut keys = FxHashSet::default();
    for entry in entries {
        if !is_export_key(&entry.key, package_name) {
            return Err(LoadError::new(
                "E0470",
                "narra.toml",
                entry.line,
                1,
                format!(
                    "export key {} must be the package name {} or start with {}",
                    parser::quote_go(&entry.key),
                    parser::quote_go(package_name),
                    parser::quote_go(&format!("{package_name}/"))
                ),
            ));
        }
        if !keys.insert(entry.key.as_str()) {
            return Err(LoadError::new(
                "E0472",
                "narra.toml",
                entry.line,
                1,
                format!("two exports are named {}", parser::quote_go(&entry.key)),
            ));
        }
    }
    Ok(())
}

fn check_dependency_names(group: &[Dependency], package_name: &str) -> Result<(), LoadError> {
    let mut names = FxHashSet::default();
    for dependency in group {
        if dependency.name == "std" || dependency.name == package_name {
            return Err(LoadError::new(
                "E0433",
                "narra.toml",
                dependency.line,
                1,
                format!(
                    "a dependency cannot be named {}: it is the standard library or this package",
                    parser::quote_go(&dependency.name)
                ),
            ));
        }
        if !names.insert(dependency.name.as_str()) {
            return Err(LoadError::new(
                "E0434",
                "narra.toml",
                dependency.line,
                1,
                format!(
                    "two dependencies are named {}",
                    parser::quote_go(&dependency.name)
                ),
            ));
        }
    }
    Ok(())
}

fn read_dependency(
    key: &str,
    value: Value,
    line: usize,
    allow_workspace: bool,
) -> Result<Dependency, LoadError> {
    if !is_valid_package_name(key) {
        return Err(create_error(
            line,
            "E0436",
            format!(
                "dependency name {} must be letters, digits and `_`, starting with a letter",
                parser::quote_go(key)
            ),
        ));
    }
    let Value::Table(entries) = value else {
        return Err(create_error(
            line,
            "E0435",
            format!(
                "dependency {key} is not a valid inline table: expected {{ git = \"...\", version = \"1.2.0\" }}"
            ),
        ));
    };
    if let Some(entry) = entries.iter().find(|entry| entry.key == "workspace") {
        if !allow_workspace {
            return Err(create_error(
                line,
                "E0483",
                format!("override {key} takes git and version, not workspace"),
            ));
        }
        if entries.len() != 1 {
            return Err(create_error(
                line,
                "E0483",
                format!("dependency {key} takes no other key beside workspace"),
            ));
        }
        if !entry.bare || entry.value != "true" {
            return Err(create_error(
                line,
                "E0483",
                format!("dependency {key}: workspace must be true"),
            ));
        }
        return Ok(Dependency {
            name: key.to_owned(),
            git: String::new(),
            version: String::new(),
            workspace: true,
            line: to_line(line),
        });
    }
    let mut git = None;
    let mut version = None;
    for entry in entries {
        if entry.bare {
            return Err(create_error(
                line,
                "E0435",
                format!("dependency {key} is not a valid inline table: expected a string"),
            ));
        }
        match entry.key.as_str() {
            "git" if git.is_none() => git = Some(entry.value),
            "version" if version.is_none() => version = Some(entry.value),
            field => {
                return Err(create_error(
                    line,
                    "E0432",
                    format!(
                        "dependency {key} has an unknown or repeated key {}; it takes git and version",
                        parser::quote_go(field)
                    ),
                ));
            }
        }
    }
    let git = git.unwrap_or_default();
    let version = version.unwrap_or_default();
    if git.is_empty() || version.is_empty() {
        return Err(create_error(
            line,
            "E0430",
            format!("dependency {key} needs a git and a version"),
        ));
    }
    if !is_version(&version) {
        return Err(create_error(
            line,
            "E0431",
            format!(
                "version {} is not MAJOR.MINOR.PATCH",
                parser::quote_go(&version)
            ),
        ));
    }
    Ok(Dependency {
        name: key.to_owned(),
        git,
        version,
        workspace: false,
        line: to_line(line),
    })
}

/// The major version from `1.0.0` up, `0.MINOR` below it, and the whole version for `0.0.PATCH`
#[must_use]
pub fn find_compatibility_line(version: &str) -> &str {
    if !is_version(version) {
        return version;
    }
    let mut parts = version.split('.');
    let major_end = parts.next().map_or(0, str::len);
    if &version[..major_end] != "0" {
        return &version[..major_end];
    }
    let minor_end = major_end + 1 + parts.next().map_or(0, str::len);
    if &version[major_end + 1..minor_end] != "0" {
        return &version[..minor_end];
    }
    version
}

/// Whether `text` is a `SemVer` `MAJOR.MINOR.PATCH` triple with no leading zeros and parts fitting in `i64`
#[must_use]
pub fn is_version(text: &str) -> bool {
    let parts: Vec<&str> = text.split('.').collect();
    parts.len() == 3
        && parts.iter().all(|part| {
            // SemVer: a part has no leading zero unless it is 0 itself. A part that does not fit in
            // an int is rejected, not read as 0
            !(part.is_empty() || (part.len() > 1 && part.starts_with('0')))
                && part.bytes().all(|byte| byte.is_ascii_digit())
                && part.parse::<i64>().is_ok()
        })
}

/// Whether `name` starts with an ASCII letter and contains only ASCII letters, digits, or `_`
#[must_use]
pub fn is_valid_package_name(name: &str) -> bool {
    name.as_bytes().first().is_some_and(u8::is_ascii_alphabetic)
        && name
            .bytes()
            .all(|byte| byte == b'_' || byte.is_ascii_alphanumeric())
}

/// Returns `line` up to the first `#` outside single- or double-quoted strings
#[must_use]
pub fn strip_comment(line: &str) -> &str {
    let bytes = line.as_bytes();
    let mut quote = 0;
    let mut index = 0;
    while index < bytes.len() {
        let code = bytes[index];
        if quote != 0 {
            if code == b'\\' && quote == b'"' {
                index += 1;
            } else if code == quote {
                quote = 0;
            }
        } else if code == b'"' || code == b'\'' {
            quote = code;
        } else if code == b'#' {
            return &line[..index];
        }
        index += 1;
    }
    line
}

const fn is_closed_array(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut depth = 0;
    let mut quote = 0;
    let mut index = 0;
    while index < bytes.len() {
        let code = bytes[index];
        if quote != 0 {
            if code == b'\\' && quote == b'"' {
                index += 1;
            } else if code == quote {
                quote = 0;
            }
        } else if code == b'"' || code == b'\'' {
            quote = code;
        } else if code == b'[' {
            depth += 1;
        } else if code == b']' {
            depth -= 1;
        }
        index += 1;
    }
    depth == 0
}

fn parse_value(text: &str) -> Result<Value, String> {
    if text.starts_with('{') {
        return parse_inline_table(text);
    }
    if let Some(after) = text.strip_prefix('[') {
        let mut items = Vec::new();
        let mut rest = textops::trim(after);
        loop {
            if let Some(after) = rest.strip_prefix(']') {
                if !textops::trim(after).is_empty() {
                    return Err("unexpected text after the array".to_owned());
                }
                return Ok(Value::List(items));
            }
            let (item, consumed) = parse_string(rest)?;
            items.push(item);
            rest = textops::trim(&rest[consumed..]);
            if let Some(after) = rest.strip_prefix(',') {
                rest = textops::trim(after);
            } else if !rest.starts_with(']') {
                return Err("expected `,` or `]` in the array".to_owned());
            }
        }
    }
    let (item, consumed) = parse_string(text)?;
    if !textops::trim(&text[consumed..]).is_empty() {
        return Err("unexpected text after the string".to_owned());
    }
    Ok(Value::Str(item))
}

fn read_unicode_escape(text: &str, start: usize) -> Result<char, String> {
    const ERROR: &str = "unsupported escape \\u";
    let digits = text.get(start..start + 4).ok_or_else(|| ERROR.to_owned())?;
    if !digits.bytes().all(|byte| byte.is_ascii_hexdigit()) {
        return Err(ERROR.to_owned());
    }
    u32::from_str_radix(digits, 16)
        .ok()
        .and_then(char::from_u32)
        .ok_or_else(|| ERROR.to_owned())
}

/// Parses a basic or literal string at the start of `text`, returning the string and byte count
///
/// # Errors
///
/// Returns a diagnostic reason if `text` does not start with a quote, is unterminated, or holds an
/// unsupported escape sequence
pub fn parse_string(text: &str) -> Result<(String, usize), String> {
    let bytes = text.as_bytes();
    let Some(&quote @ (b'"' | b'\'')) = bytes.first() else {
        return Err("expected a string".to_owned());
    };
    let mut value = String::new();
    let mut index = 1;
    while index < bytes.len() {
        let code = bytes[index];
        if code == quote {
            return Ok((value, index + 1));
        }
        if code == b'\\' && quote == b'"' && index + 1 < bytes.len() {
            index += 1;
            match bytes[index] {
                b'n' => value.push('\n'),
                b't' => value.push('\t'),
                b'r' => value.push('\r'),
                b'u' => {
                    value.push(read_unicode_escape(text, index + 1)?);
                    index += 4;
                }
                escaped @ (b'"' | b'\\') => value.push(char::from(escaped)),
                other => return Err(format!("unsupported escape \\{}", char::from(other))),
            }
            index += 1;
            continue;
        }
        // Copy a whole character so multi-byte text stays valid
        let next = index + text[index..].chars().next().map_or(1, char::len_utf8);
        value.push_str(&text[index..next]);
        index = next;
    }
    Err("unterminated string".to_owned())
}

fn parse_inline_table(text: &str) -> Result<Value, String> {
    let mut entries = Vec::new();
    let mut rest = textops::trim(&text[1..]);
    let mut after_comma = false;
    loop {
        if let Some(after) = rest.strip_prefix('}') {
            if after_comma {
                return Err("a trailing comma is not allowed in an inline table".to_owned());
            }
            if !textops::trim(after).is_empty() {
                return Err("unexpected text after the table".to_owned());
            }
            return Ok(Value::Table(entries));
        }
        let equals_at = rest
            .find('=')
            .ok_or_else(|| "expected `key = value` in the table".to_owned())?;
        let key = textops::trim(&rest[..equals_at]);
        if key.is_empty() {
            return Err("expected a key in the table".to_owned());
        }
        let value_text = textops::trim(&rest[equals_at + 1..]);
        let (value, consumed, bare) =
            if value_text.starts_with("true") || value_text.starts_with("false") {
                // A bare boolean ends at the comma, the brace or the end of the text
                let stop = value_text.find([',', '}']).unwrap_or(value_text.len());
                let item = textops::trim(&value_text[..stop]);
                if item != "true" && item != "false" {
                    return Err("expected a string".to_owned());
                }
                (item.to_owned(), stop, true)
            } else {
                let (item, consumed) = parse_string(value_text)?;
                (item, consumed, false)
            };
        entries.push(TableEntry {
            key: key.to_owned(),
            value,
            bare,
        });
        rest = textops::trim(&value_text[consumed..]);
        after_comma = false;
        if let Some(after) = rest.strip_prefix(',') {
            rest = textops::trim(after);
            after_comma = true;
        } else if !rest.starts_with('}') {
            return Err("expected `,` or `}` in the table".to_owned());
        }
    }
}

//! Formatting configuration and TOML discovery for `nox-fmt` (`nox.toml` / `narra-fmt.toml` / `narra.toml`)

use std::path::Path;
use std::{env, fs};

use nox_config::{glob, toml};

/// Built-in formatting preset
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum FmtPreset {
    /// Standard formatting with `print_width = 100` and import sorting disabled
    #[default]
    Default,
    /// `@mzwing` preset with `print_width = 120` and ascending import sorting enabled
    Mzwing,
}

/// Sort direction applied when organizing imports
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum SortOrder {
    /// Ascending lexicographical order
    #[default]
    Asc,
    /// Descending lexicographical order
    Desc,
}

/// Import-sorting settings under `[sortImports]` or `[fmt.sortImports]`
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SortImportsConfig {
    /// Whether import sorting runs during formatting
    pub enable: bool,
    /// Whether blank lines separate import groups
    pub newlines_between: bool,
    /// Sort direction for import statements
    pub order: SortOrder,
}

/// Formatting options resolved from presets, defaults, and TOML config files
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FmtConfig {
    /// Target maximum line width in characters
    pub print_width: i32,
    /// Spaces per indentation level when `use_tabs` is `false`
    pub tab_width: i32,
    /// Whether to indent with tab characters instead of spaces
    pub use_tabs: bool,
    /// `true` for `"all"`, `false` for `"none"`
    pub trailing_comma: bool,
    /// Active preset supplying baseline option values
    pub preset: FmtPreset,
    /// Import-sorting options
    pub sort_imports: SortImportsConfig,
    /// Glob patterns of paths excluded from formatting
    pub ignores: Vec<String>,
    /// Own package name from `narra.toml` `[package]` when discovered, used to group internal imports
    pub package_name: Option<String>,
}

impl Default for FmtConfig {
    fn default() -> Self {
        create_default_config()
    }
}

impl FmtConfig {
    /// Returns a configuration initialized from `preset`
    #[must_use]
    pub const fn from_preset(preset: FmtPreset) -> Self {
        create_preset_config(preset)
    }

    /// Applies `preset` defaults while keeping existing `ignores` and `package_name`
    pub const fn apply_preset(&mut self, preset: FmtPreset) {
        self.preset = preset;
        match preset {
            FmtPreset::Default => {
                self.print_width = 100;
                self.tab_width = 2;
                self.use_tabs = false;
                self.trailing_comma = true;
                self.sort_imports = SortImportsConfig {
                    enable: false,
                    newlines_between: false,
                    order: SortOrder::Asc,
                };
            }
            FmtPreset::Mzwing => {
                self.print_width = 120;
                self.tab_width = 2;
                self.use_tabs = false;
                self.trailing_comma = true;
                self.sort_imports = SortImportsConfig {
                    enable: true,
                    newlines_between: false,
                    order: SortOrder::Asc,
                };
            }
        }
    }

    /// Returns `true` if `path` matches any configured ignore pattern
    #[must_use]
    pub fn is_ignored(&self, path: &str) -> bool {
        self.is_ignored_in(path, None)
    }

    /// Returns `true` if `path` matches any configured ignore pattern relative to `base_dir`
    #[must_use]
    pub fn is_ignored_in(&self, path: &str, base_dir: Option<&str>) -> bool {
        if self.ignores.is_empty() {
            return false;
        }
        let target = glob::normalize_slashes(path);
        let relative =
            base_dir.and_then(|root| glob::strip_base(&target, &glob::normalize_slashes(root)));
        self.ignores
            .iter()
            .any(|pattern| glob::matches_ignore_pattern(pattern, &target, relative))
    }

    pub(crate) const fn settings(&self) -> crate::printer::Settings {
        crate::printer::Settings {
            options: crate::doc::Options {
                print_width: self.print_width,
                tab_width: self.tab_width,
                use_tabs: self.use_tabs,
            },
            trailing_comma: self.trailing_comma,
        }
    }
}

/// Returns a configuration initialized with [`FmtPreset::Default`]
#[must_use]
pub const fn create_default_config() -> FmtConfig {
    FmtConfig {
        print_width: 100,
        tab_width: 2,
        use_tabs: false,
        trailing_comma: true,
        preset: FmtPreset::Default,
        sort_imports: SortImportsConfig {
            enable: false,
            newlines_between: false,
            order: SortOrder::Asc,
        },
        ignores: Vec::new(),
        package_name: None,
    }
}

/// Returns a configuration initialized with `preset`
#[must_use]
pub const fn create_preset_config(preset: FmtPreset) -> FmtConfig {
    let mut config = create_default_config();
    config.apply_preset(preset);
    config
}

fn create_error(file_name: &str, line: usize, message: &str) -> String {
    format!("{file_name}:{line}: {message}")
}

fn parse_positive(raw: &str, key: &str, file_name: &str, line: usize) -> Result<i32, String> {
    toml::parse_i32(raw, key, file_name, line)
        .ok()
        .filter(|&value| value >= 1)
        .ok_or_else(|| {
            create_error(
                file_name,
                line,
                &format!("{key} must be a positive integer"),
            )
        })
}

fn parse_string_choice<T: Copy>(
    raw: &str,
    file_name: &str,
    line: usize,
    message: &str,
    choices: &[(&str, T)],
) -> Result<T, String> {
    if let Ok(value) = toml::parse_string(raw, file_name, line)
        && let Some((_, picked)) = choices.iter().find(|&&(label, _)| label == value)
    {
        return Ok(*picked);
    }
    Err(create_error(file_name, line, message))
}

fn parse_sort_order(raw: &str, file_name: &str, line: usize) -> Result<SortOrder, String> {
    parse_string_choice(
        raw,
        file_name,
        line,
        "order must be \"asc\" or \"desc\"",
        &[("asc", SortOrder::Asc), ("desc", SortOrder::Desc)],
    )
}

fn parse_preset_value(raw: &str, file_name: &str, line: usize) -> Result<FmtPreset, String> {
    parse_string_choice(
        raw,
        file_name,
        line,
        "preset must be \"mzwing\" or \"default\"",
        &[
            ("mzwing", FmtPreset::Mzwing),
            ("default", FmtPreset::Default),
        ],
    )
}

fn split_top_level_entries(inner: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut start = 0_usize;
    while let Some(rel) = toml::scan_outside_quotes(&inner[start..], |_, byte| byte == b',') {
        let chunk = inner[start..start + rel].trim();
        if !chunk.is_empty() {
            parts.push(chunk);
        }
        start += rel + 1;
    }
    let tail = inner[start..].trim();
    if !tail.is_empty() {
        parts.push(tail);
    }
    parts
}

#[derive(Default)]
struct FmtOverrides {
    preset: Option<FmtPreset>,
    print_width: Option<i32>,
    tab_width: Option<i32>,
    use_tabs: Option<bool>,
    trailing_comma: Option<bool>,
    sort_enable: Option<bool>,
    sort_newlines_between: Option<bool>,
    sort_order: Option<SortOrder>,
    top_ignores: Option<Vec<String>>,
    ignores: Option<Vec<String>>,
    package_name: Option<String>,
}

impl FmtOverrides {
    fn resolve(self) -> FmtConfig {
        let mut config = create_preset_config(self.preset.unwrap_or_default());
        if let Some(v) = self.print_width {
            config.print_width = v;
        }
        if let Some(v) = self.tab_width {
            config.tab_width = v;
        }
        if let Some(v) = self.use_tabs {
            config.use_tabs = v;
        }
        if let Some(v) = self.trailing_comma {
            config.trailing_comma = v;
        }
        if let Some(v) = self.sort_enable {
            config.sort_imports.enable = v;
        }
        if let Some(v) = self.sort_newlines_between {
            config.sort_imports.newlines_between = v;
        }
        if let Some(v) = self.sort_order {
            config.sort_imports.order = v;
        }
        let mut combined_ignores = self.top_ignores.unwrap_or_default();
        if let Some(fmt_ignores) = self.ignores {
            for pattern in fmt_ignores {
                if !combined_ignores.contains(&pattern) {
                    combined_ignores.push(pattern);
                }
            }
        }
        if !combined_ignores.is_empty() {
            config.ignores = combined_ignores;
        }
        config.package_name = self.package_name;
        config
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ConfigKind {
    Manifest,
    Standalone,
    Nox,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Section {
    Root,
    Package,
    Fmt,
    SortImports,
    Other,
}

struct ParsedFmtConfig {
    config: FmtConfig,
    has_fmt: bool,
}

fn is_ignored_sibling_section(name: &str, is_array: bool) -> bool {
    (!is_array && matches!(name, "package" | "lint")) || name.starts_with("lint.")
}

fn uses_sectioned_fmt_toml(statements: &[(usize, String)]) -> bool {
    statements.iter().any(|(_, line)| {
        toml::table_header_name(line).is_some_and(|(is_array, name)| {
            toml::is_unified_section_header(name) || (!is_array && name == "package")
        })
    })
}

fn apply_sort_imports_entry(
    overrides: &mut FmtOverrides,
    key: &str,
    raw: &str,
    file_name: &str,
    line: usize,
) -> Result<(), String> {
    match key {
        "enable" => overrides.sort_enable = Some(toml::parse_bool(raw, key, file_name, line)?),
        "newlinesBetween" => {
            overrides.sort_newlines_between = Some(toml::parse_bool(raw, key, file_name, line)?);
        }
        "order" => overrides.sort_order = Some(parse_sort_order(raw, file_name, line)?),
        _ => {
            return Err(create_error(
                file_name,
                line,
                &format!("unknown key {key} in [sortImports]"),
            ));
        }
    }
    Ok(())
}

fn parse_inline_sort_imports(
    overrides: &mut FmtOverrides,
    raw: &str,
    file_name: &str,
    line: usize,
) -> Result<(), String> {
    if let Some(inner) = raw.strip_prefix('{').and_then(|s| s.strip_suffix('}')) {
        if overrides.sort_enable.is_none() {
            overrides.sort_enable = Some(true);
        }
        for entry in split_top_level_entries(inner) {
            let Some((k, v)) = toml::split_key_value(entry) else {
                return Err(create_error(file_name, line, "expected `key = value`"));
            };
            apply_sort_imports_entry(overrides, k.trim(), v.trim(), file_name, line)?;
        }
        return Ok(());
    }
    match raw {
        "true" => {
            overrides.sort_enable = Some(true);
            Ok(())
        }
        "false" => {
            overrides.sort_enable = Some(false);
            Ok(())
        }
        _ => Err(create_error(
            file_name,
            line,
            "sortImports must be true, false, or { ... }",
        )),
    }
}

fn apply_fmt_entry(
    overrides: &mut FmtOverrides,
    key: &str,
    raw: &str,
    file_name: &str,
    section_label: &str,
    line: usize,
) -> Result<(), String> {
    match key {
        "preset" => overrides.preset = Some(parse_preset_value(raw, file_name, line)?),
        "printWidth" => overrides.print_width = Some(parse_positive(raw, key, file_name, line)?),
        "tabWidth" => overrides.tab_width = Some(parse_positive(raw, key, file_name, line)?),
        "useTabs" => overrides.use_tabs = Some(toml::parse_bool(raw, key, file_name, line)?),
        "trailingComma" => {
            overrides.trailing_comma = Some(parse_string_choice(
                raw,
                file_name,
                line,
                "trailingComma must be \"all\" or \"none\"",
                &[("all", true), ("none", false)],
            )?);
        }
        "sortImports" => parse_inline_sort_imports(overrides, raw, file_name, line)?,
        "ignores" => overrides.ignores = Some(toml::parse_string_array(raw, file_name, line)?),
        _ => {
            return Err(create_error(
                file_name,
                line,
                &format!("unknown key {key} in {section_label}"),
            ));
        }
    }
    Ok(())
}

fn parse_config_internal(
    text: &str,
    file_name: &str,
    kind: ConfigKind,
) -> Result<ParsedFmtConfig, String> {
    let statements = toml::collect_logical_lines(text, file_name)?;
    parse_statements_internal(statements, file_name, kind)
}

fn parse_statements_internal(
    statements: Vec<(usize, String)>,
    file_name: &str,
    kind: ConfigKind,
) -> Result<ParsedFmtConfig, String> {
    let mut overrides = FmtOverrides::default();
    let mut has_fmt = false;
    let mut section = match kind {
        ConfigKind::Manifest => Section::Other,
        ConfigKind::Standalone => Section::Fmt,
        ConfigKind::Nox => Section::Root,
    };
    for (line_number, line) in statements {
        if let Some((is_array, name)) = toml::table_header_name(&line) {
            section = match name {
                "fmt" if !is_array => {
                    has_fmt = true;
                    Section::Fmt
                }
                "fmt.sortImports" if !is_array => {
                    has_fmt = true;
                    Section::SortImports
                }
                "sortImports" if !is_array && kind == ConfigKind::Standalone => {
                    has_fmt = true;
                    Section::SortImports
                }
                "package" if !is_array && kind == ConfigKind::Manifest => Section::Package,
                _ if kind != ConfigKind::Standalone
                    && is_ignored_sibling_section(name, is_array) =>
                {
                    Section::Other
                }
                _ if kind == ConfigKind::Manifest => Section::Other,
                _ => {
                    let display = if is_array {
                        format!("[[{name}]]")
                    } else {
                        format!("[{name}]")
                    };
                    return Err(create_error(
                        file_name,
                        line_number,
                        &format!("unknown section {display} in {file_name}"),
                    ));
                }
            };
            continue;
        }
        if section == Section::Other {
            continue;
        }
        if section == Section::Package {
            if let Some((k, v)) = toml::split_key_value(&line)
                && k.trim() == "name"
                && let Ok(pkg_name) = toml::parse_string(v, file_name, line_number)
            {
                overrides.package_name = Some(pkg_name);
            }
            continue;
        }
        let Some((key_raw, val_raw)) = toml::split_key_value(&line) else {
            return Err(create_error(
                file_name,
                line_number,
                "expected `key = value`",
            ));
        };
        let key = key_raw.trim();
        let raw = val_raw.trim();
        match section {
            Section::Root => {
                if key == "ignores" {
                    overrides.top_ignores =
                        Some(toml::parse_string_array(raw, file_name, line_number)?);
                    has_fmt = true;
                } else {
                    return Err(create_error(
                        file_name,
                        line_number,
                        &format!("unknown key {key} in {file_name}"),
                    ));
                }
            }
            Section::Fmt => {
                has_fmt = true;
                let label = if kind == ConfigKind::Standalone {
                    file_name
                } else {
                    "[fmt]"
                };
                apply_fmt_entry(&mut overrides, key, raw, file_name, label, line_number)?;
            }
            Section::SortImports => {
                has_fmt = true;
                apply_sort_imports_entry(&mut overrides, key, raw, file_name, line_number)?;
            }
            Section::Package | Section::Other => {}
        }
    }
    Ok(ParsedFmtConfig {
        config: overrides.resolve(),
        has_fmt,
    })
}

/// # Errors
/// Returns `narra.toml:<line>: <message>` on invalid keys or values in `[fmt]`
pub fn parse_fmt_config(text: &str) -> Result<FmtConfig, String> {
    parse_config_internal(text, "narra.toml", ConfigKind::Manifest).map(|parsed| parsed.config)
}

/// # Errors
/// Returns `narra-fmt.toml:<line>: <message>` on invalid keys or values
pub fn parse_narra_fmt_toml(text: &str) -> Result<FmtConfig, String> {
    parse_config_internal(text, "narra-fmt.toml", ConfigKind::Standalone)
        .map(|parsed| parsed.config)
}

/// # Errors
/// Returns `nox.toml:<line>: <message>` on invalid syntax, sections, keys, or values
pub fn parse_nox_toml(text: &str) -> Result<FmtConfig, String> {
    parse_config_internal(text, "nox.toml", ConfigKind::Nox).map(|parsed| parsed.config)
}

/// Parses formatting config from `text`, supporting unified (`nox.toml`), manifest (`narra.toml`),
/// or flat (`narra-fmt.toml`) schemas based on `file_name` and TOML sections (for `-c <path>`)
///
/// # Errors
/// Returns `<file_name>:<line>: <message>` on invalid syntax, sections, keys, or values
pub fn parse_fmt_config_auto(text: &str, file_name: &str) -> Result<FmtConfig, String> {
    let statements = toml::collect_logical_lines(text, file_name)?;
    let kind = match file_name {
        "narra.toml" => ConfigKind::Manifest,
        "nox.toml" | ".nox.toml" => ConfigKind::Nox,
        "narra-fmt.toml" | ".narra-fmt.toml" => ConfigKind::Standalone,
        _ if uses_sectioned_fmt_toml(&statements) => ConfigKind::Nox,
        _ => ConfigKind::Standalone,
    };
    parse_statements_internal(statements, file_name, kind).map(|parsed| parsed.config)
}

/// Loads and parses formatting config from an explicit file path (`-c <path>`)
///
/// # Errors
/// Returns an error if `path` cannot be read or contains invalid formatting config
pub fn load_fmt_config_file(path: &Path) -> Result<FmtConfig, String> {
    let text = fs::read_to_string(path)
        .map_err(|err| format!("failed to read {}: {err}", path.display()))?;
    let file_name = path
        .file_name()
        .and_then(|name| name.to_str())
        .unwrap_or("nox.toml");
    parse_fmt_config_auto(&text, file_name)
}

const fn windows_drive_len(path: &str) -> usize {
    let bytes = path.as_bytes();
    if cfg!(windows) && bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        2
    } else {
        0
    }
}

fn normalize_path(raw: &str) -> String {
    let stripped = glob::strip_verbatim_drive(raw);
    let normalized_sep = if cfg!(windows) {
        stripped.replace('\\', "/")
    } else {
        stripped.to_owned()
    };
    let drive_len = windows_drive_len(&normalized_sep);
    let prefix = &normalized_sep[..drive_len];
    let rest = &normalized_sep[drive_len..];
    let absolute = rest.starts_with('/');
    let mut segments: Vec<&str> = Vec::new();
    for segment in rest.split('/') {
        if segment.is_empty() || segment == "." {
            continue;
        }
        if segment == ".." && (absolute || segments.last().is_some_and(|&last| last != "..")) {
            segments.pop();
            continue;
        }
        segments.push(segment);
    }
    if absolute {
        format!("{prefix}/{}", segments.join("/"))
    } else if segments.is_empty() {
        if drive_len > 0 {
            prefix.to_owned()
        } else {
            String::from(".")
        }
    } else {
        format!("{prefix}{}", segments.join("/"))
    }
}

fn get_parent(path: &str) -> String {
    let drive_len = windows_drive_len(path);
    let prefix = &path[..drive_len];
    let rest = &path[drive_len..];
    if rest.starts_with('/') {
        return match rest.rsplit_once('/') {
            Some(("", _)) | None => format!("{prefix}/"),
            Some((parent, _)) => format!("{prefix}{parent}"),
        };
    }
    if path == "." {
        return String::from("..");
    }
    if path == ".." || path.ends_with("/..") {
        return format!("{path}/..");
    }
    match path.rsplit_once('/') {
        Some((parent, _)) => parent.to_owned(),
        None => String::from("."),
    }
}

/// Normalizes `path` against `PWD` when relative and returns it if `is_directory`, otherwise its parent
#[must_use]
pub fn get_directory(path: &str, is_directory: bool) -> String {
    let stripped = glob::strip_verbatim_drive(path);
    let drive_len = windows_drive_len(stripped);
    let is_abs = stripped.starts_with('/')
        || (drive_len > 0 && matches!(stripped.as_bytes().get(drive_len), Some(b'/' | b'\\')));
    let absolute = if !is_abs
        && let Ok(working) = env::var("PWD")
        && !working.is_empty()
    {
        format!("{working}/{stripped}")
    } else {
        stripped.to_owned()
    };
    let normalized = normalize_path(&absolute);
    if is_directory {
        normalized
    } else {
        get_parent(&normalized)
    }
}

struct ManifestInfo {
    has_package: bool,
    has_format: bool,
    package_name: Option<String>,
}

fn inspect_manifest(text: &str) -> ManifestInfo {
    let mut info = ManifestInfo {
        has_package: false,
        has_format: false,
        package_name: None,
    };
    let mut in_package = false;
    for raw_line in text.lines() {
        let line = toml::strip_comment(raw_line).trim();
        if let Some((is_array, name)) = toml::table_header_name(line) {
            in_package = !is_array && name == "package";
            match name {
                "package" if !is_array => info.has_package = true,
                "fmt" | "fmt.sortImports" if !is_array => info.has_format = true,
                _ => {}
            }
            continue;
        }
        if in_package
            && let Some((k, v)) = toml::split_key_value(line)
            && k.trim() == "name"
            && let Ok(pkg_name) = toml::parse_string(v, "narra.toml", 1)
        {
            info.package_name = Some(pkg_name);
        }
    }
    info
}

fn join_dir_file(dir: &str, file: &str) -> String {
    if dir.ends_with('/') {
        format!("{dir}{file}")
    } else {
        format!("{dir}/{file}")
    }
}

fn read_fmt_files_in(dir: &str) -> Result<Option<FmtConfig>, String> {
    let candidates = [
        ("nox.toml", ConfigKind::Nox, true),
        (".nox.toml", ConfigKind::Nox, true),
        ("narra-fmt.toml", ConfigKind::Standalone, false),
        (".narra-fmt.toml", ConfigKind::Standalone, false),
    ];
    for (name, kind, require_has_fmt) in candidates {
        let path = join_dir_file(dir, name);
        if Path::new(&path).exists() {
            let text = fs::read_to_string(&path).map_err(|err| err.to_string())?;
            let parsed = parse_config_internal(&text, name, kind)?;
            if !require_has_fmt || parsed.has_fmt {
                return Ok(Some(parsed.config));
            }
        }
    }
    Ok(None)
}

fn read_manifest_fmt_in(dir: &str) -> Result<Option<FmtConfig>, String> {
    let manifest = join_dir_file(dir, "narra.toml");
    if !Path::new(&manifest).exists() {
        return Ok(None);
    }
    let text = fs::read_to_string(&manifest).map_err(|err| err.to_string())?;
    if inspect_manifest(&text).has_format {
        parse_fmt_config(&text).map(Some)
    } else {
        Ok(None)
    }
}

fn read_package_name_in(dir: &str) -> Option<String> {
    let manifest = join_dir_file(dir, "narra.toml");
    let text = fs::read_to_string(&manifest).ok()?;
    inspect_manifest(&text).package_name
}

/// Searches `directory` and up to 64 parent directories for `nox.toml`, `.nox.toml`,
/// `narra-fmt.toml`, `.narra-fmt.toml`, or `[fmt]` in `narra.toml`
///
/// # Errors
/// Returns an error if a matching config cannot be read or has invalid entries
pub fn find_config(directory: &str) -> Result<FmtConfig, String> {
    find_config_with(directory, |_| None)
}

/// Like [`find_config`], delegating workspace lookup when a `[package]` lacks `[fmt]`
///
/// # Errors
/// Returns an error if a matching config cannot be read or has invalid entries
pub fn find_config_with(
    directory: &str,
    find_workspace_root: impl FnOnce(&str) -> Option<String>,
) -> Result<FmtConfig, String> {
    find_config_with_dir(directory, find_workspace_root).map(|(cfg, _)| cfg)
}

/// Like [`find_config_with`], also returning the directory containing the matched config (for relative `ignores`)
///
/// # Errors
/// Returns an error if a matching config cannot be read or has invalid entries
pub fn find_config_with_dir(
    directory: &str,
    find_workspace_root: impl FnOnce(&str) -> Option<String>,
) -> Result<(FmtConfig, Option<String>), String> {
    let mut current = normalize_path(directory);
    let mut known_package = None;
    for _ in 0..64 {
        if let Some(mut cfg) = read_fmt_files_in(&current)? {
            cfg.package_name = known_package.or_else(|| read_package_name_in(&current));
            return Ok((cfg, Some(current)));
        }
        let manifest = join_dir_file(&current, "narra.toml");
        if Path::new(&manifest).exists() {
            let text = fs::read_to_string(&manifest).map_err(|err| err.to_string())?;
            let info = inspect_manifest(&text);
            if known_package.is_none() {
                known_package.clone_from(&info.package_name);
            }
            if info.has_format {
                let mut cfg = parse_fmt_config(&text)?;
                if cfg.package_name.is_none() {
                    cfg.package_name = known_package;
                }
                return Ok((cfg, Some(current)));
            }
            if info.has_package {
                if let Some(root) = find_workspace_root(&current).map(|r| normalize_path(&r))
                    && let Some(mut ws_cfg) = read_fmt_files_in(&root)?
                        .map(Ok)
                        .or_else(|| read_manifest_fmt_in(&root).transpose())
                        .transpose()?
                {
                    ws_cfg.package_name = known_package;
                    return Ok((ws_cfg, Some(root)));
                }
                let mut cfg = create_default_config();
                cfg.package_name = known_package;
                return Ok((cfg, Some(current)));
            }
        }
        let next = get_parent(&current);
        if next == current {
            break;
        }
        current = next;
    }
    Ok((create_default_config(), None))
}

//! Lint configuration, presets, TOML parser, discovery, and glob matching

use std::borrow::Cow;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

pub use nox_config::glob::glob_matches;
use nox_config::{glob, toml};
use xxhash_rust::xxh3;

pub use crate::catalog::{
    AST_RULES_MASK, DIRECTIVE_RULES_MASK, FixFilter, FixKind, LintCategory, LintPreset,
    RULE_CATALOG, RuleId, RuleMeta, SEMANTIC_RULES_MASK, Severity, TYPE_AWARE_RULES_MASK,
    UNUSED_DISABLE_RULE, find_rule_meta,
};

const MZWING_NO_DEBUG_PRINT_DISABLED_GLOBS: &[&str] = &[
    "**/scripts/**",
    "**/cli/**",
    "**/cli.nra",
    "**/bin/**",
    "**/main.nra",
    "**/examples/**",
];

/// File-scoped rule override from `[[overrides]]`
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LintOverride {
    /// Glob patterns selecting files covered by this override
    pub files: Vec<String>,
    /// Rule severities replacing base configuration for matching files
    pub rules: BTreeMap<String, Severity>,
}

/// Complete lint configuration for a file or package
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LintConfig {
    /// Master switch enabling or disabling linting
    pub enable: bool,
    /// Baseline preset supplying default rule severities
    pub preset: LintPreset,
    /// Autofix safety filter applied during fixing
    pub fix_kind: FixFilter,
    /// Whether type-aware rules consume checker results when available
    pub type_aware: bool,
    /// Severity used for unused disable directives unless overridden per rule
    pub report_unused_disable_directives: Severity,
    /// Glob patterns and directory prefixes excluded from linting
    pub ignores: Vec<String>,
    /// Per-category severity overrides
    pub categories: BTreeMap<LintCategory, Severity>,
    /// Per-rule severity overrides keyed by canonical rule name
    pub rules: BTreeMap<String, Severity>,
    /// Ordered file-scoped override entries applied after base severities
    pub overrides: Vec<LintOverride>,
}

impl Default for LintConfig {
    fn default() -> Self {
        Self::from_preset(LintPreset::Mzwing)
    }
}

impl LintConfig {
    /// Creates a configuration initialized with `preset` and [`FixFilter::SafeFix`]
    #[must_use]
    pub const fn from_preset(preset: LintPreset) -> Self {
        Self {
            enable: true,
            preset,
            fix_kind: FixFilter::SafeFix,
            type_aware: true,
            report_unused_disable_directives: preset.default_unused_disable_severity(),
            ignores: Vec::new(),
            categories: BTreeMap::new(),
            rules: BTreeMap::new(),
            overrides: Vec::new(),
        }
    }

    /// Returns `true` when `rel_path` matches any configured ignore glob or directory prefix
    #[must_use]
    pub fn is_ignored(&self, rel_path: &str) -> bool {
        let normalized = normalize_rel_path(rel_path);
        self.ignores.iter().any(|pattern| {
            glob_matches(pattern, &normalized) || path_prefixes_match(pattern, &normalized)
        })
    }

    /// Resolves the effective severity of `rule_name` for `rel_path` after preset, category, rule, and override layers
    #[must_use]
    pub fn effective_severity(&self, rule_name: &str, rel_path: &str) -> Severity {
        if !self.enable {
            return Severity::Off;
        }
        let Some(meta) = find_rule_meta(rule_name) else {
            return Severity::Off;
        };
        let normalized = normalize_rel_path(rel_path);
        let debug_print_glob_off = self.is_debug_print_glob_disabled(rule_name, &normalized);
        let mut severity = self.base_rule_severity(meta, debug_print_glob_off);

        for entry in &self.overrides {
            if let Some(&override_sev) = entry.rules.get(rule_name)
                && entry
                    .files
                    .iter()
                    .any(|pattern| glob_matches(pattern, &normalized))
            {
                severity = override_sev;
            }
        }
        severity
    }

    /// Returns the bitmask of rules enabled for `rel_path` indexed by [`RuleId`]
    #[must_use]
    pub fn enabled_rule_mask(&self, rel_path: &str) -> u32 {
        self.resolved_rules(rel_path).0
    }

    /// Returns `true` when at least one comment-directive rule is active for `rel_path`
    #[must_use]
    pub fn has_enabled_directive_rules(&self, rel_path: &str) -> bool {
        if !self.enable {
            return false;
        }
        let (mask, _) = self.mask_for_ids(
            &[
                RuleId::CommentsNoUnlimitedDisable,
                RuleId::CommentsNoDuplicateDisable,
                RuleId::CommentsRequireIgnoreDescription,
                RuleId::UnusedDisableDirective,
            ],
            rel_path,
        );
        (mask & DIRECTIVE_RULES_MASK) != 0
    }

    pub(crate) fn resolved_rules(&self, rel_path: &str) -> (u32, [Severity; RuleId::ALL.len()]) {
        if !self.enable {
            return (0, [Severity::Off; RuleId::ALL.len()]);
        }
        self.mask_for_ids(&RuleId::ALL, rel_path)
    }

    fn base_rule_severity(&self, meta: RuleMeta, debug_print_glob_off: bool) -> Severity {
        if meta.name == UNUSED_DISABLE_RULE {
            self.rules
                .get(meta.name)
                .copied()
                .unwrap_or(self.report_unused_disable_directives)
        } else if let Some(&rule_sev) = self.rules.get(meta.name) {
            rule_sev
        } else if debug_print_glob_off {
            Severity::Off
        } else {
            self.categories
                .get(&meta.category)
                .copied()
                .unwrap_or_else(|| meta.default_for(self.preset))
        }
    }

    fn is_debug_print_glob_disabled(&self, rule_name: &str, normalized: &str) -> bool {
        self.preset == LintPreset::Mzwing
            && rule_name == "no-debug-print"
            && !self.rules.contains_key(rule_name)
            && MZWING_NO_DEBUG_PRINT_DISABLED_GLOBS
                .iter()
                .any(|pattern| glob_matches(pattern, normalized))
    }

    fn mask_for_ids(&self, ids: &[RuleId], rel_path: &str) -> (u32, [Severity; RuleId::ALL.len()]) {
        let mut mask = 0_u32;
        let mut severities = [Severity::Off; RuleId::ALL.len()];
        let normalized = normalize_rel_path(rel_path);
        let matching_overrides: Vec<&LintOverride> = self
            .overrides
            .iter()
            .filter(|entry| {
                entry
                    .files
                    .iter()
                    .any(|pattern| glob_matches(pattern, &normalized))
            })
            .collect();
        let debug_print_glob_off = ids.contains(&RuleId::NoDebugPrint)
            && self.is_debug_print_glob_disabled("no-debug-print", &normalized);

        for &id in ids {
            let meta = id.meta();
            let mut severity =
                self.base_rule_severity(meta, id == RuleId::NoDebugPrint && debug_print_glob_off);
            for entry in &matching_overrides {
                if let Some(&override_sev) = entry.rules.get(meta.name) {
                    severity = override_sev;
                }
            }
            severities[id as usize] = severity;
            if severity != Severity::Off {
                mask |= id.bit();
            }
        }
        (mask, severities)
    }

    /// Computes a stable `XXH3-64` digest of all effective configuration fields
    #[must_use]
    pub fn config_hash(&self) -> u64 {
        let mut bytes = Vec::with_capacity(256);
        bytes.push(u8::from(self.enable));
        bytes.extend_from_slice(self.preset.as_str().as_bytes());
        bytes.push(0);
        bytes.extend_from_slice(self.fix_kind.as_str().as_bytes());
        bytes.push(0);
        bytes.push(u8::from(self.type_aware));
        bytes.extend_from_slice(self.report_unused_disable_directives.as_str().as_bytes());
        bytes.push(0);
        encode_str_list(&mut bytes, &self.ignores);
        bytes.extend_from_slice(&(self.categories.len() as u64).to_le_bytes());
        for (&category, &severity) in &self.categories {
            bytes.extend_from_slice(category.as_str().as_bytes());
            bytes.push(b'=');
            bytes.extend_from_slice(severity.as_str().as_bytes());
            bytes.push(0);
        }
        encode_rule_map(&mut bytes, &self.rules);
        bytes.extend_from_slice(&(self.overrides.len() as u64).to_le_bytes());
        for entry in &self.overrides {
            encode_str_list(&mut bytes, &entry.files);
            encode_rule_map(&mut bytes, &entry.rules);
        }
        xxh3::xxh3_64(&bytes)
    }
}

fn encode_str_list(out: &mut Vec<u8>, items: &[String]) {
    out.extend_from_slice(&(items.len() as u64).to_le_bytes());
    for item in items {
        out.extend_from_slice(&(item.len() as u64).to_le_bytes());
        out.extend_from_slice(item.as_bytes());
    }
}

fn encode_rule_map(out: &mut Vec<u8>, rules: &BTreeMap<String, Severity>) {
    out.extend_from_slice(&(rules.len() as u64).to_le_bytes());
    for (name, severity) in rules {
        out.extend_from_slice(&(name.len() as u64).to_le_bytes());
        out.extend_from_slice(name.as_bytes());
        out.extend_from_slice(severity.as_str().as_bytes());
        out.push(0);
    }
}

/// Discovered lint config along with its source path
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoadedLintConfig {
    /// Parsed or defaulted lint configuration
    pub config: LintConfig,
    /// Directory containing the loaded config file, if discovered on disk
    pub config_dir: Option<PathBuf>,
    /// Path to the loaded config file, if discovered on disk
    pub config_file: Option<PathBuf>,
}

fn normalize_rel_path(path: &str) -> Cow<'_, str> {
    if !path.contains('\\') && !path.starts_with("./") && !path.starts_with('/') {
        return Cow::Borrowed(path);
    }
    let mut normalized = glob::normalize_slashes(path);
    while let Some(rest) = normalized.strip_prefix('/') {
        normalized = rest.to_owned();
    }
    Cow::Owned(normalized)
}

fn path_prefixes_match(pattern: &str, normalized_path: &str) -> bool {
    let clean_pat = normalize_rel_path(pattern.trim_end_matches('/'));
    let mut prefix = normalized_path;
    while let Some((parent, _)) = prefix.rsplit_once('/') {
        if glob_matches(&clean_pat, parent) {
            return true;
        }
        prefix = parent;
    }
    false
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TomlLayout {
    Flat,
    SectionedManifest,
    SectionedUnified,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Section {
    None,
    TopLevel,
    Root,
    Categories,
    Rules,
    Override,
    OverrideRules,
}

fn parse_toml_severity(raw: &str, file_label: &str, line: usize) -> Result<Severity, String> {
    let val = toml::parse_string(raw, file_label, line)?;
    Severity::parse(&val).ok_or_else(|| {
        format!(
            "{file_label}:{line}: severity must be \"off\"/\"allow\", \"warn\", or \"error\"/\"deny\""
        )
    })
}

fn detect_explicit_toml_layout(entries: &[(usize, String)]) -> TomlLayout {
    let uses_unified_sections = entries.iter().any(|(_, entry)| {
        toml::table_header_name(entry)
            .is_some_and(|(_, name)| toml::is_unified_section_header(name))
    });
    if uses_unified_sections {
        TomlLayout::SectionedUnified
    } else {
        TomlLayout::Flat
    }
}

#[derive(Default)]
struct LintTomlParseState {
    seen_lint: bool,
    preset: Option<LintPreset>,
    unused_disable: Option<Severity>,
    top_level_ignores: Vec<String>,
    lint_ignores: Option<Vec<String>>,
    config: LintConfig,
}

fn advance_section(
    entry: &str,
    line: usize,
    file_label: &str,
    layout: TomlLayout,
    state: &mut LintTomlParseState,
) -> Result<Option<Section>, String> {
    let Some((is_array, name)) = toml::table_header_name(entry) else {
        return Ok(None);
    };
    let next = match (layout, is_array) {
        (TomlLayout::SectionedManifest | TomlLayout::SectionedUnified, true) => {
            if name == "lint.overrides" {
                state.seen_lint = true;
                state.config.overrides.push(LintOverride::default());
                Section::Override
            } else {
                Section::None
            }
        }
        (TomlLayout::Flat, true) => {
            if name == "overrides" {
                state.config.overrides.push(LintOverride::default());
                Section::Override
            } else {
                return Err(format!("{file_label}:{line}: unknown table `[[{name}]]`"));
            }
        }
        (TomlLayout::SectionedManifest | TomlLayout::SectionedUnified, false) => match name {
            "lint" => {
                state.seen_lint = true;
                Section::Root
            }
            "lint.categories" => {
                state.seen_lint = true;
                Section::Categories
            }
            "lint.rules" => {
                state.seen_lint = true;
                Section::Rules
            }
            "lint.overrides.rules" => {
                state.seen_lint = true;
                if state.config.overrides.is_empty() {
                    return Err(format!(
                        "{file_label}:{line}: `[lint.overrides.rules]` without `[[lint.overrides]]`"
                    ));
                }
                Section::OverrideRules
            }
            _ => Section::None,
        },
        (TomlLayout::Flat, false) => match name {
            "categories" => Section::Categories,
            "rules" => Section::Rules,
            "overrides.rules" => {
                if state.config.overrides.is_empty() {
                    return Err(format!(
                        "{file_label}:{line}: `[overrides.rules]` without `[[overrides]]`"
                    ));
                }
                Section::OverrideRules
            }
            _ => return Err(format!("{file_label}:{line}: unknown table `[{name}]`")),
        },
    };
    Ok(Some(next))
}

fn apply_section_entry(
    section: Section,
    key: String,
    val_raw: &str,
    line: usize,
    file_label: &str,
    layout: TomlLayout,
    state: &mut LintTomlParseState,
) -> Result<(), String> {
    match section {
        Section::None => {}
        Section::TopLevel => match key.as_str() {
            "ignores" => {
                state.seen_lint = true;
                state.top_level_ignores = toml::parse_string_array(val_raw, file_label, line)?;
            }
            other => {
                return Err(format!(
                    "{file_label}:{line}: unknown top-level key `{other}` (use `[lint]` or `[fmt]`)"
                ));
            }
        },
        Section::Root => match key.as_str() {
            "enable" => state.config.enable = toml::parse_bool(val_raw, &key, file_label, line)?,
            "preset" => {
                let val = toml::parse_string(val_raw, file_label, line)?;
                state.preset = Some(LintPreset::parse(&val).ok_or_else(|| {
                    format!(
                        "{file_label}:{line}: preset must be \"mzwing\", \"recommended\", or \"none\""
                    )
                })?);
            }
            "fixKind" => {
                let val = toml::parse_string(val_raw, file_label, line)?;
                state.config.fix_kind = FixFilter::parse(&val).ok_or_else(|| {
                    format!(
                        "{file_label}:{line}: fixKind must be \"none\", \"safe_fix\", \"safe_fix_or_suggestion\", \"dangerous_fix\", or \"all\""
                    )
                })?;
            }
            "typeAware" => {
                state.config.type_aware = toml::parse_bool(val_raw, &key, file_label, line)?;
            }
            "reportUnusedDisableDirectives" => {
                let val = toml::parse_string(val_raw, file_label, line)?;
                state.unused_disable = Some(Severity::parse(&val).ok_or_else(|| {
                    format!(
                        "{file_label}:{line}: reportUnusedDisableDirectives must be \"off\", \"warn\", or \"error\""
                    )
                })?);
            }
            "ignores" => {
                state.lint_ignores = Some(toml::parse_string_array(val_raw, file_label, line)?);
            }
            other => {
                return Err(format!("{file_label}:{line}: unknown lint key `{other}`"));
            }
        },
        Section::Categories => {
            let category = LintCategory::parse(&key)
                .ok_or_else(|| format!("{file_label}:{line}: unknown category `{key}`"))?;
            let severity = parse_toml_severity(val_raw, file_label, line)?;
            state.config.categories.insert(category, severity);
        }
        Section::Rules => {
            let severity = parse_toml_severity(val_raw, file_label, line)?;
            state.config.rules.insert(key, severity);
        }
        Section::Override => match key.as_str() {
            "files" => {
                if let Some(current) = state.config.overrides.last_mut() {
                    current.files = toml::parse_string_array(val_raw, file_label, line)?;
                }
            }
            other => {
                let table_name = if layout == TomlLayout::Flat {
                    "[[overrides]]"
                } else {
                    "[[lint.overrides]]"
                };
                return Err(format!(
                    "{file_label}:{line}: unknown `{table_name}` key `{other}`"
                ));
            }
        },
        Section::OverrideRules => {
            let severity = parse_toml_severity(val_raw, file_label, line)?;
            if let Some(current) = state.config.overrides.last_mut() {
                current.rules.insert(key, severity);
            }
        }
    }
    Ok(())
}

fn parse_lint_entries(
    entries: Vec<(usize, String)>,
    file_label: &str,
    layout: TomlLayout,
) -> Result<Option<LintConfig>, String> {
    let mut section = match layout {
        TomlLayout::Flat => Section::Root,
        TomlLayout::SectionedManifest => Section::None,
        TomlLayout::SectionedUnified => Section::TopLevel,
    };
    let mut state = LintTomlParseState {
        seen_lint: layout == TomlLayout::Flat,
        ..LintTomlParseState::default()
    };

    for (line, entry) in entries {
        if let Some(next_sec) = advance_section(&entry, line, file_label, layout, &mut state)? {
            section = next_sec;
            continue;
        }
        if section == Section::None {
            continue;
        }
        let Some((key_raw, val_raw)) = toml::split_key_value(&entry) else {
            return Err(format!("{file_label}:{line}: expected `key = value`"));
        };
        let key = toml::parse_key(key_raw, file_label, line)?;
        apply_section_entry(section, key, val_raw, line, file_label, layout, &mut state)?;
    }

    if !state.seen_lint {
        return Ok(None);
    }
    let mut config = state.config;
    config.ignores = state.top_level_ignores;
    if let Some(extra) = state.lint_ignores {
        for pattern in extra {
            if !config.ignores.contains(&pattern) {
                config.ignores.push(pattern);
            }
        }
    }
    let chosen_preset = state.preset.unwrap_or(LintPreset::Mzwing);
    config.preset = chosen_preset;
    config.report_unused_disable_directives = state
        .unused_disable
        .unwrap_or_else(|| chosen_preset.default_unused_disable_severity());
    Ok(Some(config))
}

fn parse_with_layout(
    text: &str,
    file_label: &str,
    layout: TomlLayout,
) -> Result<Option<LintConfig>, String> {
    let entries = toml::collect_logical_lines(text, file_label)?;
    parse_lint_entries(entries, file_label, layout)
}

/// Parses a flat `narra-lint.toml` / `.narra-lint.toml` config file
///
/// # Errors
/// Returns a `<file>:<line>: <message>` error on invalid TOML keys or values
pub fn parse_lint_config(text: &str) -> Result<LintConfig, String> {
    Ok(parse_with_layout(text, "narra-lint.toml", TomlLayout::Flat)?.unwrap_or_default())
}

/// Parses optional `[lint]` sections inside a unified `nox.toml` / `.nox.toml` file
///
/// # Errors
/// Returns an error if top-level `ignores` or `[lint*]` sections contain invalid keys or values
pub fn parse_nox_toml_lint(text: &str) -> Result<Option<LintConfig>, String> {
    parse_with_layout(text, "nox.toml", TomlLayout::SectionedUnified)
}

/// Parses optional `[lint]` sections inside a `narra.toml` file
///
/// # Errors
/// Returns an error if `[lint*]` sections contain invalid keys or values
pub fn parse_narra_toml_lint(text: &str) -> Result<Option<LintConfig>, String> {
    parse_with_layout(text, "narra.toml", TomlLayout::SectionedManifest)
}

fn read_and_parse_lint_file(
    path: &Path,
    layout: Option<TomlLayout>,
) -> Result<(Option<LintConfig>, String), String> {
    let text = fs::read_to_string(path).map_err(|err| format!("{}: {err}", path.display()))?;
    let label = path.display().to_string();
    let entries = toml::collect_logical_lines(&text, &label)?;
    let chosen_layout = layout.unwrap_or_else(|| detect_explicit_toml_layout(&entries));
    let config = parse_lint_entries(entries, &label, chosen_layout)?;
    Ok((config, text))
}

/// Reads an explicit config path (`nox.toml`, `.nox.toml`, `narra-lint.toml`, `.narra-lint.toml`,
/// `narra.toml`, or custom sectioned/flat TOML)
///
/// # Errors
/// Returns an error if reading or parsing `path` fails
pub fn load_lint_config_file(path: &Path) -> Result<LintConfig, String> {
    let layout = match path.file_name().and_then(|name| name.to_str()) {
        Some("narra.toml") => Some(TomlLayout::SectionedManifest),
        Some("nox.toml" | ".nox.toml") => Some(TomlLayout::SectionedUnified),
        _ => None,
    };
    let (config, _) = read_and_parse_lint_file(path, layout)?;
    Ok(config.unwrap_or_default())
}

/// Walks upward from `start_path` checking `nox.toml`, `.nox.toml`, `narra-lint.toml`,
/// `.narra-lint.toml`, and `[lint]` in `narra.toml`
///
/// # Errors
/// Returns an error if a discovered lint config file cannot be read or parsed
pub fn discover_lint_config(start_path: &Path) -> Result<LoadedLintConfig, String> {
    let start_dir = if start_path.is_dir() {
        start_path.to_path_buf()
    } else {
        start_path
            .parent()
            .filter(|parent| !parent.as_os_str().is_empty())
            .map_or_else(|| PathBuf::from("."), Path::to_path_buf)
    };
    let abs_start = fs::canonicalize(&start_dir).unwrap_or(start_dir);
    let mut dir = Some(abs_start.as_path());
    while let Some(current) = dir {
        for (name, layout) in [
            ("nox.toml", TomlLayout::SectionedUnified),
            (".nox.toml", TomlLayout::SectionedUnified),
            ("narra-lint.toml", TomlLayout::Flat),
            (".narra-lint.toml", TomlLayout::Flat),
        ] {
            let candidate = current.join(name);
            if candidate.is_file() {
                let (maybe_config, _) = read_and_parse_lint_file(&candidate, Some(layout))?;
                if let Some(config) = maybe_config {
                    return Ok(LoadedLintConfig {
                        config,
                        config_dir: Some(current.to_path_buf()),
                        config_file: Some(candidate),
                    });
                }
            }
        }
        let manifest = current.join("narra.toml");
        if manifest.is_file() {
            let (maybe_config, text) =
                read_and_parse_lint_file(&manifest, Some(TomlLayout::SectionedManifest))?;
            if let Some(config) = maybe_config {
                return Ok(LoadedLintConfig {
                    config,
                    config_dir: Some(current.to_path_buf()),
                    config_file: Some(manifest),
                });
            }
            if toml::manifest_declares_workspace(&text) {
                break;
            }
        }
        dir = current.parent();
    }
    Ok(LoadedLintConfig {
        config: LintConfig::default(),
        config_dir: None,
        config_file: None,
    })
}

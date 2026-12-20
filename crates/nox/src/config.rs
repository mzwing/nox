use std::path::Path;

use nox_db::LintConfigOverride;
use nox_fmt::{FmtConfig, FmtPreset, SortOrder};
use nox_lint::{FixFilter, LintPreset, Severity};
use serde_json::Value;

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct LspLintConfig {
    pub(crate) enable: Option<bool>,
    pub(crate) preset: Option<LintPreset>,
    pub(crate) fix_kind: Option<FixFilter>,
    pub(crate) type_aware: Option<bool>,
    pub(crate) report_unused_disable_directives: Option<Severity>,
}

impl LspLintConfig {
    pub(crate) const fn to_lint_override(&self, serial: bool) -> LintConfigOverride {
        LintConfigOverride {
            enable: match self.enable {
                Some(flag) => Some(flag),
                None if serial => Some(false),
                None => None,
            },
            preset: self.preset,
            fix_kind: self.fix_kind,
            type_aware: self.type_aware,
            report_unused_disable_directives: self.report_unused_disable_directives,
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct LspFmtConfig {
    pub(crate) preset: Option<FmtPreset>,
    pub(crate) sort_imports: Option<bool>,
    pub(crate) newlines_between: Option<bool>,
    pub(crate) sort_order: Option<SortOrder>,
}

impl LspFmtConfig {
    pub(crate) const fn apply_to_fmt(&self, config: &mut FmtConfig) {
        if let Some(preset) = self.preset {
            config.apply_preset(preset);
        }
        if let Some(enable) = self.sort_imports {
            config.sort_imports.enable = enable;
        }
        if let Some(newlines_between) = self.newlines_between {
            config.sort_imports.newlines_between = newlines_between;
        }
        if let Some(order) = self.sort_order {
            config.sort_imports.order = order;
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ServerConfig {
    pub(crate) narrac_path: String,
    pub(crate) check_on_save: bool,
    pub(crate) native_diagnostics: bool,
    pub(crate) lint: LspLintConfig,
    pub(crate) fmt: LspFmtConfig,
}

impl Default for ServerConfig {
    fn default() -> Self {
        Self::for_serial(false)
    }
}

impl ServerConfig {
    pub(crate) fn for_serial(serial: bool) -> Self {
        let mut lint = LspLintConfig::default();
        if serial {
            lint.enable = Some(false);
        }
        Self {
            narrac_path: "narrac".to_owned(),
            check_on_save: true,
            native_diagnostics: true,
            lint,
            fmt: LspFmtConfig::default(),
        }
    }

    /// Merge trusted `initializationOptions`, including optional `narracPath` validation
    pub(crate) fn apply_init_options(&mut self, value: &Value) -> bool {
        self.apply_value(value, true)
    }

    /// Merge runtime client settings (`didChangeConfiguration` / `workspace/configuration`), ignoring `narracPath`
    pub(crate) fn apply_workspace_settings(&mut self, value: &Value) -> bool {
        self.apply_value(value, false)
    }

    fn apply_value(&mut self, value: &Value, allow_narrac_path: bool) -> bool {
        if !value.is_object() {
            return false;
        }
        let mut changed = false;

        // Clients wrap server settings under `"nox"`, `"narra"`, or `"narrac"`, or pass keys flat
        for section in ["nox", "narra", "narrac"] {
            if let Some(nested) = value.get(section) {
                changed |= self.apply_flat_object(nested, allow_narrac_path);
            }
        }
        changed |= self.apply_flat_object(value, allow_narrac_path);
        changed
    }

    fn apply_flat_object(&mut self, value: &Value, allow_narrac_path: bool) -> bool {
        let Some(obj) = value.as_object() else {
            return false;
        };
        let mut changed = (allow_narrac_path
            && set_valid_narrac_path(&mut self.narrac_path, obj.get("narracPath")))
            | set_bool(&mut self.check_on_save, obj.get("checkOnSave"))
            | set_bool(&mut self.native_diagnostics, obj.get("nativeDiagnostics"));
        if let Some(lint_val) = obj.get("lint") {
            changed |= self.lint.apply_value(lint_val);
        }
        if let Some(fmt_val) = obj.get("fmt") {
            changed |= self.fmt.apply_value(fmt_val);
        }
        changed
    }
}

impl LspLintConfig {
    fn apply_value(&mut self, value: &Value) -> bool {
        match value {
            Value::Bool(enable) => set_opt_value(&mut self.enable, *enable),
            Value::Object(obj) => {
                set_opt_bool(&mut self.enable, obj.get("enable"))
                    | set_opt_mapped(&mut self.preset, obj.get("preset"), LintPreset::parse)
                    | set_opt_mapped(&mut self.fix_kind, obj.get("fixKind"), FixFilter::parse)
                    | set_opt_bool(&mut self.type_aware, obj.get("typeAware"))
                    | set_opt_mapped(
                        &mut self.report_unused_disable_directives,
                        obj.get("reportUnusedDisableDirectives"),
                        |text| {
                            matches!(text, "off" | "warn" | "error")
                                .then(|| Severity::parse(text))?
                        },
                    )
            }
            _ => false,
        }
    }
}

impl LspFmtConfig {
    fn apply_value(&mut self, value: &Value) -> bool {
        let Some(obj) = value.as_object() else {
            return false;
        };
        let mut changed = set_opt_mapped(&mut self.preset, obj.get("preset"), |s| match s {
            "mzwing" => Some(FmtPreset::Mzwing),
            "default" => Some(FmtPreset::Default),
            _ => None,
        });
        if let Some(sort) = obj.get("sortImports") {
            match sort {
                Value::Bool(flag) => {
                    changed |= set_opt_value(&mut self.sort_imports, *flag);
                }
                Value::Object(table) => {
                    changed |= set_opt_bool(&mut self.sort_imports, table.get("enable"))
                        | set_opt_bool(&mut self.newlines_between, table.get("newlinesBetween"))
                        | set_opt_mapped(&mut self.sort_order, table.get("order"), |s| match s {
                            "asc" => Some(SortOrder::Asc),
                            "desc" => Some(SortOrder::Desc),
                            _ => None,
                        });
                }
                _ => {}
            }
        }
        changed
    }
}

fn is_valid_narrac_path(text: &str) -> bool {
    !text.is_empty()
        && !text.contains('\0')
        && ((!text.contains('/') && !text.contains('\\')) || Path::new(text).is_absolute())
}

fn set_valid_narrac_path(target: &mut String, value: Option<&Value>) -> bool {
    if let Some(Value::String(text)) = value
        && is_valid_narrac_path(text)
        && *target != *text
    {
        target.clone_from(text);
        return true;
    }
    false
}

const fn set_bool(target: &mut bool, value: Option<&Value>) -> bool {
    if let Some(Value::Bool(flag)) = value
        && *target != *flag
    {
        *target = *flag;
        return true;
    }
    false
}

fn set_opt_value<T: PartialEq>(target: &mut Option<T>, value: T) -> bool {
    if target.as_ref() == Some(&value) {
        false
    } else {
        *target = Some(value);
        true
    }
}

fn set_opt_bool(target: &mut Option<bool>, value: Option<&Value>) -> bool {
    if let Some(Value::Bool(flag)) = value {
        set_opt_value(target, *flag)
    } else {
        false
    }
}

fn set_opt_mapped<T: PartialEq>(
    target: &mut Option<T>,
    value: Option<&Value>,
    parse: fn(&str) -> Option<T>,
) -> bool {
    if let Some(Value::String(text)) = value
        && let Some(parsed) = parse(text)
    {
        return set_opt_value(target, parsed);
    }
    false
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    #[test]
    fn serial_mode_disables_lint_unless_explicitly_enabled() {
        let mut serial = ServerConfig::for_serial(true);
        assert_eq!(serial.lint.to_lint_override(true).enable, Some(false));
        assert_eq!(
            ServerConfig::for_serial(false)
                .lint
                .to_lint_override(false)
                .enable,
            None
        );

        assert!(!serial.apply_init_options(&json!({ "checkOnSave": true })));
        assert_eq!(serial.lint.to_lint_override(true).enable, Some(false));

        assert!(serial.apply_init_options(&json!({ "lint": true })));
        assert_eq!(serial.lint.to_lint_override(true).enable, Some(true));
    }

    #[test]
    fn parses_lint_and_fmt_overrides() {
        let mut cfg = ServerConfig::default();
        assert!(cfg.apply_init_options(&json!({
            "nox": {
                "lint": {
                    "enable": false,
                    "preset": "recommended",
                    "fixKind": "all",
                    "typeAware": false,
                    "reportUnusedDisableDirectives": "warn"
                },
                "fmt": {
                    "preset": "mzwing",
                    "sortImports": { "enable": true, "newlinesBetween": false, "order": "desc" }
                }
            }
        })));
        let custom_abs = if cfg!(windows) {
            "C:/custom/narrac.exe"
        } else {
            "/custom/narrac"
        };
        let hijacked_abs = if cfg!(windows) {
            "C:/hijacked/narrac.exe"
        } else {
            "/hijacked/narrac"
        };
        let also_hijacked_abs = if cfg!(windows) {
            "C:/also-hijacked/narrac.exe"
        } else {
            "/also-hijacked/narrac"
        };
        let ignored_abs = if cfg!(windows) {
            "C:/ignored/narrac.exe"
        } else {
            "/ignored/narrac"
        };

        let mut legacy_cfg = ServerConfig::default();
        assert!(legacy_cfg.apply_init_options(&json!({
            "narra": { "checkOnSave": false },
            "narrac": { "narracPath": custom_abs }
        })));
        assert!(!legacy_cfg.check_on_save);
        assert_eq!(legacy_cfg.narrac_path, custom_abs);
        assert!(legacy_cfg.apply_init_options(&json!({ "narracPath": "custom-narrac" })));
        assert_eq!(legacy_cfg.narrac_path, "custom-narrac");

        for bad in ["./evil", "../evil", "bin/narrac", ".\\evil", ""] {
            assert!(!legacy_cfg.apply_init_options(&json!({ "narracPath": bad })));
            assert_eq!(legacy_cfg.narrac_path, "custom-narrac");
        }
        if cfg!(windows) {
            for drive_rel in ["/evil", "\\evil"] {
                assert!(!legacy_cfg.apply_init_options(&json!({ "narracPath": drive_rel })));
                assert_eq!(legacy_cfg.narrac_path, "custom-narrac");
            }
        }
        assert!(!legacy_cfg.apply_workspace_settings(&json!({
            "nox": { "narracPath": hijacked_abs },
            "narracPath": also_hijacked_abs
        })));
        assert_eq!(legacy_cfg.narrac_path, "custom-narrac");
        assert!(legacy_cfg.apply_workspace_settings(&json!({
            "nox": { "narracPath": ignored_abs, "checkOnSave": true }
        })));
        assert!(legacy_cfg.check_on_save);
        assert_eq!(legacy_cfg.narrac_path, "custom-narrac");
        assert_eq!(cfg.lint.enable, Some(false));
        assert_eq!(cfg.lint.preset, Some(LintPreset::Recommended));
        assert_eq!(cfg.lint.fix_kind, Some(FixFilter::All));
        assert_eq!(cfg.lint.type_aware, Some(false));
        assert_eq!(
            cfg.lint.report_unused_disable_directives,
            Some(Severity::Warn)
        );
        assert_eq!(cfg.fmt.preset, Some(FmtPreset::Mzwing));
        assert_eq!(cfg.fmt.sort_imports, Some(true));
        assert_eq!(cfg.fmt.newlines_between, Some(false));
        assert_eq!(cfg.fmt.sort_order, Some(SortOrder::Desc));
    }
}

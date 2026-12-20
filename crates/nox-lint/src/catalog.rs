//! Built-in rule metadata catalog, presets, categories, severity, and autofix filters

/// Built-in configuration preset
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum LintPreset {
    /// Strict `@mzwing` preset enabling style, perf, and unused-disable checks
    #[default]
    Mzwing,
    /// Baseline correctness and suspicious rule set
    Recommended,
    /// Starts with all built-in rules disabled
    None,
}

impl LintPreset {
    /// Parses a preset name from config text, returning `None` for unknown values
    #[must_use]
    pub fn parse(text: &str) -> Option<Self> {
        match text {
            "mzwing" => Some(Self::Mzwing),
            "recommended" => Some(Self::Recommended),
            "none" => Some(Self::None),
            _ => None,
        }
    }

    /// Returns the canonical TOML string representation of this preset
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Mzwing => "mzwing",
            Self::Recommended => "recommended",
            Self::None => "none",
        }
    }

    /// Returns the default severity for `unused-disable-directive` under this preset
    #[must_use]
    pub const fn default_unused_disable_severity(self) -> Severity {
        match self {
            Self::Mzwing => Severity::Error,
            Self::Recommended | Self::None => Severity::Off,
        }
    }
}

/// Rule category matching oxlint categories
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum LintCategory {
    /// Code that is almost certainly wrong or broken
    Correctness,
    /// Code that is likely unintended or fragile
    Suspicious,
    /// Formatting and idiomatic style conventions
    Style,
    /// Performance improvements and redundant work
    Perf,
    /// Stricter rules that may have occasional false positives
    Pedantic,
    /// Rules that forbid specific constructs or patterns
    Restriction,
}

impl LintCategory {
    /// Parses a category name from config text, returning `None` for unknown values
    #[must_use]
    pub fn parse(text: &str) -> Option<Self> {
        match text {
            "correctness" => Some(Self::Correctness),
            "suspicious" => Some(Self::Suspicious),
            "style" => Some(Self::Style),
            "perf" => Some(Self::Perf),
            "pedantic" => Some(Self::Pedantic),
            "restriction" => Some(Self::Restriction),
            _ => None,
        }
    }

    /// Returns the canonical TOML string representation of this category
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Correctness => "correctness",
            Self::Suspicious => "suspicious",
            Self::Style => "style",
            Self::Perf => "perf",
            Self::Pedantic => "pedantic",
            Self::Restriction => "restriction",
        }
    }
}

/// Configured or emitted severity level for a rule or category
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Severity {
    /// Disables the rule or category
    Off,
    /// Emits a warning diagnostic
    Warn,
    /// Emits an error diagnostic
    #[default]
    Error,
}

impl Severity {
    /// Parses a severity level (`off`/`allow`, `warn`, or `error`/`deny`)
    #[must_use]
    pub fn parse(text: &str) -> Option<Self> {
        match text {
            "off" | "allow" => Some(Self::Off),
            "warn" => Some(Self::Warn),
            "error" | "deny" => Some(Self::Error),
            _ => None,
        }
    }

    /// Returns the canonical string representation of this severity
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Off => "off",
            Self::Warn => "warn",
            Self::Error => "error",
        }
    }
}

/// Safety classification of an individual lint autofix
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum FixKind {
    /// Behavior-preserving fix safe to apply automatically
    #[default]
    SafeFix,
    /// Useful rewrite that may slightly alter semantics or intent
    Suggestion,
    /// Fix that can change observable behavior or drop code
    DangerousFix,
}

impl FixKind {
    /// Returns the canonical string representation of this fix kind
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SafeFix => "safe_fix",
            Self::Suggestion => "suggestion",
            Self::DangerousFix => "dangerous_fix",
        }
    }
}

/// Filter controlling which autofix kinds are applied or offered automatically
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum FixFilter {
    /// Applies no autofixes
    None,
    /// Applies only [`FixKind::SafeFix`]
    #[default]
    SafeFix,
    /// Applies [`FixKind::SafeFix`] and [`FixKind::Suggestion`]
    SafeFixOrSuggestion,
    /// Applies [`FixKind::SafeFix`] and [`FixKind::DangerousFix`]
    DangerousFix,
    /// Applies every fix kind
    All,
}

impl FixFilter {
    /// Parses a fix filter name from config text, returning `None` for unknown values
    #[must_use]
    pub fn parse(text: &str) -> Option<Self> {
        match text {
            "none" => Some(Self::None),
            "safe_fix" => Some(Self::SafeFix),
            "safe_fix_or_suggestion" => Some(Self::SafeFixOrSuggestion),
            "dangerous_fix" => Some(Self::DangerousFix),
            "all" => Some(Self::All),
            _ => None,
        }
    }

    /// Maps CLI fix flags (`--fix`, `--fix-suggestions`, `--fix-dangerously`) to a [`FixFilter`]
    #[must_use]
    pub const fn from_cli_flags(fix: bool, fix_suggestions: bool, fix_dangerously: bool) -> Self {
        match (
            fix || fix_suggestions || fix_dangerously,
            fix_suggestions,
            fix_dangerously,
        ) {
            (false, ..) => Self::None,
            (true, true, true) => Self::All,
            (true, true, false) => Self::SafeFixOrSuggestion,
            (true, false, true) => Self::DangerousFix,
            (true, false, false) => Self::SafeFix,
        }
    }

    /// Returns the canonical TOML string representation of this filter
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::SafeFix => "safe_fix",
            Self::SafeFixOrSuggestion => "safe_fix_or_suggestion",
            Self::DangerousFix => "dangerous_fix",
            Self::All => "all",
        }
    }

    /// Returns `true` when this filter permits applying a fix of `kind`
    #[must_use]
    pub const fn allows(self, kind: FixKind) -> bool {
        match self {
            Self::None => false,
            Self::SafeFix => matches!(kind, FixKind::SafeFix),
            Self::SafeFixOrSuggestion => matches!(kind, FixKind::SafeFix | FixKind::Suggestion),
            Self::DangerousFix => matches!(kind, FixKind::SafeFix | FixKind::DangerousFix),
            Self::All => true,
        }
    }
}

/// Metadata entry for a built-in lint rule
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RuleMeta {
    /// Stable rule name used in config files and disable directives
    pub name: &'static str,
    /// Category to which the rule belongs
    pub category: LintCategory,
    /// Default severity under [`LintPreset::Mzwing`]
    pub mzwing_default: Severity,
    /// Default severity under [`LintPreset::Recommended`]
    pub recommended_default: Severity,
    /// Whether diagnostics mark code as unnecessary (for editor fade-out hints)
    pub unnecessary: bool,
    /// Whether the rule consumes type-checker information when available
    pub type_aware: bool,
}

impl RuleMeta {
    /// Returns this rule's default severity under `preset`
    #[must_use]
    pub const fn default_for(self, preset: LintPreset) -> Severity {
        match preset {
            LintPreset::Mzwing => self.mzwing_default,
            LintPreset::Recommended => self.recommended_default,
            LintPreset::None => Severity::Off,
        }
    }
}

/// Rule name emitted for disable directives that suppress no diagnostic
pub const UNUSED_DISABLE_RULE: &str = "unused-disable-directive";

/// Metadata table for all built-in lint rules indexed by [`RuleId`]
pub const RULE_CATALOG: &[RuleMeta] = &[
    RuleMeta {
        name: "no-self-assign",
        category: LintCategory::Correctness,
        mzwing_default: Severity::Error,
        recommended_default: Severity::Error,
        unnecessary: false,
        type_aware: false,
    },
    RuleMeta {
        name: "no-compare-neg-zero",
        category: LintCategory::Correctness,
        mzwing_default: Severity::Error,
        recommended_default: Severity::Error,
        unnecessary: false,
        type_aware: false,
    },
    RuleMeta {
        name: "no-duplicate-match-arms",
        category: LintCategory::Correctness,
        mzwing_default: Severity::Error,
        recommended_default: Severity::Error,
        unnecessary: false,
        type_aware: false,
    },
    RuleMeta {
        name: "no-dupe-keys",
        category: LintCategory::Correctness,
        mzwing_default: Severity::Error,
        recommended_default: Severity::Error,
        unnecessary: false,
        type_aware: false,
    },
    RuleMeta {
        name: "no-loss-of-precision",
        category: LintCategory::Correctness,
        mzwing_default: Severity::Error,
        recommended_default: Severity::Error,
        unnecessary: false,
        type_aware: false,
    },
    RuleMeta {
        name: "no-template-curly-in-string",
        category: LintCategory::Suspicious,
        mzwing_default: Severity::Error,
        recommended_default: Severity::Error,
        unnecessary: false,
        type_aware: false,
    },
    RuleMeta {
        name: "test/no-identical-title",
        category: LintCategory::Correctness,
        mzwing_default: Severity::Error,
        recommended_default: Severity::Error,
        unnecessary: false,
        type_aware: false,
    },
    RuleMeta {
        name: "test/prefer-lowercase-title",
        category: LintCategory::Style,
        mzwing_default: Severity::Warn,
        recommended_default: Severity::Off,
        unnecessary: false,
        type_aware: false,
    },
    RuleMeta {
        name: "no-debug-print",
        category: LintCategory::Style,
        mzwing_default: Severity::Warn,
        recommended_default: Severity::Off,
        unnecessary: false,
        type_aware: false,
    },
    RuleMeta {
        name: "no-empty",
        category: LintCategory::Style,
        mzwing_default: Severity::Warn,
        recommended_default: Severity::Off,
        unnecessary: true,
        type_aware: false,
    },
    RuleMeta {
        name: "no-lone-blocks",
        category: LintCategory::Style,
        mzwing_default: Severity::Error,
        recommended_default: Severity::Off,
        unnecessary: true,
        type_aware: false,
    },
    RuleMeta {
        name: "no-unneeded-boolean-if",
        category: LintCategory::Style,
        mzwing_default: Severity::Error,
        recommended_default: Severity::Off,
        unnecessary: false,
        type_aware: false,
    },
    RuleMeta {
        name: "no-useless-return",
        category: LintCategory::Style,
        mzwing_default: Severity::Error,
        recommended_default: Severity::Off,
        unnecessary: true,
        type_aware: false,
    },
    RuleMeta {
        name: "no-useless-rename",
        category: LintCategory::Style,
        mzwing_default: Severity::Error,
        recommended_default: Severity::Off,
        unnecessary: true,
        type_aware: false,
    },
    RuleMeta {
        name: "struct-field-shorthand",
        category: LintCategory::Style,
        mzwing_default: Severity::Error,
        recommended_default: Severity::Off,
        unnecessary: false,
        type_aware: false,
    },
    RuleMeta {
        name: "yoda",
        category: LintCategory::Style,
        mzwing_default: Severity::Error,
        recommended_default: Severity::Off,
        unnecessary: false,
        type_aware: false,
    },
    RuleMeta {
        name: "comments/no-unlimited-disable",
        category: LintCategory::Pedantic,
        mzwing_default: Severity::Error,
        recommended_default: Severity::Off,
        unnecessary: false,
        type_aware: false,
    },
    RuleMeta {
        name: "comments/no-duplicate-disable",
        category: LintCategory::Style,
        mzwing_default: Severity::Error,
        recommended_default: Severity::Off,
        unnecessary: false,
        type_aware: false,
    },
    RuleMeta {
        name: "comments/require-ignore-description",
        category: LintCategory::Pedantic,
        mzwing_default: Severity::Off,
        recommended_default: Severity::Off,
        unnecessary: false,
        type_aware: false,
    },
    RuleMeta {
        name: UNUSED_DISABLE_RULE,
        category: LintCategory::Suspicious,
        mzwing_default: Severity::Error,
        recommended_default: Severity::Off,
        unnecessary: true,
        type_aware: false,
    },
    RuleMeta {
        name: "no-self-compare",
        category: LintCategory::Correctness,
        mzwing_default: Severity::Error,
        recommended_default: Severity::Error,
        unnecessary: false,
        type_aware: true,
    },
    RuleMeta {
        name: "no-unmodified-loop-condition",
        category: LintCategory::Suspicious,
        mzwing_default: Severity::Error,
        recommended_default: Severity::Error,
        unnecessary: false,
        type_aware: true,
    },
    RuleMeta {
        name: "import/no-duplicates",
        category: LintCategory::Style,
        mzwing_default: Severity::Error,
        recommended_default: Severity::Off,
        unnecessary: false,
        type_aware: false,
    },
    RuleMeta {
        name: "prefer-template",
        category: LintCategory::Style,
        mzwing_default: Severity::Warn,
        recommended_default: Severity::Off,
        unnecessary: false,
        type_aware: true,
    },
    RuleMeta {
        name: "prefer-includes",
        category: LintCategory::Perf,
        mzwing_default: Severity::Error,
        recommended_default: Severity::Off,
        unnecessary: false,
        type_aware: true,
    },
    RuleMeta {
        name: "prefer-string-starts-ends-with",
        category: LintCategory::Perf,
        mzwing_default: Severity::Error,
        recommended_default: Severity::Off,
        unnecessary: false,
        type_aware: true,
    },
    RuleMeta {
        name: "prefer-static-regex",
        category: LintCategory::Perf,
        mzwing_default: Severity::Warn,
        recommended_default: Severity::Off,
        unnecessary: false,
        type_aware: true,
    },
];

/// Looks up rule metadata by its canonical name in [`RULE_CATALOG`]
#[must_use]
pub fn find_rule_meta(name: &str) -> Option<RuleMeta> {
    RULE_CATALOG.iter().copied().find(|rule| rule.name == name)
}

/// Stable bit-index identifier for each built-in rule in [`RULE_CATALOG`]
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum RuleId {
    /// `no-self-assign` rule
    NoSelfAssign = 0,
    /// `no-compare-neg-zero` rule
    NoCompareNegZero = 1,
    /// `no-duplicate-match-arms` rule
    NoDuplicateMatchArms = 2,
    /// `no-dupe-keys` rule
    NoDupeKeys = 3,
    /// `no-loss-of-precision` rule
    NoLossOfPrecision = 4,
    /// `no-template-curly-in-string` rule
    NoTemplateCurlyInString = 5,
    /// `test/no-identical-title` rule
    TestNoIdenticalTitle = 6,
    /// `test/prefer-lowercase-title` rule
    TestPreferLowercaseTitle = 7,
    /// `no-debug-print` rule
    NoDebugPrint = 8,
    /// `no-empty` rule
    NoEmpty = 9,
    /// `no-lone-blocks` rule
    NoLoneBlocks = 10,
    /// `no-unneeded-boolean-if` rule
    NoUnneededBooleanIf = 11,
    /// `no-useless-return` rule
    NoUselessReturn = 12,
    /// `no-useless-rename` rule
    NoUselessRename = 13,
    /// `struct-field-shorthand` rule
    StructFieldShorthand = 14,
    /// `yoda` rule
    Yoda = 15,
    /// `comments/no-unlimited-disable` rule
    CommentsNoUnlimitedDisable = 16,
    /// `comments/no-duplicate-disable` rule
    CommentsNoDuplicateDisable = 17,
    /// `comments/require-ignore-description` rule
    CommentsRequireIgnoreDescription = 18,
    /// `unused-disable-directive` rule
    UnusedDisableDirective = 19,
    /// `no-self-compare` rule
    NoSelfCompare = 20,
    /// `no-unmodified-loop-condition` rule
    NoUnmodifiedLoopCondition = 21,
    /// `import/no-duplicates` rule
    ImportNoDuplicates = 22,
    /// `prefer-template` rule
    PreferTemplate = 23,
    /// `prefer-includes` rule
    PreferIncludes = 24,
    /// `prefer-string-starts-ends-with` rule
    PreferStringStartsEndsWith = 25,
    /// `prefer-static-regex` rule
    PreferStaticRegex = 26,
}

impl RuleId {
    /// All built-in rule identifiers in discriminant order
    pub const ALL: [Self; 27] = [
        Self::NoSelfAssign,
        Self::NoCompareNegZero,
        Self::NoDuplicateMatchArms,
        Self::NoDupeKeys,
        Self::NoLossOfPrecision,
        Self::NoTemplateCurlyInString,
        Self::TestNoIdenticalTitle,
        Self::TestPreferLowercaseTitle,
        Self::NoDebugPrint,
        Self::NoEmpty,
        Self::NoLoneBlocks,
        Self::NoUnneededBooleanIf,
        Self::NoUselessReturn,
        Self::NoUselessRename,
        Self::StructFieldShorthand,
        Self::Yoda,
        Self::CommentsNoUnlimitedDisable,
        Self::CommentsNoDuplicateDisable,
        Self::CommentsRequireIgnoreDescription,
        Self::UnusedDisableDirective,
        Self::NoSelfCompare,
        Self::NoUnmodifiedLoopCondition,
        Self::ImportNoDuplicates,
        Self::PreferTemplate,
        Self::PreferIncludes,
        Self::PreferStringStartsEndsWith,
        Self::PreferStaticRegex,
    ];

    /// Returns the single-bit mask corresponding to this rule identifier
    #[must_use]
    pub const fn bit(self) -> u32 {
        1_u32 << (self as u8)
    }

    /// Returns this rule's metadata entry from [`RULE_CATALOG`]
    #[must_use]
    pub const fn meta(self) -> RuleMeta {
        RULE_CATALOG[self as usize]
    }

    /// Returns this rule's canonical name
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        self.meta().name
    }

    /// Resolves a rule identifier from its canonical name
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|id| id.as_str() == name)
    }
}

/// Bitmask covering AST and trivia rules (`0..16`)
pub const AST_RULES_MASK: u32 = (1_u32 << 16) - 1;
/// Bitmask covering comment-directive rules (`16..20`)
pub const DIRECTIVE_RULES_MASK: u32 = ((1_u32 << 4) - 1) << 16;
/// Bitmask covering semantic and import rules (`20..27`)
pub const SEMANTIC_RULES_MASK: u32 = ((1_u32 << 7) - 1) << 20;
/// Bitmask covering rules in [`RULE_CATALOG`] marked `type_aware`
pub const TYPE_AWARE_RULES_MASK: u32 = compute_type_aware_mask();

const fn compute_type_aware_mask() -> u32 {
    let mut mask = 0_u32;
    let mut index = 0_usize;
    while index < RULE_CATALOG.len() {
        if RULE_CATALOG[index].type_aware {
            mask |= 1_u32 << index;
        }
        index += 1;
    }
    mask
}

const _: () = {
    assert!(
        RULE_CATALOG.len() == RuleId::ALL.len(),
        "RULE_CATALOG length mismatch"
    );
    assert!(
        (AST_RULES_MASK & DIRECTIVE_RULES_MASK) == 0,
        "AST and directive masks overlap"
    );
    assert!(
        (AST_RULES_MASK & SEMANTIC_RULES_MASK) == 0,
        "AST and semantic masks overlap"
    );
    assert!(
        (DIRECTIVE_RULES_MASK & SEMANTIC_RULES_MASK) == 0,
        "directive and semantic masks overlap"
    );
    assert!(
        (TYPE_AWARE_RULES_MASK & !SEMANTIC_RULES_MASK) == 0,
        "type-aware rules must sit within semantic mask"
    );
    assert!(
        (AST_RULES_MASK | DIRECTIVE_RULES_MASK | SEMANTIC_RULES_MASK)
            == (1_u32 << RULE_CATALOG.len()) - 1,
        "rule group masks must partition RULE_CATALOG"
    );
    let mut index = 0_usize;
    while index < RuleId::ALL.len() {
        assert!(
            (RuleId::ALL[index] as usize) == index,
            "RuleId discriminant order mismatch"
        );
        index += 1;
    }
};

//! The target a program is built for (`driver/buildtarget.nra`)

use std::fmt::Write as _;

use nox_syntax::ast::Pos;

/// Operating systems recognized on the build host
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HostOs {
    /// Apple macOS host
    MacOs,
    /// Linux host
    Linux,
    /// Microsoft Windows host
    Windows,
}

/// Architectures recognized on the build host
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HostArch {
    /// 64-bit ARM (`aarch64`)
    Arm64,
    /// 64-bit x86 (`x86_64`)
    X86_64,
}

/// The target a program is built for: the values of `Build.os`, `Build.arch` and
/// `Build.debug` (`std/build`)
///
/// An empty `os` means no target was chosen: the package does not import `std/build`,
/// `NARRA_HOST_TARGET` names no row in [`TARGETS`] (`unsupported_host` then names it), or
/// no supported host was detected (`host_error` then says so)
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BuildTarget {
    /// Target `Os` variant name, or empty when no target was chosen
    pub os: String,
    /// Target `Arch` variant name, or empty when no target was chosen
    pub arch: String,
    /// Whether the build targets a debug configuration
    pub debug: bool,
    /// Unrecognized `NARRA_HOST_TARGET` value, or empty
    pub unsupported_host: String,
    /// Host detection failure message, or empty
    pub host_error: String,
    /// Target C library variant (such as `"musl"`), or empty for default
    pub libc: String,
}

/// One supported target
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TargetRow {
    /// Target `Os` variant name
    pub os: &'static str,
    /// Target `Arch` variant name
    pub arch: &'static str,
    /// Matching build-host OS, or `None` for cross-only targets such as WASI
    pub host_os: Option<HostOs>,
    /// Matching build-host architecture, or `None` for cross-only targets
    pub host_arch: Option<HostArch>,
    /// Target triple passed to the C compiler
    pub triple: &'static str,
    /// Target C library variant (such as `"musl"`), or empty for default
    pub libc: &'static str,
}

/// All build targets supported by the compiler
pub const TARGETS: &[TargetRow] = &[
    TargetRow {
        os: "MacOS",
        arch: "Arm64",
        host_os: Some(HostOs::MacOs),
        host_arch: Some(HostArch::Arm64),
        triple: "aarch64-macos",
        libc: "",
    },
    TargetRow {
        os: "MacOS",
        arch: "X86_64",
        host_os: Some(HostOs::MacOs),
        host_arch: Some(HostArch::X86_64),
        triple: "x86_64-macos",
        libc: "",
    },
    TargetRow {
        os: "Linux",
        arch: "X86_64",
        host_os: Some(HostOs::Linux),
        host_arch: Some(HostArch::X86_64),
        triple: "x86_64-linux-gnu",
        libc: "",
    },
    TargetRow {
        os: "Linux",
        arch: "Arm64",
        host_os: Some(HostOs::Linux),
        host_arch: Some(HostArch::Arm64),
        triple: "aarch64-linux-gnu",
        libc: "",
    },
    TargetRow {
        os: "Linux",
        arch: "X86_64",
        host_os: Some(HostOs::Linux),
        host_arch: Some(HostArch::X86_64),
        triple: "x86_64-linux-musl",
        libc: "musl",
    },
    TargetRow {
        os: "Linux",
        arch: "Arm64",
        host_os: Some(HostOs::Linux),
        host_arch: Some(HostArch::Arm64),
        triple: "aarch64-linux-musl",
        libc: "musl",
    },
    TargetRow {
        os: "Windows",
        arch: "X86_64",
        host_os: Some(HostOs::Windows),
        host_arch: Some(HostArch::X86_64),
        triple: "x86_64-windows-gnu",
        libc: "",
    },
    TargetRow {
        os: "Wasi",
        arch: "Wasm32",
        host_os: None,
        host_arch: None,
        triple: "wasm32-wasi",
        libc: "",
    },
];

/// What a `@target` function needs: the variant names its attribute gives,
/// empty string for `os` or `arch` when it does not name one
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TargetRequirement {
    /// Required `Os` variant name, or empty when unconstrained
    pub os: String,
    /// Required `Arch` variant name, or empty when unconstrained
    pub arch: String,
}

/// The source of a branch the target drops, in the module of `scope` (`Checker.scopes`),
/// from `start` to `end` inclusive
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DroppedRange {
    /// Index into `Checker.scopes` identifying the module
    pub scope: i32,
    /// Inclusive start position of the dropped source range
    pub start: Pos,
    /// Inclusive end position of the dropped source range
    pub end: Pos,
}

/// The environment variable that names the host target as `<os>-<arch>` (`Linux-X86_64`)
const HOST_OVERRIDE: &str = "NARRA_HOST_TARGET";

/// Creates an empty [`BuildTarget`] representing no chosen target
#[must_use]
pub const fn create_unknown_target(debug: bool) -> BuildTarget {
    BuildTarget {
        os: String::new(),
        arch: String::new(),
        debug,
        unsupported_host: String::new(),
        host_error: String::new(),
        libc: String::new(),
    }
}

/// Detects the build host target, honoring `NARRA_HOST_TARGET` when set
#[must_use]
pub fn detect_host_target(debug: bool) -> BuildTarget {
    if let Ok(named) = std::env::var(HOST_OVERRIDE) {
        if let Some(row) = find_target_row(&named) {
            return create_target(&row, debug);
        }
        return BuildTarget {
            os: String::new(),
            arch: String::new(),
            debug,
            unsupported_host: named,
            host_error: String::new(),
            libc: String::new(),
        };
    }

    let host_os = match std::env::consts::OS {
        "macos" => Some(HostOs::MacOs),
        "linux" => Some(HostOs::Linux),
        "windows" => Some(HostOs::Windows),
        _ => None,
    };
    let host_arch = match std::env::consts::ARCH {
        "aarch64" => Some(HostArch::Arm64),
        "x86_64" => Some(HostArch::X86_64),
        _ => None,
    };

    if let (Some(os), Some(arch)) = (host_os, host_arch) {
        for row in TARGETS {
            if row.host_os == Some(os) && row.host_arch == Some(arch) {
                return create_target(row, debug);
            }
        }
    }

    create_failed_target(debug, "no supported target for this C compiler")
}

/// Formats a [`TargetRow`] as `<os>-<arch>` or `<os>-<arch>-<libc>`
#[must_use]
pub fn describe_row(row: &TargetRow) -> String {
    join_target_name(row.os, row.arch, row.libc)
}

/// Finds the [`TargetRow`] whose formatted name equals `name`
#[must_use]
pub fn find_target_row(name: &str) -> Option<TargetRow> {
    TARGETS
        .iter()
        .copied()
        .find(|row| describe_row(row) == name)
}

/// Formats the `E1600` diagnostic listing valid target names
#[must_use]
pub fn describe_unknown_target(name: &str) -> String {
    format!(
        "E1600: unknown target {name}; the targets are {}",
        describe_targets()
    )
}

/// Formats the `E1601` diagnostic rejecting `-sanitize` for cross-linked targets
#[must_use]
pub fn describe_sanitize_error(row: &TargetRow) -> String {
    format!(
        "E1601: -sanitize cannot build for {}: sanitizer runtimes do not cross-link; build without -sanitize",
        describe_row(row)
    )
}

/// Returns extra C compiler flags required by `row`
#[must_use]
pub fn target_compiler_arguments(row: &TargetRow) -> &'static [&'static str] {
    // WASI has no setjmp without the exception-handling proposal, and the panic handler needs it
    if row.os == "Wasi" {
        &[
            "-mexception-handling",
            "-mllvm",
            "-wasm-enable-sjlj",
            "-mllvm",
            "-wasm-use-legacy-eh=false",
            "-lsetjmp",
        ]
    } else {
        &[]
    }
}

/// Returns extra linker flags required for `os_name`
#[must_use]
pub fn target_link_arguments(os_name: &str) -> &'static [&'static str] {
    // Windows sockets live in ws2_32 and CommandLineToArgvW in shell32; name both,
    // since a C compiler other than zig cc does not link them by itself
    if os_name == "Windows" {
        &["-lws2_32", "-lshell32"]
    } else {
        &[]
    }
}

/// Formats all entries in [`TARGETS`] as a comma-separated list
#[must_use]
pub fn describe_targets() -> String {
    let mut text = String::new();
    for (index, row) in TARGETS.iter().enumerate() {
        if index > 0 {
            text.push_str(", ");
        }
        let _ = write!(text, "{}", describe_row(row));
    }
    text
}

/// Constructs a [`BuildTarget`] for every row in [`TARGETS`]
#[must_use]
pub fn list_targets(debug: bool) -> Vec<BuildTarget> {
    TARGETS
        .iter()
        .map(|row| create_target(row, debug))
        .collect()
}

/// Formats a [`BuildTarget`] as `<os>-<arch>` or `<os>-<arch>-<libc>`
#[must_use]
pub fn describe_target(target: &BuildTarget) -> String {
    join_target_name(&target.os, &target.arch, &target.libc)
}

fn join_target_name(os: &str, arch: &str, libc: &str) -> String {
    if libc.is_empty() {
        format!("{os}-{arch}")
    } else {
        format!("{os}-{arch}-{libc}")
    }
}

/// Returns whether `target` satisfies every non-empty constraint in `requirement`
#[must_use]
pub fn is_target_met(requirement: &TargetRequirement, target: &BuildTarget) -> bool {
    (requirement.os.is_empty() || requirement.os == target.os)
        && (requirement.arch.is_empty() || requirement.arch == target.arch)
}

/// Formats a [`TargetRequirement`] for diagnostics
#[must_use]
pub fn describe_requirement(requirement: &TargetRequirement) -> String {
    let mut text = String::new();
    if !requirement.os.is_empty() {
        let _ = write!(text, "os = Os.{}", requirement.os);
    }
    if !requirement.arch.is_empty() {
        if !text.is_empty() {
            text.push_str(", ");
        }
        let _ = write!(text, "arch = Arch.{}", requirement.arch);
    }
    text
}

/// Builds a [`BuildTarget`] from a static [`TargetRow`] and `debug` flag
#[must_use]
pub fn create_target(row: &TargetRow, debug: bool) -> BuildTarget {
    BuildTarget {
        os: row.os.to_owned(),
        arch: row.arch.to_owned(),
        debug,
        unsupported_host: String::new(),
        host_error: String::new(),
        libc: row.libc.to_owned(),
    }
}

fn create_failed_target(debug: bool, reason: &str) -> BuildTarget {
    BuildTarget {
        os: String::new(),
        arch: String::new(),
        debug,
        unsupported_host: String::new(),
        host_error: reason.to_owned(),
        libc: String::new(),
    }
}

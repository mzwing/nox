//! The builtin registry: signature data of the standard library (upstream `std/builtins.nra`)

use std::fmt::Write as _;

use smol_str::SmolStr;

use crate::collections::{Map, Table};

/// One std function row
#[derive(Clone, Debug, Default)]
pub struct StdFunc {
    /// `"Str.slice"`, unique
    pub name: SmolStr,
    /// `"std/string"`, or `""` for `print`, `assert`, `copy`, `panic`
    pub module: SmolStr,
    /// The name an import uses, e.g. `"slice"`
    pub key: SmolStr,
    /// Declared parameter type strings
    pub parameters: Vec<SmolStr>,
    /// Declared parameter names matching `parameters`
    pub parameter_names: Vec<SmolStr>,
    /// Per-parameter mutability flags matching `parameters`
    pub mutables: Vec<bool>,
    /// Declared return type string
    pub result: SmolStr,
    /// Effect names required by the builtin
    pub effects: Vec<SmolStr>,
    /// Parameter indices that accept callbacks
    pub callbacks: Vec<i32>,
    /// Special checker handler name, `"fixed"`, `"source"`, or empty
    pub check: SmolStr,
    /// Formatted display signature for documentation and diagnostics
    pub signature: String,
    /// Supplementary note displayed with the builtin
    pub note: String,
    /// Documentation text for the builtin
    pub doc: String,
}

/// Static template for [`StdFunc`] tables
#[derive(Clone, Copy)]
pub(crate) struct StdFuncRow {
    pub name: &'static str,
    pub module: &'static str,
    pub key: &'static str,
    pub parameters: &'static [&'static str],
    pub parameter_names: &'static [&'static str],
    pub mutables: &'static [bool],
    pub result: &'static str,
    pub effects: &'static [&'static str],
    pub callbacks: &'static [i32],
    pub check: &'static str,
    pub signature: &'static str,
    pub note: &'static str,
    pub doc: &'static str,
}

impl StdFuncRow {
    pub(crate) const DEFAULT: Self = Self {
        name: "",
        module: "",
        key: "",
        parameters: &[],
        parameter_names: &[],
        mutables: &[],
        result: "",
        effects: &[],
        callbacks: &[],
        check: "",
        signature: "",
        note: "",
        doc: "",
    };

    pub(crate) const fn source(module: &'static str) -> Self {
        Self {
            name: module,
            module,
            check: "source",
            ..Self::DEFAULT
        }
    }
}

impl From<StdFuncRow> for StdFunc {
    fn from(row: StdFuncRow) -> Self {
        Self {
            name: SmolStr::new(row.name),
            module: SmolStr::new(row.module),
            key: SmolStr::new(row.key),
            parameters: row.parameters.iter().copied().map(SmolStr::new).collect(),
            parameter_names: row
                .parameter_names
                .iter()
                .copied()
                .map(SmolStr::new)
                .collect(),
            mutables: row.mutables.to_vec(),
            result: SmolStr::new(row.result),
            effects: row.effects.iter().copied().map(SmolStr::new).collect(),
            callbacks: row.callbacks.to_vec(),
            check: SmolStr::new(row.check),
            signature: row.signature.to_owned(),
            note: row.note.to_owned(),
            doc: row.doc.to_owned(),
        }
    }
}

/// A type that a builtin std module brings into view without Narra source
#[derive(Clone, Debug, Default)]
pub struct StdType {
    /// Owning std module path
    pub module: SmolStr,
    /// Exported type name
    pub name: SmolStr,
    /// Formatted type parameter list, or empty when monomorphic
    pub type_parameters: SmolStr,
    /// Names of functions associated with this type
    pub functions: Vec<SmolStr>,
    /// Documentation text for the type
    pub doc: String,
}

/// A std module: its functions by export name and the types it brings into view
#[derive(Clone, Debug, Default)]
pub struct StdModule {
    /// Canonical std module path (such as `"std/string"`)
    pub path: SmolStr,
    /// Exported function name mapped to its index in `Registry.functions`
    pub functions: Map<SmolStr, i32>,
    /// Builtin opaque types exported by the module
    pub types: Vec<StdType>,
}

/// Registry of all standard-library builtins, modules, and opaque types
#[derive(Clone, Debug, Default)]
pub struct Registry {
    /// All registered builtin function rows
    pub functions: Table<StdFunc>,
    /// `print`, `assert`, `copy`, `panic`: the only global functions
    pub prelude: Map<SmolStr, i32>,
    /// Registered std modules keyed by path
    pub modules: Map<SmolStr, StdModule>,
    /// Module paths in registration order
    pub order: Vec<SmolStr>,
    /// Every builtin by `StdFunc.name`
    pub by_name: Map<SmolStr, i32>,
}

impl Registry {
    /// Creates an empty builtin registry
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }
}

/// Registers a builtin function or source-module marker
///
/// # Panics
///
/// Panics if `builtin.name` is already registered
pub fn register(registry: &mut Registry, builtin: StdFunc) {
    if builtin.key.is_empty() {
        let path = builtin.module;
        registry.modules.insert(
            path.clone(),
            StdModule {
                path: path.clone(),
                ..StdModule::default()
            },
        );
        registry.order.push(path);
        return;
    }
    assert!(
        !registry.by_name.contains_key(&builtin.name),
        "duplicate builtin {}",
        builtin.name
    );
    let name = builtin.name.clone();
    let key = builtin.key.clone();
    let module_path = builtin.module.clone();
    let index = registry.functions.push(builtin);
    registry.by_name.insert(name, index);
    if module_path.is_empty() {
        registry.prelude.insert(key, index);
        return;
    }
    if let Some(module) = registry.modules.get_mut(&module_path) {
        module.functions.insert(key, index);
        return;
    }
    let mut functions = Map::default();
    functions.insert(key, index);
    registry.modules.insert(
        module_path.clone(),
        StdModule {
            path: module_path.clone(),
            functions,
            types: Vec::new(),
        },
    );
    registry.order.push(module_path);
}

/// Registers a builtin opaque type on an already-registered module
///
/// # Panics
///
/// Panics if `builtin_type.module` is not registered
pub fn register_type(registry: &mut Registry, builtin_type: StdType) {
    let Some(module) = registry.modules.get_mut(&builtin_type.module) else {
        panic!(
            "builtin type {} of the unknown module {}",
            builtin_type.name, builtin_type.module
        );
    };
    module.types.push(builtin_type);
}

/// `std/int`, `std/float` and `std/string` come first, then the rest in registration order
#[must_use]
pub fn module_order(registry: &Registry) -> Vec<SmolStr> {
    let mut paths = Vec::new();
    for path in ["std/int", "std/float", "std/string"] {
        if registry.modules.contains_key(path) {
            paths.push(SmolStr::new_static(path));
        }
    }
    for path in &registry.order {
        if path != "std/int" && path != "std/float" && path != "std/string" {
            paths.push(path.clone());
        }
    }
    paths
}

/// `std/internal/...` is omitted: only std modules can import it
#[must_use]
pub fn module_list(registry: &Registry) -> String {
    let paths: Vec<SmolStr> = module_order(registry)
        .into_iter()
        .filter(|path| !path.starts_with("std/internal/"))
        .collect();
    match paths.as_slice() {
        [] => String::new(),
        [only] => only.to_string(),
        [head @ .., last] => {
            let joined = head
                .iter()
                .map(SmolStr::as_str)
                .collect::<Vec<_>>()
                .join(", ");
            format!("{joined} and {last}")
        }
    }
}

/// Formats every registered builtin in deterministic order for `builtins` dumps
#[must_use]
pub fn dump(registry: &Registry) -> String {
    let mut out = String::new();
    dump_module(&mut out, registry, &registry.prelude);
    for path in module_order(registry) {
        if let Some(module) = registry.modules.get(&path) {
            dump_module(&mut out, registry, &module.functions);
        }
    }
    out
}

fn dump_module(out: &mut String, registry: &Registry, functions: &Map<SmolStr, i32>) {
    let mut names: Vec<&str> = functions.keys().map(SmolStr::as_str).collect();
    names.sort_unstable();
    for name in names {
        if let Some(&index) = functions.get(name) {
            dump_func(out, &registry.functions[index]);
        }
    }
}

fn dump_func(out: &mut String, builtin: &StdFunc) {
    let _ = writeln!(
        out,
        "builtin module=\"{}\" export={} {}",
        builtin.module, builtin.key, builtin.name
    );
    let fixed = builtin.check == "fixed";
    let prefix = if fixed { "  fixed " } else { "  " };
    for (index, parameter) in builtin.parameters.iter().enumerate() {
        let flag = if builtin.mutables.get(index).copied().unwrap_or(false) {
            "mutable "
        } else {
            ""
        };
        let _ = writeln!(out, "{prefix}param {flag}{parameter}");
    }
    if builtin.parameters.is_empty() && !fixed && !builtin.mutables.is_empty() {
        let flags: Vec<&str> = builtin
            .mutables
            .iter()
            .map(|&m| if m { "true" } else { "false" })
            .collect();
        let _ = writeln!(out, "  mutable {}", flags.join(","));
    }
    if !builtin.result.is_empty() {
        let _ = writeln!(out, "{prefix}result {}", builtin.result);
    }
    if !builtin.effects.is_empty() {
        let _ = writeln!(out, "  effects {}", join_smol(&builtin.effects));
    }
    if !builtin.callbacks.is_empty() {
        let indexes: Vec<String> = builtin.callbacks.iter().map(ToString::to_string).collect();
        let _ = writeln!(out, "  callbacks {}", indexes.join(","));
    }
    if !builtin.check.is_empty() {
        let _ = writeln!(out, "  check {}", builtin.check);
    }
    if !builtin.signature.is_empty() {
        let _ = writeln!(out, "  signature {}", builtin.signature);
    }
    if !builtin.note.is_empty() {
        let _ = writeln!(out, "  note {}", builtin.note);
    }
}

fn join_smol(items: &[SmolStr]) -> String {
    let mut out = String::new();
    for (index, item) in items.iter().enumerate() {
        if index > 0 {
            out.push(',');
        }
        out.push_str(item);
    }
    out
}

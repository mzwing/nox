//! Embeds the Narra standard library sources from `$NARRA_SRC/std/src`

use std::path::PathBuf;

fn main() {
    use std::fmt::Write as _;

    println!("cargo::rerun-if-env-changed=NARRA_SRC");
    let narra_src = std::env::var_os("NARRA_SRC")
        .unwrap_or_else(|| panic!("NARRA_SRC environment variable must be set"));
    let std_src = PathBuf::from(&narra_src).join("std").join("src");
    println!("cargo::rerun-if-changed={}", std_src.display());

    let entries = std::fs::read_dir(&std_src)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", std_src.display()));
    let mut modules: Vec<(String, PathBuf)> = Vec::new();
    for entry in entries {
        let entry = entry
            .unwrap_or_else(|error| panic!("cannot read entry in {}: {error}", std_src.display()));
        let path = entry.path();
        let Some(name) = path.file_name().and_then(|name| name.to_str()) else {
            continue;
        };
        let Some(stem) = name.strip_suffix(".nra") else {
            continue;
        };
        println!("cargo::rerun-if-changed={}", path.display());
        let module_path = format!("std/{}", stem.replace("__", "/"));
        modules.push((module_path, path));
    }
    modules.sort_by(|left, right| left.0.cmp(&right.0));

    let mut out = String::from("pub(crate) const STD_SOURCES: &[(&str, &str)] = &[\n");
    for (module_path, path) in &modules {
        writeln!(
            out,
            "    ({module_path:?}, include_str!({:?})),",
            path.display()
        )
        .expect("writing to String");
    }
    out.push_str("];\n");

    let out_dir = PathBuf::from(std::env::var_os("OUT_DIR").expect("OUT_DIR is set by Cargo"));
    let target = out_dir.join("std_sources.rs");
    std::fs::write(&target, out)
        .unwrap_or_else(|error| panic!("cannot write {}: {error}", target.display()));
}

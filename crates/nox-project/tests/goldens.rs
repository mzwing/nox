//! Golden and differential tests for `nox-project` (M2)

#![feature(nonpoison_mutex, sync_nonpoison)]

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::sync::nonpoison::Mutex;

    use nox_project::modules::{self, Overlay, ParseCache};
    use nox_project::{depcache, lockfile, lspserver, manifest, workspace};
    use nox_syntax::{idcheck, parser};

    static ENV_LOCK: Mutex<()> = Mutex::new(());

    fn narra_src() -> PathBuf {
        PathBuf::from(std::env::var_os("NARRA_SRC").expect("NARRA_SRC must be set"))
    }

    fn sorted_dirs(folder: &Path) -> Vec<PathBuf> {
        let mut dirs: Vec<PathBuf> = fs::read_dir(folder)
            .unwrap_or_else(|err| panic!("cannot read {}: {err}", folder.display()))
            .filter_map(Result::ok)
            .map(|entry| entry.path())
            .filter(|path| path.is_dir())
            .collect();
        dirs.sort();
        dirs
    }

    fn collect_nra_files(folder: &Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = fs::read_dir(folder) else {
            return;
        };
        let mut children: Vec<PathBuf> = Vec::new();
        for entry in entries.flatten() {
            let Ok(kind) = entry.file_type() else {
                continue;
            };
            let path = entry.path();
            if kind.is_dir() {
                children.push(path);
            } else if kind.is_file() && path.extension().and_then(|ext| ext.to_str()) == Some("nra")
            {
                out.push(path);
            }
        }
        children.sort();
        for child in children {
            collect_nra_files(&child, out);
        }
    }

    fn run_suite<T>(
        suite: &str,
        cases: &[T],
        label: impl Fn(&T) -> String,
        run: impl Fn(&T) -> Result<(), String>,
    ) {
        let total = cases.len();
        let mut passed = 0_usize;
        let mut failures = Vec::new();
        for case in cases {
            match run(case) {
                Ok(()) => passed += 1,
                Err(err) => failures.push(format!("  {}: {err}", label(case))),
            }
        }
        println!("{suite}: {passed}/{total}");
        if !failures.is_empty() {
            let shown: Vec<&str> = failures.iter().take(10).map(String::as_str).collect();
            panic!(
                "{suite}: {passed}/{total} passed; first failures:\n{}",
                shown.join("\n")
            );
        }
    }

    fn check_dump_or_err(case_dir: &Path, result: Result<String, String>) -> Result<(), String> {
        let (golden_name, got) = match result {
            Ok(out) => ("expected.dump", out),
            Err(err) => ("expected.err", err),
        };
        let want = fs::read_to_string(case_dir.join(golden_name))
            .map_err(|err| format!("missing {golden_name}: {err} (got {got:?})"))?;
        if want == got {
            Ok(())
        } else {
            Err(format!(
                "{golden_name} mismatch:\nwant:\n{want}\ngot:\n{got}"
            ))
        }
    }

    fn run_deps_dump(dir: &Path) -> Result<String, String> {
        use std::fmt::Write as _;

        let text = fs::read_to_string(dir.join("narra.toml"))
            .map_err(|err| format!("narra.toml: {err}\n"))?;
        let manifest = manifest::parse_manifest(&text)
            .map_err(|err| modules::error_text_with_codes(&[err]))?;
        let mut out = format!("version {}\n", parser::quote_go(&manifest.version));
        for dep in &manifest.dependencies {
            writeln!(
                out,
                "dependency {} git={} version={} line={}",
                parser::quote_go(&dep.name),
                parser::quote_go(&dep.git),
                parser::quote_go(&dep.version),
                dep.line
            )
            .expect("writing to String");
        }
        let lock_path = dir.join("narra.lock");
        if lock_path.exists() {
            let lock_text =
                fs::read_to_string(&lock_path).map_err(|err| format!("narra.lock: {err}\n"))?;
            let entries = lockfile::parse_lock(&lock_text)
                .map_err(|err| modules::error_text_with_codes(&[err]))?;
            let formatted = lockfile::format_lock(&entries);
            let again = lockfile::parse_lock(&formatted)
                .map_err(|_| "narra.lock does not round-trip\n".to_owned())?;
            if lockfile::format_lock(&again) != formatted {
                return Err("narra.lock does not round-trip\n".to_owned());
            }
            out.push_str("---\n");
            out.push_str(&formatted);
        }
        Ok(out)
    }

    struct DirGuard {
        original: PathBuf,
    }

    impl Drop for DirGuard {
        fn drop(&mut self) {
            let _ignored = std::env::set_current_dir(&self.original);
        }
    }

    struct TempScratch {
        root: PathBuf,
    }

    impl TempScratch {
        fn new(prefix: &str) -> Self {
            let pid = std::process::id();
            let nanos = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_or(0, |d| d.as_nanos());
            let root = std::env::temp_dir().join(format!("nox-project-{prefix}-{pid}-{nanos}"));
            fs::create_dir_all(&root).expect("create temp scratch");
            Self { root }
        }
    }

    impl Drop for TempScratch {
        fn drop(&mut self) {
            let _ignored = fs::remove_dir_all(&self.root);
        }
    }

    struct EnvVarGuard {
        key: &'static str,
        old: Option<std::ffi::OsString>,
    }

    impl EnvVarGuard {
        fn set(key: &'static str, value: &Path) -> Self {
            let old = std::env::var_os(key);
            // SAFETY: callers hold ENV_LOCK across the lifetime of EnvVarGuard
            unsafe { std::env::set_var(key, value) };
            Self { key, old }
        }
    }

    impl Drop for EnvVarGuard {
        fn drop(&mut self) {
            if let Some(val) = &self.old {
                // SAFETY: callers hold ENV_LOCK across the lifetime of EnvVarGuard
                unsafe { std::env::set_var(self.key, val) };
            } else {
                // SAFETY: callers hold ENV_LOCK across the lifetime of EnvVarGuard
                unsafe { std::env::remove_var(self.key) };
            }
        }
    }

    fn run_narrac_pkg(path: &str) -> (i32, String, String) {
        let output = Command::new("narrac")
            .arg("pkg")
            .arg(path)
            .output()
            .expect("run narrac pkg");
        (
            output.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&output.stdout).into_owned(),
            String::from_utf8_lossy(&output.stderr).into_owned(),
        )
    }

    #[test]
    fn manifest() {
        let _guard = ENV_LOCK.lock();
        let cases = sorted_dirs(&narra_src().join("testdata/manifest"));
        run_suite(
            "manifest",
            &cases,
            |dir| {
                dir.file_name()
                    .unwrap_or_default()
                    .to_string_lossy()
                    .into_owned()
            },
            |dir| {
                let original = std::env::current_dir().expect("cwd");
                let _dir_guard = DirGuard { original };
                std::env::set_current_dir(dir).map_err(|err| format!("chdir: {err}"))?;
                let result = modules::load(".")
                    .map(|pkg| modules::dump(&pkg))
                    .map_err(|errs| modules::error_text_with_codes(&errs));
                check_dump_or_err(dir, result)
            },
        );
    }

    #[test]
    fn lockfile() {
        let _guard = ENV_LOCK.lock();
        let cases = sorted_dirs(&narra_src().join("testdata/lockfile"));
        run_suite(
            "lockfile",
            &cases,
            |dir| {
                dir.file_name()
                    .unwrap_or_default()
                    .to_string_lossy()
                    .into_owned()
            },
            |dir| {
                let original = std::env::current_dir().expect("cwd");
                let _dir_guard = DirGuard { original };
                std::env::set_current_dir(dir).map_err(|err| format!("chdir: {err}"))?;
                let result = run_deps_dump(Path::new("."));
                check_dump_or_err(dir, result)
            },
        );
    }

    #[test]
    fn workspaces() {
        let _guard = ENV_LOCK.lock();
        let ws_root = narra_src().join("testdata/workspaces");
        let manifest_cases: Vec<PathBuf> = sorted_dirs(&ws_root)
            .into_iter()
            .filter(|dir| {
                dir.file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.starts_with("manifest_"))
            })
            .collect();
        run_suite(
            "workspaces",
            &manifest_cases,
            |dir| {
                dir.file_name()
                    .unwrap_or_default()
                    .to_string_lossy()
                    .into_owned()
            },
            |dir| {
                let start = fs::read_to_string(dir.join("start"))
                    .map_or_else(|_| ".".to_owned(), |s| s.trim().to_owned());
                let run_folder = fs::read_to_string(dir.join("cwd"))
                    .map_or_else(|_| dir.clone(), |rel| dir.join(rel.trim()));
                let original = std::env::current_dir().expect("cwd");
                let _dir_guard = DirGuard { original };
                std::env::set_current_dir(&run_folder).map_err(|err| format!("chdir: {err}"))?;
                let result = workspace::run_workspace_command(&start);
                check_dump_or_err(dir, result)
            },
        );

        // Pre-build workspace load_* cases (no git fetch required)
        let non_git_load = [
            "load_error_git_member_name",
            "load_error_member_lock",
            "load_error_no_member",
            "load_error_outside",
            "load_error_unexported",
            "load_exports",
        ];
        run_suite(
            "workspaces_load_prebuild",
            &non_git_load,
            |name| (*name).to_owned(),
            |&name| {
                let case_dir = ws_root.join(name);
                let app_dir = case_dir.join("root/app");
                let app_dir_str =
                    nox_project::textops::clean_windows_path(&app_dir.to_string_lossy());
                let loaded = modules::load(&app_dir_str);
                let error_txt = case_dir.join("error.txt");
                if error_txt.exists() {
                    let want = fs::read_to_string(&error_txt).map_err(|err| err.to_string())?;
                    let errs = loaded
                        .err()
                        .ok_or_else(|| "expected error, got Ok".to_owned())?;
                    let got = modules::error_text(&errs);
                    if got.contains(want.trim()) {
                        Ok(())
                    } else {
                        Err(format!("missing {:?} in:\n{got}", want.trim()))
                    }
                } else {
                    let pkg = loaded.map_err(|errs| modules::error_text(&errs))?;
                    if pkg.name != "app" {
                        return Err(format!("expected package app, got {}", pkg.name));
                    }
                    let (rc, stdout, _) = run_narrac_pkg(&app_dir_str);
                    if rc != 0 {
                        return Err(format!("narrac pkg exited {rc}"));
                    }
                    let got = modules::dump(&pkg);
                    if got != stdout {
                        return Err(format!(
                            "dump differs from narrac pkg:\nwant:\n{stdout}\ngot:\n{got}"
                        ));
                    }
                    Ok(())
                }
            },
        );
    }

    #[test]
    fn pkgdump() {
        let _guard = ENV_LOCK.lock();
        let cases = sorted_dirs(&narra_src().join("testdata/pkgdump"));
        run_suite(
            "pkgdump",
            &cases,
            |dir| {
                dir.file_name()
                    .unwrap_or_default()
                    .to_string_lossy()
                    .into_owned()
            },
            |dir| {
                let original = std::env::current_dir().expect("cwd");
                let _dir_guard = DirGuard { original };
                std::env::set_current_dir(dir).map_err(|err| format!("chdir: {err}"))?;
                let got = match modules::load(".") {
                    Ok(pkg) => modules::dump(&pkg),
                    Err(errs) => modules::error_text(&errs),
                };
                let golden = dir.with_extension("dump");
                let want = fs::read_to_string(&golden).map_err(|err| format!("{err}"))?;
                if want == got {
                    Ok(())
                } else {
                    Err(format!("mismatch:\nwant:\n{want}\ngot:\n{got}"))
                }
            },
        );
    }

    #[test]
    fn packages() {
        let _guard = ENV_LOCK.lock();
        let packages_dir = narra_src().join("testdata/packages");
        let mut targets: Vec<PathBuf> = sorted_dirs(&packages_dir)
            .into_iter()
            .filter(|dir| {
                let name = dir.file_name().and_then(|n| n.to_str()).unwrap_or("");
                !matches!(name, "c-packages" | "c-sources" | "errors" | "outside_nra")
            })
            .collect();
        targets.extend(sorted_dirs(&packages_dir.join("errors")));
        for rel in [
            "c-packages/upstream_in_root/root/app",
            "c-packages/upstream_without_tag/root/app",
            "c-sources/failure/root",
        ] {
            targets.push(packages_dir.join(rel));
        }
        targets.push(packages_dir.join("c-sources/spaces/root"));
        targets.push(narra_src().join("selfhost"));
        targets.push(narra_src().join("selfhost/tests"));

        let unimusic_app = PathBuf::from("/Users/mzwing/repos/LiteUni/UniMusic/app");
        if unimusic_app.exists() {
            targets.push(unimusic_app);
        }

        run_suite(
            "packages",
            &targets,
            |dir| dir.display().to_string(),
            |dir| {
                let clean_dir = nox_project::textops::clean_windows_path(&dir.to_string_lossy());
                let got_res = modules::load(&clean_dir);
                let name = dir.file_name().and_then(|n| n.to_str()).unwrap_or("");
                if name == "link_loop" {
                    let pkg = got_res.as_ref().map_err(|errs| modules::error_text(errs))?;
                    if pkg.name != "looped" || pkg.modules.len() != 1 {
                        return Err(format!(
                            "unexpected link_loop package: {} ({} modules)",
                            pkg.name,
                            pkg.modules.len()
                        ));
                    }
                    if cfg!(windows) {
                        // Upstream narrac.exe hits Win32 MAX_PATH on link_loop
                        return Ok(());
                    }
                } else if matches!(name, "c_dotdot_link_outside" | "nra_dotdot_link_outside") {
                    let errs = got_res
                        .as_ref()
                        .err()
                        .ok_or_else(|| "expected error, got Ok".to_owned())?;
                    let got = modules::error_text(errs);
                    let expected =
                        fs::read_to_string(dir.join("expected.err")).map_err(|e| e.to_string())?;
                    let want = format!("error {expected}");
                    if got != want {
                        return Err(format!("stderr mismatch:\nwant:\n{want}\ngot:\n{got}"));
                    }
                    if cfg!(windows) {
                        // Upstream narrac.exe collapses d\.. lexically in Win32
                        return Ok(());
                    }
                }
                let (rc, stdout, stderr) = run_narrac_pkg(&clean_dir);
                match (rc, got_res) {
                    (0, Ok(pkg)) => {
                        let got = modules::dump(&pkg);
                        if got != stdout {
                            return Err(format!("stdout mismatch:\nwant:\n{stdout}\ngot:\n{got}"));
                        }
                    }
                    (1, Err(errs)) => {
                        let got = modules::error_text(&errs);
                        if got != stderr {
                            return Err(format!("stderr mismatch:\nwant:\n{stderr}\ngot:\n{got}"));
                        }
                    }
                    (rc, Ok(_)) => {
                        return Err(format!("narrac exited {rc} ({stderr}), we returned Ok"));
                    }
                    (rc, Err(errs)) => {
                        return Err(format!(
                            "narrac exited {rc} ({stdout}), we returned Err:\n{}",
                            modules::error_text(&errs)
                        ));
                    }
                }
                Ok(())
            },
        );
    }

    #[test]
    fn deps() {
        let _guard = ENV_LOCK.lock();
        let scratch = TempScratch::new("deps");
        let cache = scratch.root.join("cache");
        let _env_guard = EnvVarGuard::set("NARRA_CACHE", &cache);

        // 1. Version comparison
        assert!(depcache::is_version_before("1.0.0", "1.2.0"));
        assert!(depcache::is_version_before("1.2.0", "1.10.0"));
        assert!(!depcache::is_version_before("1.2.0", "1.2.0"));
        assert!(!depcache::is_version_before(
            "1.2.99999999999999999999",
            "2.0.0"
        ));

        // 2. Synthetic cached package + workspace member in NARRA_CACHE + narra.lock lookup
        let repo_url = "file:///fake/repo";
        let tag_v1 = "lib/v1.0.0";
        let checkout = PathBuf::from(depcache::checkout_path(repo_url, tag_v1));
        let member_dir = checkout.join("packages/lib");
        fs::create_dir_all(member_dir.join("src")).expect("mkdir lib");
        fs::write(
            checkout.join("narra.toml"),
            "[workspace]\nmembers = [\"packages/lib\"]\n",
        )
        .expect("write root manifest");
        fs::write(
        member_dir.join("narra.toml"),
        "[package]\nname = \"lib\"\nversion = \"1.0.0\"\n\n[exports]\n\"lib\" = \"src/index.nra\"\n",
    )
    .expect("write lib manifest");
        fs::write(
            member_dir.join("src/index.nra"),
            "export function greet(): string { return \"hi\" }\n",
        )
        .expect("write lib source");
        let commit = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let tree = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
        fs::write(
            format!("{}.hash", checkout.display()),
            format!("{commit}\n{tree}\n"),
        )
        .expect("write .hash");

        let app_dir = scratch.root.join("app");
        fs::create_dir_all(app_dir.join("src")).expect("mkdir app");
        fs::write(
        app_dir.join("narra.toml"),
        format!(
            "[package]\nname = \"app\"\n\n[dependencies]\nlib = {{ git = \"{repo_url}\", version = \"1.0.0\" }}\n"
        ),
    )
    .expect("write app manifest");
        fs::write(
        app_dir.join("narra.lock"),
        format!(
            "# narra.lock: written by narrac. Do not edit.\n\n[[package]]\nname = \"lib\"\ngit = \"{repo_url}\"\nversion = \"1.0.0\"\ntag = \"{tag_v1}\"\ncommit = \"{commit}\"\ncontent = \"{tree}\"\n"
        ),
    )
    .expect("write app lock");
        fs::write(
            app_dir.join("src/main.nra"),
            "import { greet } from \"lib\"\nexport function run() {}\n",
        )
        .expect("write app main");

        let cache_parser = ParseCache::new();
        let overlay = Overlay::new();
        let pkg = modules::load_cached(app_dir.to_str().expect("utf8"), &overlay, &cache_parser)
            .unwrap_or_else(|errs| {
                panic!(
                    "deps cache load failed: {}",
                    modules::error_text_with_codes(&errs)
                )
            });
        assert_eq!(pkg.dependency_names, vec!["lib".to_owned()]);
        assert_eq!(pkg.modules.len(), 2);
        assert_eq!(pkg.modules[0].path, "lib/index");
        assert_eq!(pkg.modules[1].imports[0].path, "lib/index");

        // 3. Tree mismatch produces E0443, missing lock entry produces E0461, missing cache produces E0460
        let bad_lock = format!(
            "# narra.lock: written by narrac. Do not edit.\n\n[[package]]\nname = \"lib\"\ngit = \"{repo_url}\"\nversion = \"1.0.0\"\ntag = \"{tag_v1}\"\ncommit = \"{commit}\"\ncontent = \"0000000000000000000000000000000000000000\"\n"
        );
        fs::write(app_dir.join("narra.lock"), bad_lock).expect("write bad lock");
        let err = modules::load_cached(app_dir.to_str().expect("utf8"), &overlay, &cache_parser)
            .expect_err("tree mismatch must fail");
        assert_eq!(err[0].code, "E0443");

        fs::remove_file(app_dir.join("narra.lock")).expect("remove lock");
        let err = modules::load_cached(app_dir.to_str().expect("utf8"), &overlay, &cache_parser)
            .expect_err("missing lock must fail");
        assert_eq!(err[0].code, "E0461");

        let other_tag_lock = format!(
            "# narra.lock: written by narrac. Do not edit.\n\n[[package]]\nname = \"lib\"\ngit = \"{repo_url}\"\nversion = \"1.0.0\"\ntag = \"v1.0.0\"\ncommit = \"{commit}\"\ncontent = \"{tree}\"\n"
        );
        fs::write(app_dir.join("narra.lock"), other_tag_lock).expect("write uncached lock");
        let err = modules::load_cached(app_dir.to_str().expect("utf8"), &overlay, &cache_parser)
            .expect_err("missing checkout dir must fail");
        assert_eq!(err[0].code, "E0460");

        // 4. Overlay & per-module content hash & LSP discovery checks
        let mut edits = Overlay::new();
        let main_path = app_dir.join("src/main.nra");
        let old_hash = pkg.modules[1].content_hash();
        edits.insert(
            main_path.to_str().expect("utf8"),
            "import { greet } from \"lib\"\nexport function run(): int { return 1 }\n",
        );
        fs::write(
        app_dir.join("narra.lock"),
        format!(
            "# narra.lock: written by narrac. Do not edit.\n\n[[package]]\nname = \"lib\"\ngit = \"{repo_url}\"\nversion = \"1.0.0\"\ntag = \"{tag_v1}\"\ncommit = \"{commit}\"\ncontent = \"{tree}\"\n"
        ),
    )
    .expect("restore lock");
        let reloaded = modules::load_cached(app_dir.to_str().expect("utf8"), &edits, &cache_parser)
            .expect("overlay reload");
        assert_eq!(reloaded.modules[0].path, "lib/index");
        assert_eq!(reloaded.modules[0].first_id(), pkg.modules[0].first_id());
        assert_eq!(reloaded.modules[1].path, "app/main");
        assert_ne!(reloaded.modules[1].content_hash(), old_hash);
        assert_eq!(reloaded.modules[1].first_id(), pkg.next_id);

        let selfhost_main = narra_src().join("selfhost/src/main.nra");
        let found_pkg = lspserver::find_package_directory(selfhost_main.to_str().expect("utf8"))
            .expect("find selfhost package");
        assert!(found_pkg.ends_with("selfhost"));
        assert!(lspserver::list_dependent_programs(&found_pkg).contains(&found_pkg));
        let other_members = lspserver::list_member_names(&found_pkg);
        assert!(other_members.iter().any(|name| name == "testrunner"));
        assert!(lspserver::is_member_file(
            &other_members,
            "testrunner/src/main.nra"
        ));
        println!("deps: 4/4");
    }

    #[test]
    fn nodeids() {
        let _guard = ENV_LOCK.lock();
        let root = narra_src();
        let mut targets: Vec<PathBuf> = [
            root.join("testdata/packages"),
            root.join("testdata/packages/errors"),
            root.join("testdata/pkgdump"),
        ]
        .into_iter()
        .flat_map(|folder| sorted_dirs(&folder))
        .filter(|path| path.join("narra.toml").exists())
        .collect();
        targets.push(root.join("selfhost"));
        targets.push(root.join("selfhost/tests"));
        let mut sources = Vec::new();
        collect_nra_files(&root.join("testdata"), &mut sources);
        collect_nra_files(&root.join("selfhost/src"), &mut sources);
        sources.sort();
        targets.extend(sources);

        run_suite(
            "nodeids",
            &targets,
            |target| target.display().to_string(),
            |target| {
                let Ok(pkg) = modules::load_with(target.to_str().expect("utf8"), &Overlay::new())
                else {
                    return Ok(());
                };
                modules::check_ids(&pkg)?;
                for module in &pkg.modules {
                    let ids = idcheck::collect_ids(&module.parsed.ast);
                    idcheck::check_id_list(&ids, module.first_id(), module.end_id())?;
                }
                Ok(())
            },
        );

        let generics = root.join("testdata/generics.nra");
        let pkg = modules::load_with(generics.to_str().expect("utf8"), &Overlay::new())
            .expect("generics.nra loads for dup check");
        let module = pkg.modules.last().expect("generics module");
        let mut dup_ids = idcheck::collect_ids(&module.parsed.ast);
        assert!(dup_ids.len() >= 2);
        dup_ids[1] = dup_ids[0];
        let err = idcheck::check_id_list(&dup_ids, module.first_id(), module.end_id())
            .expect_err("duplicate id must fail check_id_list");
        assert!(err.contains("is used twice"), "unexpected error: {err}");
    }
}

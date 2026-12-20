//! Persistent validated binary disk cache for `std` and non-workspace dependency packages

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

use nox_check::check::check::CheckError;
use nox_lint::{FixKind, LintCategory, LintDiagnostic, LintEdit, LintFix, Severity};
use nox_project::stdtext;
use nox_syntax::ast::Pos;
use nox_syntax::fixes::{Edit, Fix};
use xxhash_rust::xxh3::{self, Xxh3};

const MAGIC: [u8; 4] = *b"NLSP";
const CHECK_MAGIC: [u8; 4] = *b"NLCK";
const LINT_MAGIC: [u8; 4] = *b"NLLT";
const FORMAT_VERSION: u32 = 2;
const MAX_DISK_CACHE_BYTES: u64 = 128 * 1024 * 1024;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CachedSiteEntry {
    pub(crate) kind: u8,
    pub(crate) node_id: i32,
    pub(crate) start_line: i32,
    pub(crate) start_col: i32,
    pub(crate) end_line: i32,
    pub(crate) end_col: i32,
    pub(crate) name: String,
    pub(crate) declaration: i32,
    pub(crate) member: i32,
    pub(crate) is_callee: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DiskModuleCache {
    pub(crate) module_path: String,
    pub(crate) content_hash: u64,
    pub(crate) interface_hash: u64,
    pub(crate) exports: Vec<String>,
    pub(crate) sites: Vec<CachedSiteEntry>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DiskPackageCache {
    pub(crate) package_name: String,
    pub(crate) content_hash: u64,
    pub(crate) modules: Vec<DiskModuleCache>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DiskCheckModule {
    pub(crate) module_path: String,
    pub(crate) content_hash: u64,
    pub(crate) interface_hash: u64,
    pub(crate) check_errors: Vec<CheckError>,
    pub(crate) unused_errors: Vec<CheckError>,
    pub(crate) shared_write_errors: Vec<CheckError>,
    pub(crate) unused_known: bool,
    pub(crate) effects_known: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DiskCheckCache {
    pub(crate) target_hash: u64,
    pub(crate) modules: Vec<DiskCheckModule>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DiskLintModule {
    pub(crate) module_path: String,
    pub(crate) content_hash: u64,
    pub(crate) interfaces_hash: u64,
    pub(crate) diagnostics: Vec<LintDiagnostic>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DiskLintCache {
    pub(crate) config_hash: u64,
    pub(crate) modules: Vec<DiskLintModule>,
}

/// Persistent binary cache stored under the platform cache directory (`nox/`)
#[derive(Debug, Clone)]
pub struct DiskCache {
    dir: PathBuf,
}

impl DiskCache {
    /// Opens the default platform cache directory (`nox/`), or `None` if unavailable
    #[must_use]
    pub fn open_default() -> Option<Self> {
        default_cache_dir().map(Self::at_dir)
    }

    /// Creates a cache handle rooted at `dir` without creating it yet
    #[must_use]
    pub fn at_dir(dir: impl Into<PathBuf>) -> Self {
        Self { dir: dir.into() }
    }

    /// Returns the root directory storing cached entries
    #[must_use]
    pub fn dir(&self) -> &Path {
        &self.dir
    }

    /// Loads and validates a cached package entry; removes and ignores corrupt or stale files
    #[must_use]
    pub(crate) fn load_package(
        &self,
        key: &str,
        expected_content_hash: u64,
    ) -> Option<DiskPackageCache> {
        self.load_decoded(key, MAGIC, expected_content_hash, |reader| {
            decode_package_payload(reader, expected_content_hash)
        })
    }

    /// Writes a package entry atomically via a temporary file rename
    pub(crate) fn store_package(
        &self,
        key: &str,
        package: &DiskPackageCache,
    ) -> std::io::Result<()> {
        self.store_encoded(
            key,
            encode_envelope(MAGIC, package.content_hash, |payload| {
                encode_package_payload(payload, package)
            }),
        )
    }

    #[must_use]
    pub(crate) fn load_check(
        &self,
        key: &str,
        expected_target_hash: u64,
    ) -> Option<DiskCheckCache> {
        self.load_decoded(key, CHECK_MAGIC, expected_target_hash, |reader| {
            decode_check_payload(reader, expected_target_hash)
        })
    }

    pub(crate) fn store_check(&self, key: &str, check: &DiskCheckCache) -> std::io::Result<()> {
        self.store_encoded(
            key,
            encode_envelope(CHECK_MAGIC, check.target_hash, |payload| {
                encode_check_payload(payload, check)
            }),
        )
    }

    pub(crate) fn remove_check(&self, key: &str) {
        drop(fs::remove_file(self.entry_path(key)));
    }

    #[must_use]
    pub(crate) fn load_lint(&self, key: &str, expected_config_hash: u64) -> Option<DiskLintCache> {
        self.load_decoded(key, LINT_MAGIC, expected_config_hash, |reader| {
            decode_lint_payload(reader, expected_config_hash)
        })
    }

    pub(crate) fn store_lint(&self, key: &str, lint: &DiskLintCache) -> std::io::Result<()> {
        self.store_encoded(
            key,
            encode_envelope(LINT_MAGIC, lint.config_hash, |payload| {
                encode_lint_payload(payload, lint)
            }),
        )
    }

    pub(crate) fn remove_lint(&self, key: &str) {
        drop(fs::remove_file(self.entry_path(key)));
    }

    fn load_decoded<T>(
        &self,
        key: &str,
        magic: [u8; 4],
        expected_hash: u64,
        parse: impl FnOnce(&mut BinaryReader<'_>) -> Option<T>,
    ) -> Option<T> {
        let path = self.entry_path(key);
        let meta = fs::symlink_metadata(&path).ok()?;
        if !meta.is_file() || meta.len() > MAX_DISK_CACHE_BYTES {
            drop(fs::remove_file(&path));
            return None;
        }
        let bytes = fs::read(&path).ok()?;
        let decoded = decode_envelope(&bytes, magic, expected_hash, parse);
        if decoded.is_none() {
            drop(fs::remove_file(&path));
        }
        decoded
    }

    fn store_encoded(&self, key: &str, encoded: Option<Vec<u8>>) -> std::io::Result<()> {
        create_cache_dir(&self.dir)?;
        let path = self.entry_path(key);
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp_name = format!(
            ".{}.tmp.{}.{seq}",
            path.file_name().and_then(|n| n.to_str()).unwrap_or("cache"),
            std::process::id()
        );
        let tmp_path = self.dir.join(tmp_name);
        let encoded = encoded.ok_or_else(|| {
            std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "cache entry exceeds u32 binary limit",
            )
        })?;
        write_new_file(&tmp_path, &encoded)?;
        if let Err(err) = fs::rename(&tmp_path, &path) {
            drop(fs::remove_file(&tmp_path));
            return Err(err);
        }
        Ok(())
    }

    fn entry_path(&self, key: &str) -> PathBuf {
        let key_hash = xxh3::xxh3_64(key.as_bytes());
        self.dir.join(format!("{key_hash:016x}.bin"))
    }
}

fn create_cache_dir(dir: &Path) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(dir)
    }
    #[cfg(not(unix))]
    {
        fs::create_dir_all(dir)
    }
}

fn write_new_file(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    use std::io::Write;

    let mut options = fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600)
    };
    let mut file = options.open(path)?;
    if let Err(err) = file.write_all(bytes) {
        drop(file);
        drop(fs::remove_file(path));
        return Err(err);
    }
    Ok(())
}

/// Platform cache directory (`nox/`), respecting `XDG_CACHE_HOME` when set
#[must_use]
pub(crate) fn default_cache_dir() -> Option<PathBuf> {
    cache_dir_with_xdg(std::env::var_os("XDG_CACHE_HOME").as_deref())
}

fn cache_dir_with_xdg(xdg: Option<&std::ffi::OsStr>) -> Option<PathBuf> {
    if let Some(xdg) = xdg.filter(|v| !v.is_empty()) {
        return Some(PathBuf::from(xdg).join("nox"));
    }
    #[cfg(target_os = "macos")]
    {
        std::env::var_os("HOME")
            .filter(|v| !v.is_empty())
            .map(|home| PathBuf::from(home).join("Library/Caches/nox"))
    }
    #[cfg(target_os = "windows")]
    {
        std::env::var_os("LOCALAPPDATA")
            .or_else(|| {
                std::env::var_os("USERPROFILE")
                    .map(|p| PathBuf::from(p).join("AppData/Local").into_os_string())
            })
            .filter(|v| !v.is_empty())
            .map(|dir| PathBuf::from(dir).join("nox"))
    }
    #[cfg(all(unix, not(target_os = "macos")))]
    {
        std::env::var_os("HOME")
            .filter(|v| !v.is_empty())
            .map(|home| PathBuf::from(home).join(".cache/nox"))
    }
}

#[must_use]
pub(crate) fn std_rev_hash() -> u64 {
    static STD_HASH: OnceLock<u64> = OnceLock::new();
    *STD_HASH.get_or_init(|| {
        let mut hasher = Xxh3::new();
        for (path, source) in stdtext::all_std_sources() {
            hasher.update(path.as_bytes());
            hasher.update(&[0]);
            hasher.update(source.as_bytes());
            hasher.update(&[0]);
        }
        hasher.digest()
    })
}

fn server_version_hash() -> u64 {
    xxh3::xxh3_64(env!("CARGO_PKG_VERSION").as_bytes())
}

struct BinaryWriter {
    buf: Vec<u8>,
}

impl BinaryWriter {
    const fn new() -> Self {
        Self { buf: Vec::new() }
    }

    fn write_u8(&mut self, value: u8) {
        self.buf.push(value);
    }

    fn write_bool(&mut self, value: bool) {
        self.write_u8(u8::from(value));
    }

    fn write_u32(&mut self, value: u32) {
        self.buf.extend_from_slice(&value.to_le_bytes());
    }

    fn write_i32(&mut self, value: i32) {
        self.buf.extend_from_slice(&value.to_le_bytes());
    }

    fn write_u64(&mut self, value: u64) {
        self.buf.extend_from_slice(&value.to_le_bytes());
    }

    fn write_len(&mut self, len: usize) -> Option<()> {
        let len = u32::try_from(len).ok()?;
        self.write_u32(len);
        Some(())
    }

    fn write_str(&mut self, value: &str) -> Option<()> {
        self.write_len(value.len())?;
        self.buf.extend_from_slice(value.as_bytes());
        Some(())
    }
}

struct BinaryReader<'a> {
    bytes: &'a [u8],
    cursor: usize,
}

impl<'a> BinaryReader<'a> {
    const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, cursor: 0 }
    }

    fn read_bytes(&mut self, len: usize) -> Option<&'a [u8]> {
        let end = self.cursor.checked_add(len)?;
        let slice = self.bytes.get(self.cursor..end)?;
        self.cursor = end;
        Some(slice)
    }

    fn read_u8(&mut self) -> Option<u8> {
        let byte = *self.bytes.get(self.cursor)?;
        self.cursor += 1;
        Some(byte)
    }

    fn read_bool(&mut self) -> Option<bool> {
        match self.read_u8()? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }

    fn read_u32(&mut self) -> Option<u32> {
        let bytes: [u8; 4] = self.read_bytes(4)?.try_into().ok()?;
        Some(u32::from_le_bytes(bytes))
    }

    fn read_i32(&mut self) -> Option<i32> {
        let bytes: [u8; 4] = self.read_bytes(4)?.try_into().ok()?;
        Some(i32::from_le_bytes(bytes))
    }

    fn read_u64(&mut self) -> Option<u64> {
        let bytes: [u8; 8] = self.read_bytes(8)?.try_into().ok()?;
        Some(u64::from_le_bytes(bytes))
    }

    fn read_str(&mut self) -> Option<String> {
        let len = self.read_u32()? as usize;
        let bytes = self.read_bytes(len)?;
        std::str::from_utf8(bytes).ok().map(ToOwned::to_owned)
    }

    const fn is_eof(&self) -> bool {
        self.cursor == self.bytes.len()
    }
}

fn encode_envelope(
    magic: [u8; 4],
    tag_hash: u64,
    write_payload: impl FnOnce(&mut BinaryWriter) -> Option<()>,
) -> Option<Vec<u8>> {
    let mut payload = BinaryWriter::new();
    write_payload(&mut payload)?;
    let payload_bytes = payload.buf;
    let payload_len = u32::try_from(payload_bytes.len()).ok()?;
    let checksum = xxh3::xxh3_64(&payload_bytes);

    let mut out = BinaryWriter::new();
    out.buf.extend_from_slice(&magic);
    out.write_u32(FORMAT_VERSION);
    out.write_u64(server_version_hash());
    out.write_u64(std_rev_hash());
    out.write_u64(tag_hash);
    out.write_u32(payload_len);
    out.write_u64(checksum);
    out.buf.extend_from_slice(&payload_bytes);
    Some(out.buf)
}

fn decode_envelope<T>(
    bytes: &[u8],
    magic: [u8; 4],
    expected_hash: u64,
    read_payload: impl FnOnce(&mut BinaryReader<'_>) -> Option<T>,
) -> Option<T> {
    let mut header = BinaryReader::new(bytes);
    if header.read_bytes(4)? != magic {
        return None;
    }
    if header.read_u32()? != FORMAT_VERSION {
        return None;
    }
    if header.read_u64()? != server_version_hash() {
        return None;
    }
    if header.read_u64()? != std_rev_hash() {
        return None;
    }
    if header.read_u64()? != expected_hash {
        return None;
    }
    let payload_len = header.read_u32()? as usize;
    let checksum = header.read_u64()?;
    let payload = header.read_bytes(payload_len)?;
    if !header.is_eof() || xxh3::xxh3_64(payload) != checksum {
        return None;
    }

    let mut reader = BinaryReader::new(payload);
    let value = read_payload(&mut reader)?;
    reader.is_eof().then_some(value)
}

fn encode_package_payload(payload: &mut BinaryWriter, package: &DiskPackageCache) -> Option<()> {
    payload.write_str(&package.package_name)?;
    payload.write_len(package.modules.len())?;
    for module in &package.modules {
        payload.write_str(&module.module_path)?;
        payload.write_u64(module.content_hash);
        payload.write_u64(module.interface_hash);
        payload.write_len(module.exports.len())?;
        for export in &module.exports {
            payload.write_str(export)?;
        }
        payload.write_len(module.sites.len())?;
        for site in &module.sites {
            payload.write_u8(site.kind);
            payload.write_i32(site.node_id);
            payload.write_i32(site.start_line);
            payload.write_i32(site.start_col);
            payload.write_i32(site.end_line);
            payload.write_i32(site.end_col);
            payload.write_str(&site.name)?;
            payload.write_i32(site.declaration);
            payload.write_i32(site.member);
            payload.write_bool(site.is_callee);
        }
    }
    Some(())
}

fn decode_package_payload(
    reader: &mut BinaryReader<'_>,
    content_hash: u64,
) -> Option<DiskPackageCache> {
    let package_name = reader.read_str()?;
    let module_count = reader.read_u32()? as usize;
    let mut modules = Vec::with_capacity(module_count.min(4096));
    for _ in 0..module_count {
        let module_path = reader.read_str()?;
        let mod_hash = reader.read_u64()?;
        let interface_hash = reader.read_u64()?;
        let export_count = reader.read_u32()? as usize;
        let mut exports = Vec::with_capacity(export_count.min(4096));
        for _ in 0..export_count {
            exports.push(reader.read_str()?);
        }
        let site_count = reader.read_u32()? as usize;
        let mut sites = Vec::with_capacity(site_count.min(65536));
        for _ in 0..site_count {
            sites.push(CachedSiteEntry {
                kind: reader.read_u8()?,
                node_id: reader.read_i32()?,
                start_line: reader.read_i32()?,
                start_col: reader.read_i32()?,
                end_line: reader.read_i32()?,
                end_col: reader.read_i32()?,
                name: reader.read_str()?,
                declaration: reader.read_i32()?,
                member: reader.read_i32()?,
                is_callee: reader.read_bool()?,
            });
        }
        modules.push(DiskModuleCache {
            module_path,
            content_hash: mod_hash,
            interface_hash,
            exports,
            sites,
        });
    }
    Some(DiskPackageCache {
        package_name,
        content_hash,
        modules,
    })
}

fn write_pos(writer: &mut BinaryWriter, pos: Pos) {
    writer.write_i32(pos.line);
    writer.write_i32(pos.column);
}

fn read_pos(reader: &mut BinaryReader<'_>) -> Option<Pos> {
    Some(Pos {
        line: reader.read_i32()?,
        column: reader.read_i32()?,
    })
}

fn write_errors(writer: &mut BinaryWriter, errors: &[CheckError]) -> Option<()> {
    writer.write_len(errors.len())?;
    for error in errors {
        writer.write_str(&error.code)?;
        writer.write_str(&error.file)?;
        write_pos(writer, error.pos);
        writer.write_str(&error.message)?;
        writer.write_len(error.fixes.len())?;
        for fix in &error.fixes {
            writer.write_str(&fix.title)?;
            writer.write_len(fix.edits.len())?;
            for edit in &fix.edits {
                write_pos(writer, edit.start);
                write_pos(writer, edit.end);
                writer.write_str(&edit.text)?;
            }
        }
    }
    Some(())
}

fn read_errors(reader: &mut BinaryReader<'_>) -> Option<Vec<CheckError>> {
    let count = reader.read_u32()? as usize;
    let mut errors = Vec::with_capacity(count.min(4096));
    for _ in 0..count {
        let code = reader.read_str()?;
        let file = reader.read_str()?;
        let pos = read_pos(reader)?;
        let message = reader.read_str()?;
        let fix_count = reader.read_u32()? as usize;
        let mut fixes = Vec::with_capacity(fix_count.min(64));
        for _ in 0..fix_count {
            let title = reader.read_str()?;
            let edit_count = reader.read_u32()? as usize;
            let mut edits = Vec::with_capacity(edit_count.min(256));
            for _ in 0..edit_count {
                edits.push(Edit {
                    start: read_pos(reader)?,
                    end: read_pos(reader)?,
                    text: reader.read_str()?,
                });
            }
            fixes.push(Fix { title, edits });
        }
        errors.push(CheckError {
            code,
            file,
            pos,
            message,
            fixes,
        });
    }
    Some(errors)
}

fn encode_check_payload(payload: &mut BinaryWriter, check: &DiskCheckCache) -> Option<()> {
    payload.write_len(check.modules.len())?;
    for module in &check.modules {
        payload.write_str(&module.module_path)?;
        payload.write_u64(module.content_hash);
        payload.write_u64(module.interface_hash);
        payload.write_bool(module.unused_known);
        payload.write_bool(module.effects_known);
        write_errors(payload, &module.check_errors)?;
        write_errors(payload, &module.unused_errors)?;
        write_errors(payload, &module.shared_write_errors)?;
    }
    Some(())
}

fn decode_check_payload(reader: &mut BinaryReader<'_>, target_hash: u64) -> Option<DiskCheckCache> {
    let module_count = reader.read_u32()? as usize;
    let mut modules = Vec::with_capacity(module_count.min(4096));
    for _ in 0..module_count {
        modules.push(DiskCheckModule {
            module_path: reader.read_str()?,
            content_hash: reader.read_u64()?,
            interface_hash: reader.read_u64()?,
            unused_known: reader.read_bool()?,
            effects_known: reader.read_bool()?,
            check_errors: read_errors(reader)?,
            unused_errors: read_errors(reader)?,
            shared_write_errors: read_errors(reader)?,
        });
    }
    Some(DiskCheckCache {
        target_hash,
        modules,
    })
}

const fn category_to_u8(category: LintCategory) -> u8 {
    match category {
        LintCategory::Correctness => 0,
        LintCategory::Suspicious => 1,
        LintCategory::Style => 2,
        LintCategory::Perf => 3,
        LintCategory::Pedantic => 4,
        LintCategory::Restriction => 5,
    }
}

const fn u8_to_category(tag: u8) -> Option<LintCategory> {
    match tag {
        0 => Some(LintCategory::Correctness),
        1 => Some(LintCategory::Suspicious),
        2 => Some(LintCategory::Style),
        3 => Some(LintCategory::Perf),
        4 => Some(LintCategory::Pedantic),
        5 => Some(LintCategory::Restriction),
        _ => None,
    }
}

const fn severity_to_u8(severity: Severity) -> u8 {
    match severity {
        Severity::Off => 0,
        Severity::Warn => 1,
        Severity::Error => 2,
    }
}

const fn u8_to_severity(tag: u8) -> Option<Severity> {
    match tag {
        0 => Some(Severity::Off),
        1 => Some(Severity::Warn),
        2 => Some(Severity::Error),
        _ => None,
    }
}

const fn fix_kind_to_u8(kind: FixKind) -> u8 {
    match kind {
        FixKind::SafeFix => 0,
        FixKind::Suggestion => 1,
        FixKind::DangerousFix => 2,
    }
}

const fn u8_to_fix_kind(tag: u8) -> Option<FixKind> {
    match tag {
        0 => Some(FixKind::SafeFix),
        1 => Some(FixKind::Suggestion),
        2 => Some(FixKind::DangerousFix),
        _ => None,
    }
}

fn encode_lint_payload(payload: &mut BinaryWriter, lint: &DiskLintCache) -> Option<()> {
    payload.write_len(lint.modules.len())?;
    for module in &lint.modules {
        payload.write_str(&module.module_path)?;
        payload.write_u64(module.content_hash);
        payload.write_u64(module.interfaces_hash);
        payload.write_len(module.diagnostics.len())?;
        for diag in &module.diagnostics {
            payload.write_str(&diag.rule)?;
            payload.write_u8(category_to_u8(diag.category));
            payload.write_u8(severity_to_u8(diag.severity));
            write_pos(payload, diag.pos);
            write_pos(payload, diag.end);
            payload.write_str(&diag.message)?;
            match &diag.hint {
                Some(hint) => {
                    payload.write_bool(true);
                    payload.write_str(hint)?;
                }
                None => payload.write_bool(false),
            }
            payload.write_bool(diag.unnecessary);
            match &diag.fix {
                Some(fix) => {
                    payload.write_bool(true);
                    payload.write_str(&fix.title)?;
                    payload.write_u8(fix_kind_to_u8(fix.kind));
                    payload.write_len(fix.edits.len())?;
                    for edit in &fix.edits {
                        write_pos(payload, edit.start);
                        write_pos(payload, edit.end);
                        payload.write_str(&edit.text)?;
                    }
                }
                None => payload.write_bool(false),
            }
        }
    }
    Some(())
}

fn decode_lint_payload(reader: &mut BinaryReader<'_>, config_hash: u64) -> Option<DiskLintCache> {
    let module_count = reader.read_u32()? as usize;
    let mut modules = Vec::with_capacity(module_count.min(4096));
    for _ in 0..module_count {
        let module_path = reader.read_str()?;
        let content_hash = reader.read_u64()?;
        let interfaces_hash = reader.read_u64()?;
        let diag_count = reader.read_u32()? as usize;
        let mut diagnostics = Vec::with_capacity(diag_count.min(4096));
        for _ in 0..diag_count {
            let rule = reader.read_str()?.into();
            let category = u8_to_category(reader.read_u8()?)?;
            let severity = u8_to_severity(reader.read_u8()?)?;
            let pos = read_pos(reader)?;
            let end = read_pos(reader)?;
            let message = reader.read_str()?;
            let hint = if reader.read_bool()? {
                Some(reader.read_str()?)
            } else {
                None
            };
            let unnecessary = reader.read_bool()?;
            let fix = if reader.read_bool()? {
                let title = reader.read_str()?;
                let kind = u8_to_fix_kind(reader.read_u8()?)?;
                let edit_count = reader.read_u32()? as usize;
                let mut edits = Vec::with_capacity(edit_count.min(256));
                for _ in 0..edit_count {
                    edits.push(LintEdit {
                        start: read_pos(reader)?,
                        end: read_pos(reader)?,
                        text: reader.read_str()?,
                    });
                }
                Some(LintFix { title, kind, edits })
            } else {
                None
            };
            diagnostics.push(LintDiagnostic {
                rule,
                category,
                severity,
                pos,
                end,
                message,
                hint,
                unnecessary,
                fix,
            });
        }
        modules.push(DiskLintModule {
            module_path,
            content_hash,
            interfaces_hash,
            diagnostics,
        });
    }
    Some(DiskLintCache {
        config_hash,
        modules,
    })
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;

    use super::{CachedSiteEntry, DiskCache, DiskModuleCache, DiskPackageCache};

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(name: &str) -> Self {
            let dir =
                std::env::temp_dir().join(format!("nox-db-test-{name}-{}", std::process::id()));
            drop(fs::remove_dir_all(&dir));
            fs::create_dir_all(&dir).expect("create temp dir");
            Self(dir)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            drop(fs::remove_dir_all(&self.0));
        }
    }

    fn sample_package(hash: u64) -> DiskPackageCache {
        DiskPackageCache {
            package_name: "std".to_owned(),
            content_hash: hash,
            modules: vec![DiskModuleCache {
                module_path: "std/string".to_owned(),
                content_hash: 0x1234,
                interface_hash: 0x5678,
                exports: vec!["length".to_owned(), "slice".to_owned()],
                sites: vec![CachedSiteEntry {
                    kind: 4,
                    node_id: -1,
                    start_line: 1,
                    start_col: 17,
                    end_line: 1,
                    end_col: 23,
                    name: "length".to_owned(),
                    declaration: 0,
                    member: -1,
                    is_callee: false,
                }],
            }],
        }
    }

    #[test]
    fn round_trips_validates_and_drops_corrupt_entries() {
        let dir = TempDir::new("disk-cache");
        let cache = DiskCache::at_dir(&dir.0);
        let sample = sample_package(0xdead_beef);
        cache.store_package("std", &sample).expect("store");

        assert_eq!(
            cache.load_package("std", 0xdead_beef),
            Some(sample),
            "valid hit"
        );
        assert_eq!(
            cache.load_package("std", 0xfeed_face),
            None,
            "hash mismatch misses"
        );

        // Corrupt a stored file and verify it returns None and deletes the corrupt file
        let sample2 = sample_package(0xdead_beef);
        cache.store_package("std", &sample2).expect("re-store");
        let path = cache.entry_path("std");
        let mut bytes = fs::read(&path).expect("read bin");
        let last = bytes.len() - 1;
        bytes[last] ^= 0xff;
        fs::write(&path, bytes).expect("corrupt bin");
        assert_eq!(
            cache.load_package("std", 0xdead_beef),
            None,
            "corrupt rejected"
        );
        assert!(!path.exists(), "corrupt file removed");

        let check_entry = super::DiskCheckCache {
            target_hash: 0x1122_3344,
            modules: vec![super::DiskCheckModule {
                module_path: "app/main".to_owned(),
                content_hash: 0x5566,
                interface_hash: 0x7788,
                check_errors: vec![nox_check::check::check::CheckError {
                    code: "E0119".to_owned(),
                    file: "src/main.nra".to_owned(),
                    pos: nox_syntax::ast::Pos { line: 2, column: 5 },
                    message: "mismatch".to_owned(),
                    fixes: Vec::new(),
                }],
                unused_errors: Vec::new(),
                shared_write_errors: Vec::new(),
                unused_known: false,
                effects_known: false,
            }],
        };
        cache
            .store_check("check:app", &check_entry)
            .expect("store check");
        assert_eq!(
            cache.load_check("check:app", 0x1122_3344),
            Some(check_entry)
        );
        assert_eq!(cache.load_check("check:app", 0x9999), None);

        let lint_entry = super::DiskLintCache {
            config_hash: 0xabcd_ef01,
            modules: vec![super::DiskLintModule {
                module_path: "app/main".to_owned(),
                content_hash: 0x5566,
                interfaces_hash: 0x7788,
                diagnostics: vec![nox_lint::LintDiagnostic {
                    rule: "yoda".into(),
                    category: nox_lint::LintCategory::Style,
                    severity: nox_lint::Severity::Error,
                    pos: nox_syntax::ast::Pos { line: 3, column: 7 },
                    end: nox_syntax::ast::Pos {
                        line: 3,
                        column: 13,
                    },
                    message: "yoda condition".to_owned(),
                    hint: Some("flip sides".to_owned()),
                    unnecessary: false,
                    fix: Some(nox_lint::LintFix {
                        title: "flip".to_owned(),
                        kind: nox_lint::FixKind::SafeFix,
                        edits: vec![nox_lint::LintEdit::new(
                            nox_syntax::ast::Pos { line: 3, column: 7 },
                            nox_syntax::ast::Pos {
                                line: 3,
                                column: 13,
                            },
                            "x == 1",
                        )],
                    }),
                }],
            }],
        };
        cache
            .store_lint("lint:app", &lint_entry)
            .expect("store lint");
        assert_eq!(
            cache.load_lint("lint:app", 0xabcd_ef01),
            Some(lint_entry),
            "lint round-trip hits"
        );
        assert_eq!(
            cache.load_lint("lint:app", 0x1111),
            None,
            "lint config mismatch misses"
        );

        let default_dir = super::default_cache_dir().expect("default cache dir");
        assert!(
            default_dir.ends_with("nox"),
            "default cache dir ends with nox: {default_dir:?}"
        );
        let xdg_dir =
            super::cache_dir_with_xdg(Some(std::ffi::OsStr::new("/tmp/xdg-root"))).expect("xdg");
        assert_eq!(xdg_dir, PathBuf::from("/tmp/xdg-root/nox"));
    }

    #[test]
    fn enforces_size_limit_permissions_and_rejects_symlinks() {
        let dir = TempDir::new("disk-cache-security");
        let cache = DiskCache::at_dir(&dir.0);
        let sample = sample_package(0xdead_beef);
        cache.store_package("target-pkg", &sample).expect("store");

        let oversized_path = cache.entry_path("oversized");
        let sparse = fs::File::create(&oversized_path).expect("create oversized");
        sparse
            .set_len(super::MAX_DISK_CACHE_BYTES + 1)
            .expect("extend oversized");
        drop(sparse);
        assert!(
            cache.load_package("oversized", 1).is_none(),
            "oversized entry is rejected"
        );
        assert!(
            !oversized_path.exists(),
            "oversized entry is removed on load"
        );

        #[cfg(unix)]
        {
            use std::os::unix::fs::{PermissionsExt, symlink};
            let nested_dir = dir.0.join("nested-sub/inner");
            super::create_cache_dir(&nested_dir).expect("create cache dir");
            let dir_mode = fs::metadata(&nested_dir)
                .expect("dir metadata")
                .permissions()
                .mode()
                & 0o777;
            assert_eq!(dir_mode, 0o700, "cache dir created with 0o700");

            let target = dir.0.join("target.txt");
            fs::write(&target, b"keep").expect("write target");
            let link = nested_dir.join("preexisting-tmp");
            symlink(&target, &link).expect("plant symlink");
            let err = super::write_new_file(&link, b"overwrite").expect_err("symlink rejected");
            assert_eq!(err.kind(), std::io::ErrorKind::AlreadyExists);
            assert_eq!(
                fs::read(&target).expect("read target"),
                b"keep",
                "symlink target untouched"
            );

            let fresh = nested_dir.join("fresh.bin");
            super::write_new_file(&fresh, b"ok").expect("write fresh file");
            let file_mode = fs::metadata(&fresh)
                .expect("file metadata")
                .permissions()
                .mode()
                & 0o777;
            assert_eq!(file_mode, 0o600, "cache temp file created with 0o600");

            let sym_entry = cache.entry_path("symlinked-entry");
            let valid_entry = cache.entry_path("target-pkg");
            symlink(&valid_entry, &sym_entry).expect("plant entry symlink");
            assert!(
                cache.load_package("target-pkg", 0xdead_beef).is_some(),
                "precondition: target cache entry exists"
            );
            assert_eq!(
                cache.load_package("symlinked-entry", 0xdead_beef),
                None,
                "symlink cache entry rejected on load"
            );
            assert!(
                valid_entry.exists(),
                "symlink target preserved when symlink entry rejected"
            );
        }
    }
}

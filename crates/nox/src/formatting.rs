use std::path::{Path, PathBuf};
use std::{fs, io};

use lsp_types::{Position, Range, TextEdit};
use nox_db::project;
use nox_db::uri::{self, PositionEncoding};
use nox_fmt::{FmtConfig, LineEdit};

use crate::config::LspFmtConfig;
use crate::protocol::INVALID_PARAMS;
use crate::scheduler::{CancelToken, JobError};

pub(crate) fn format_document(
    open_text: Option<&str>,
    path: &str,
    encoding: PositionEncoding,
    minimal_diff: bool,
    lsp_fmt: &LspFmtConfig,
    token: &CancelToken,
) -> Result<Option<Vec<TextEdit>>, JobError> {
    let Some((text, config)) = prepare_inputs(open_text, path, lsp_fmt, token)? else {
        return Ok(Some(Vec::new()));
    };

    let Ok(formatted) = nox_fmt::format_source(&text, config) else {
        return Ok(None);
    };
    if formatted == text {
        return Ok(Some(Vec::new()));
    }

    if minimal_diff {
        let line_edits = nox_fmt::diff_line_edits(&text, &formatted);
        return Ok(Some(line_edits_to_text_edits(&text, &line_edits, encoding)));
    }

    let mut line_count = 0_u32;
    let mut last_line = "";
    for line in text.split('\n') {
        last_line = line;
        line_count += 1;
    }
    let last_line_index = line_count.saturating_sub(1);
    let last_characters = uri::count_units(last_line, last_line.chars().count(), encoding);

    Ok(Some(vec![TextEdit {
        range: Range {
            start: Position {
                line: 0,
                character: 0,
            },
            end: Position {
                line: last_line_index,
                character: last_characters,
            },
        },
        new_text: formatted,
    }]))
}

pub(crate) fn format_document_range(
    open_text: Option<&str>,
    path: &str,
    range: Range,
    encoding: PositionEncoding,
    lsp_fmt: &LspFmtConfig,
    token: &CancelToken,
) -> Result<Option<Vec<TextEdit>>, JobError> {
    if range.end < range.start {
        return Ok(Some(Vec::new()));
    }
    let Some((text, config)) = prepare_inputs(open_text, path, lsp_fmt, token)? else {
        return Ok(Some(Vec::new()));
    };

    let start_line = range.start.line;
    let end_line = if range.end.line > range.start.line && range.end.character == 0 {
        range.end.line
    } else {
        range.end.line.saturating_add(1)
    };
    let Ok(line_edits) = nox_fmt::format_range(&text, config, start_line, end_line) else {
        return Ok(None);
    };
    Ok(Some(line_edits_to_text_edits(&text, &line_edits, encoding)))
}

pub(crate) fn discover_fmt_config(path: &str) -> Result<(FmtConfig, Option<String>), String> {
    let directory = nox_fmt::get_directory(path, false);
    nox_fmt::find_config_with_dir(&directory, |dir| {
        project::find_workspace(dir).map(|ws| ws.root)
    })
}

pub(crate) fn canonical_parent(path: &Path) -> Option<PathBuf> {
    path.parent()
        .filter(|p| !p.as_os_str().is_empty())
        .map(|parent| {
            let resolved = fs::canonicalize(parent).unwrap_or_else(|_| parent.to_path_buf());
            if cfg!(windows) {
                PathBuf::from(uri::clean_windows_path(&resolved.to_string_lossy()))
            } else {
                resolved
            }
        })
}

pub(crate) fn load_fmt_config_file(path: &Path) -> Result<(FmtConfig, Option<String>), String> {
    let cfg = nox_fmt::load_fmt_config_file(path)?;
    let config_dir = canonical_parent(path).map(|dir| dir.to_string_lossy().into_owned());
    Ok((cfg, config_dir))
}

fn prepare_inputs(
    open_text: Option<&str>,
    path: &str,
    lsp_fmt: &LspFmtConfig,
    token: &CancelToken,
) -> Result<Option<(String, FmtConfig)>, JobError> {
    let text = match open_text {
        Some(text) => text.to_owned(),
        None => fs::read_to_string(path).map_err(|err| rpc_err(format_io_error(path, &err)))?,
    };
    token.check()?;

    let (mut config, config_dir) = discover_fmt_config(path).map_err(rpc_err)?;
    lsp_fmt.apply_to_fmt(&mut config);
    token.check()?;

    if config.is_ignored_in(path, config_dir.as_deref()) {
        return Ok(None);
    }
    Ok(Some((text, config)))
}

fn line_edits_to_text_edits(
    text: &str,
    edits: &[LineEdit],
    encoding: PositionEncoding,
) -> Vec<TextEdit> {
    let lines: Vec<&str> = text.split('\n').collect();
    edits
        .iter()
        .map(|edit| TextEdit {
            range: Range {
                start: Position {
                    line: edit.start_line,
                    character: byte_col_to_units(&lines, edit.start_line, edit.start_col, encoding),
                },
                end: Position {
                    line: edit.end_line,
                    character: byte_col_to_units(&lines, edit.end_line, edit.end_col, encoding),
                },
            },
            new_text: edit.new_text.clone(),
        })
        .collect()
}

fn byte_col_to_units(
    lines: &[&str],
    line: u32,
    byte_col: usize,
    encoding: PositionEncoding,
) -> u32 {
    if byte_col == 0 {
        return 0;
    }
    let Some(line_text) = lines.get(line as usize).copied() else {
        return 0;
    };
    let chars = line_text.get(..byte_col).map_or_else(
        || line_text.chars().count(),
        |prefix| prefix.chars().count(),
    );
    uri::count_units(line_text, chars, encoding)
}

const fn rpc_err(message: String) -> JobError {
    JobError::Rpc {
        code: INVALID_PARAMS,
        message,
    }
}

fn format_io_error(path: &str, err: &io::Error) -> String {
    if err.kind() == io::ErrorKind::NotFound {
        return format!("{path}: No such file or directory");
    }
    let reason = err.to_string();
    let clean = reason
        .rsplit_once(" (os error ")
        .map_or(reason.as_str(), |(msg, _)| msg);
    format!("{path}: {clean}")
}

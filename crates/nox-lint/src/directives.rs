//! Inline suppression directives (`// nox-ignore`, `// nox-ignore-next-line`, and
//! `// narra-ignore*` aliases) and directive lint rules (`17` through `20`)

use indexmap::IndexSet;
use nox_syntax::ast::Pos;
use nox_syntax::trivia::{Comment, CommentKind};
use smol_str::SmolStr;

use crate::catalog::{DIRECTIVE_RULES_MASK, RuleId};
use crate::config::{FixKind, LintCategory, Severity};
use crate::engine::LintDiagnostic;
use crate::rules::{AstLintContext, LintEdit, LintFix, RawLint};

#[derive(Clone, Debug)]
struct DirectiveRule {
    name: SmolStr,
    pos: Pos,
    end: Pos,
    used: bool,
}

#[derive(Clone, Debug)]
struct Directive<'a> {
    comment: &'a Comment,
    end: Pos,
    keyword: &'static str,
    keyword_end: Pos,
    target_line: i32,
    rules: Vec<DirectiveRule>,
    description: Option<String>,
    unlimited_used: bool,
}

pub(crate) fn apply_directives(
    ctx: &AstLintContext<'_>,
    mask: u32,
    severities: &[Severity; RuleId::ALL.len()],
    raw: Vec<RawLint>,
) -> Vec<LintDiagnostic> {
    if raw.is_empty() && (mask & DIRECTIVE_RULES_MASK) == 0 {
        return Vec::new();
    }
    let mut directives = parse_directives(ctx);
    let mut emitted = Vec::with_capacity(raw.len());

    for item in raw {
        let Some(id) = RuleId::from_name(item.rule) else {
            continue;
        };
        if (mask & id.bit()) == 0 {
            continue;
        }
        let severity = severities[id as usize];
        if severity == Severity::Off {
            continue;
        }
        if !directives.is_empty()
            && suppress_with_directives(&mut directives, item.pos.line, item.rule)
        {
            continue;
        }
        emitted.push(LintDiagnostic {
            rule: SmolStr::new_static(item.rule),
            category: id.meta().category,
            severity,
            pos: item.pos,
            end: item.end,
            message: item.message,
            hint: item.hint,
            unnecessary: item.unnecessary,
            fix: item.fix,
        });
    }

    if !directives.is_empty() && (mask & DIRECTIVE_RULES_MASK) != 0 {
        check_directive_rules(ctx, severities, &directives, &mut emitted);
    }
    if emitted.len() > 1 {
        emitted.sort_by(|left, right| {
            (
                left.pos.line,
                left.pos.column,
                left.end.line,
                left.end.column,
            )
                .cmp(&(
                    right.pos.line,
                    right.pos.column,
                    right.end.line,
                    right.end.column,
                ))
                .then_with(|| left.rule.cmp(&right.rule))
        });
    }
    emitted
}

fn suppress_with_directives(directives: &mut [Directive<'_>], line: i32, rule: &str) -> bool {
    let mut suppressed = false;
    for directive in directives {
        if directive.target_line != line {
            continue;
        }
        if directive.rules.is_empty() {
            directive.unlimited_used = true;
            suppressed = true;
            continue;
        }
        for token in &mut directive.rules {
            if token.name == rule {
                token.used = true;
                suppressed = true;
            }
        }
    }
    suppressed
}

fn check_directive_rules(
    ctx: &AstLintContext<'_>,
    severities: &[Severity; RuleId::ALL.len()],
    directives: &[Directive<'_>],
    emitted: &mut Vec<LintDiagnostic>,
) {
    let unlimited_sev = severities[RuleId::CommentsNoUnlimitedDisable as usize];
    let duplicate_sev = severities[RuleId::CommentsNoDuplicateDisable as usize];
    let require_desc_sev = severities[RuleId::CommentsRequireIgnoreDescription as usize];
    let unused_sev = severities[RuleId::UnusedDisableDirective as usize];

    for directive in directives {
        if directive.rules.is_empty() {
            if unlimited_sev != Severity::Off {
                emitted.push(LintDiagnostic {
                    rule: SmolStr::new_static(RuleId::CommentsNoUnlimitedDisable.as_str()),
                    category: LintCategory::Pedantic,
                    severity: unlimited_sev,
                    pos: directive.comment.pos,
                    end: directive.keyword_end,
                    message: format!(
                        "`// {}` without rule names suppresses every lint rule",
                        directive.keyword
                    ),
                    hint: Some("list the specific rule names to suppress".to_owned()),
                    unnecessary: false,
                    fix: None,
                });
            }
            if unused_sev != Severity::Off && !directive.unlimited_used {
                emitted.push(unused_directive_diagnostic(ctx, directive, unused_sev));
            }
        } else {
            emit_duplicate_disable_diagnostics(directive, duplicate_sev, emitted);
            emit_unused_disable_diagnostics(ctx, directive, unused_sev, emitted);
        }

        if require_desc_sev != Severity::Off
            && directive.description.as_deref().is_none_or(str::is_empty)
        {
            emitted.push(LintDiagnostic {
                rule: SmolStr::new_static(RuleId::CommentsRequireIgnoreDescription.as_str()),
                category: LintCategory::Pedantic,
                severity: require_desc_sev,
                pos: directive.comment.pos,
                end: directive.end,
                message: format!(
                    "`// {}` requires a `-- <reason>` description",
                    directive.keyword
                ),
                hint: None,
                unnecessary: false,
                fix: None,
            });
        }
    }
}

fn emit_duplicate_disable_diagnostics(
    directive: &Directive<'_>,
    severity: Severity,
    emitted: &mut Vec<LintDiagnostic>,
) {
    if severity == Severity::Off {
        return;
    }
    let mut seen: IndexSet<&str> = IndexSet::new();
    let mut unique_names: Vec<&str> = Vec::new();
    let mut duplicates: Vec<&DirectiveRule> = Vec::new();
    for token in &directive.rules {
        if seen.insert(token.name.as_str()) {
            unique_names.push(token.name.as_str());
        } else {
            duplicates.push(token);
        }
    }
    if duplicates.is_empty() {
        return;
    }
    let rewritten = format_directive(
        directive.keyword,
        &unique_names,
        directive.description.as_deref(),
    );
    for (idx, dup) in duplicates.into_iter().enumerate() {
        let fix = (idx == 0).then(|| {
            LintFix::new(
                "remove duplicate rule names from disable directive",
                FixKind::SafeFix,
                vec![LintEdit::new(
                    directive.comment.pos,
                    directive.end,
                    rewritten.clone(),
                )],
            )
        });
        emitted.push(LintDiagnostic {
            rule: SmolStr::new_static(RuleId::CommentsNoDuplicateDisable.as_str()),
            category: LintCategory::Style,
            severity,
            pos: dup.pos,
            end: dup.end,
            message: format!("duplicate rule `{}` in disable directive", dup.name),
            hint: None,
            unnecessary: false,
            fix,
        });
    }
}

fn emit_unused_disable_diagnostics(
    ctx: &AstLintContext<'_>,
    directive: &Directive<'_>,
    severity: Severity,
    emitted: &mut Vec<LintDiagnostic>,
) {
    if severity == Severity::Off {
        return;
    }
    let mut seen_used: IndexSet<&str> = IndexSet::new();
    let mut kept: Vec<&str> = Vec::new();
    let mut unused_tokens: Vec<&DirectiveRule> = Vec::new();
    let mut seen_unused: IndexSet<&str> = IndexSet::new();

    for token in &directive.rules {
        if token.used {
            if seen_used.insert(token.name.as_str()) {
                kept.push(token.name.as_str());
            }
        } else if seen_unused.insert(token.name.as_str()) {
            unused_tokens.push(token);
        }
    }
    if unused_tokens.is_empty() {
        return;
    }

    if kept.is_empty() {
        emitted.push(unused_directive_diagnostic(ctx, directive, severity));
        return;
    }

    let rewritten = format_directive(directive.keyword, &kept, directive.description.as_deref());
    for (idx, token) in unused_tokens.into_iter().enumerate() {
        let fix = (idx == 0).then(|| {
            LintFix::new(
                "remove unused rule from disable directive",
                FixKind::SafeFix,
                vec![LintEdit::new(
                    directive.comment.pos,
                    directive.end,
                    rewritten.clone(),
                )],
            )
        });
        emitted.push(LintDiagnostic {
            rule: SmolStr::new_static(RuleId::UnusedDisableDirective.as_str()),
            category: LintCategory::Suspicious,
            severity,
            pos: token.pos,
            end: token.end,
            message: format!("unused disable directive for `{}`", token.name),
            hint: None,
            unnecessary: true,
            fix,
        });
    }
}

fn unused_directive_diagnostic(
    ctx: &AstLintContext<'_>,
    directive: &Directive<'_>,
    severity: Severity,
) -> LintDiagnostic {
    LintDiagnostic {
        rule: SmolStr::new_static(RuleId::UnusedDisableDirective.as_str()),
        category: LintCategory::Suspicious,
        severity,
        pos: directive.comment.pos,
        end: directive.end,
        message: format!("unused `// {}` directive", directive.keyword),
        hint: None,
        unnecessary: true,
        fix: Some(LintFix::new(
            "remove unused disable directive",
            FixKind::SafeFix,
            vec![delete_comment_edit(ctx, directive.comment, directive.end)],
        )),
    }
}

fn format_directive(keyword: &str, rules: &[&str], description: Option<&str>) -> String {
    let mut out = format!("// {keyword} {}", rules.join(", "));
    if let Some(desc) = description.filter(|d| !d.is_empty()) {
        out.push_str(" -- ");
        out.push_str(desc);
    }
    out
}

fn delete_comment_edit(ctx: &AstLintContext<'_>, comment: &Comment, end: Pos) -> LintEdit {
    let line = comment.pos.line;
    if comment.own_line {
        let line_idx = usize::try_from(line - 1).unwrap_or(0);
        if line_idx + 1 < ctx.line_index.line_count() {
            return LintEdit::delete(
                Pos { line, column: 1 },
                Pos {
                    line: line + 1,
                    column: 1,
                },
            );
        }
        if line > 1 {
            let prev_end = ctx.line_end(line - 1);
            return LintEdit::delete(prev_end, end);
        }
        return LintEdit::delete(Pos { line, column: 1 }, end);
    }

    let comment_offset = ctx.line_index.pos_to_offset(ctx.text, comment.pos);
    let line_start = ctx
        .line_index
        .pos_to_offset(ctx.text, Pos { line, column: 1 });
    let prefix = &ctx.text[line_start..comment_offset];
    let trim_start = prefix.trim_end_matches([' ', '\t']).len();
    let delete_start = ctx
        .line_index
        .offset_to_pos(ctx.text, line_start + trim_start);
    LintEdit::delete(delete_start, end)
}

fn parse_directives<'a>(ctx: &AstLintContext<'a>) -> Vec<Directive<'a>> {
    let mut out = Vec::new();
    for comment in ctx.comments {
        if comment.kind != CommentKind::Line || !ctx.is_user_pos(comment.pos) {
            continue;
        }
        if let Some(directive) = parse_comment_directive(comment) {
            out.push(directive);
        }
    }
    out
}

const DIRECTIVE_KEYWORDS: [(&str, i32); 4] = [
    ("nox-ignore-next-line", 1),
    ("nox-ignore", 0),
    ("narra-ignore-next-line", 1),
    ("narra-ignore", 0),
];

fn match_directive_keyword(trimmed: &str) -> Option<(&'static str, i32)> {
    for &(keyword, line_offset) in &DIRECTIVE_KEYWORDS {
        if let Some(after) = trimmed.strip_prefix(keyword)
            && (after.is_empty() || after.starts_with(char::is_whitespace))
        {
            return Some((keyword, line_offset));
        }
    }
    None
}

fn parse_comment_directive(comment: &Comment) -> Option<Directive<'_>> {
    // Line comments lexed on CRLF lines retain trailing `\r`; trim so fixes preserve `\r\n`
    let raw = comment.text.trim_end_matches('\r');
    let cr_count = i32::try_from(comment.text.len() - raw.len()).unwrap_or(0);
    let end = Pos {
        line: comment.end.line,
        column: (comment.end.column - cr_count).max(comment.pos.column),
    };
    let body = raw.strip_prefix("//")?;
    let trimmed = body.trim_start();
    let ws_before = body.len() - trimmed.len();
    let body_offset = 2 + ws_before;

    let (keyword, line_offset) = match_directive_keyword(trimmed)?;
    let target_line = comment.pos.line + line_offset;

    let keyword_end_off = body_offset + keyword.len();
    let keyword_end = Pos {
        line: comment.pos.line,
        column: comment.pos.column
            + i32::try_from(raw[..keyword_end_off].chars().count()).unwrap_or(0),
    };

    let rest = &raw[keyword_end_off..];
    let (rules_part, description) = split_description(rest);
    let mut rules = Vec::new();
    let mut start: Option<usize> = None;

    for (idx, ch) in rules_part.char_indices() {
        let is_sep = ch == ',' || ch.is_whitespace();
        if is_sep {
            if let Some(token_start) = start.take() {
                push_rule_token(
                    comment,
                    raw,
                    keyword_end_off + token_start,
                    keyword_end_off + idx,
                    &mut rules,
                );
            }
        } else if start.is_none() {
            start = Some(idx);
        }
    }
    if let Some(token_start) = start {
        push_rule_token(
            comment,
            raw,
            keyword_end_off + token_start,
            keyword_end_off + rules_part.len(),
            &mut rules,
        );
    }

    Some(Directive {
        comment,
        end,
        keyword,
        keyword_end,
        target_line,
        rules,
        description,
        unlimited_used: false,
    })
}

fn push_rule_token(
    comment: &Comment,
    raw: &str,
    start_off: usize,
    end_off: usize,
    out: &mut Vec<DirectiveRule>,
) {
    let col_start =
        comment.pos.column + i32::try_from(raw[..start_off].chars().count()).unwrap_or(0);
    let col_end = col_start + i32::try_from(raw[start_off..end_off].chars().count()).unwrap_or(1);
    out.push(DirectiveRule {
        name: SmolStr::new(&raw[start_off..end_off]),
        pos: Pos {
            line: comment.pos.line,
            column: col_start,
        },
        end: Pos {
            line: comment.pos.line,
            column: col_end,
        },
        used: false,
    });
}

fn split_description(rest: &str) -> (&str, Option<String>) {
    let trimmed = rest.trim_start();
    if let Some(desc) = trimmed.strip_prefix("--") {
        let ws = rest.len() - trimmed.len();
        return (&rest[..ws], Some(desc.trim().to_owned()));
    }
    let bytes = rest.as_bytes();
    for idx in 1..bytes.len().saturating_sub(1) {
        if bytes[idx - 1].is_ascii_whitespace()
            && bytes[idx] == b'-'
            && bytes[idx + 1] == b'-'
            && (idx + 2 == bytes.len() || bytes[idx + 2].is_ascii_whitespace())
        {
            return (&rest[..idx], Some(rest[idx + 2..].trim().to_owned()));
        }
    }
    (rest, None)
}

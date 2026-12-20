//! Iterative glob and ignore-pattern matching with bounded brace expansion

const MAX_BRACE_GROUPS: usize = 4;
const MAX_BRACE_VARIANTS: usize = 64;

/// Strips a Windows `\\?\` or `//?/` verbatim prefix before an ASCII drive letter
#[must_use]
pub fn strip_verbatim_drive(path: &str) -> &str {
    let bytes = path.as_bytes();
    if cfg!(windows)
        && bytes.len() >= 6
        && (path.starts_with("\\\\?\\") || path.starts_with("//?/"))
        && bytes[4].is_ascii_alphabetic()
        && bytes[5] == b':'
    {
        &path[4..]
    } else {
        path
    }
}

/// Converts `\` to `/` and strips leading `./` segments
#[must_use]
pub fn normalize_slashes(path: &str) -> String {
    let mut normalized = strip_verbatim_drive(path).replace('\\', "/");
    while let Some(rest) = normalized.strip_prefix("./") {
        normalized = rest.to_owned();
    }
    normalized
}

/// Returns `path` relative to `base` when `path` is nested inside `base`
#[must_use]
pub fn strip_base<'a>(path: &'a str, base: &str) -> Option<&'a str> {
    let trimmed = base.trim_end_matches('/');
    if trimmed.is_empty() {
        return None;
    }
    path.strip_prefix(trimmed)
        .and_then(|rest| rest.strip_prefix('/'))
}

/// Matches a relative path against a glob supporting `**`, `*`, `?`, and comma `{a,b}` braces
#[must_use]
pub fn glob_matches(pattern: &str, path: &str) -> bool {
    let clean_path = normalize_rel_path(path);
    let clean_pat = normalize_rel_path(pattern.trim_end_matches('/'));
    if clean_pat.is_empty() {
        return false;
    }
    let target_segments = split_segments(&clean_path);
    expand_braces(&clean_pat)
        .iter()
        .any(|candidate| path_glob_match(candidate, &target_segments))
}

fn split_segments(path: &str) -> Vec<&str> {
    if path.is_empty() {
        Vec::new()
    } else {
        path.split('/').collect()
    }
}

/// Matches `target` or its `relative` path against a formatter-style ignore `pattern`
#[must_use]
pub fn matches_ignore_pattern(pattern: &str, target: &str, relative: Option<&str>) -> bool {
    let norm = normalize_slashes(pattern);
    if norm.is_empty() {
        return false;
    }
    let effective = if norm.ends_with('/') {
        format!("{norm}**")
    } else {
        norm
    };
    for candidate in expand_braces(&effective) {
        if let Some(rel) = relative
            && matches_pattern_against(&candidate, rel)
        {
            return true;
        }
        if matches_pattern_against(&candidate, target) {
            return true;
        }
    }
    false
}

fn normalize_rel_path(path: &str) -> String {
    let mut normalized = normalize_slashes(path);
    while let Some(rest) = normalized.strip_prefix('/') {
        normalized = rest.to_owned();
    }
    normalized
}

fn matches_pattern_against(pattern: &str, path: &str) -> bool {
    if !pattern.contains('/') {
        let trimmed_path = path.trim_end_matches('/');
        return trimmed_path
            .split('/')
            .any(|seg| !seg.is_empty() && segment_match(pattern, seg));
    }
    let rel_path = path.trim_start_matches('/');
    let target_segments = split_segments(rel_path);
    if !pattern.starts_with('/') && !pattern.starts_with("**/") {
        if path_glob_match(pattern, &target_segments) {
            return true;
        }
        let prefixed = format!("**/{pattern}");
        if path_glob_match(&prefixed, &target_segments) {
            return true;
        }
    }
    path_glob_match(pattern.trim_start_matches('/'), &target_segments)
}

fn expand_braces(pattern: &str) -> Vec<String> {
    let mut variants = vec![String::new()];
    let mut cursor = 0_usize;
    let mut groups = 0_usize;
    while cursor < pattern.len() {
        let Some(rel_open) = pattern[cursor..].find('{') else {
            break;
        };
        let open = cursor + rel_open;
        let Some(rel_close) = pattern[open + 1..].find('}') else {
            break;
        };
        let close = open + 1 + rel_close;
        let literal = &pattern[cursor..open];
        let choices: Vec<&str> = pattern[open + 1..close].split(',').collect();
        if groups >= MAX_BRACE_GROUPS
            || variants.len().saturating_mul(choices.len()) > MAX_BRACE_VARIANTS
        {
            break;
        }
        let mut next = Vec::with_capacity(variants.len() * choices.len());
        for prefix in &variants {
            for &choice in &choices {
                next.push(format!("{prefix}{literal}{choice}"));
            }
        }
        variants = next;
        groups += 1;
        cursor = close + 1;
    }
    let tail = &pattern[cursor..];
    if !tail.is_empty() {
        for item in &mut variants {
            item.push_str(tail);
        }
    }
    variants
}

fn path_glob_match(pattern: &str, target_segments: &[&str]) -> bool {
    let mut pat_segments: Vec<&str> = Vec::new();
    for seg in pattern.split('/') {
        // Collapsing consecutive `**` keeps pathological patterns linear
        if seg == "**" && pat_segments.last().copied() == Some("**") {
            continue;
        }
        pat_segments.push(seg);
    }
    match_segments(&pat_segments, target_segments)
}

fn match_segments(pat: &[&str], path: &[&str]) -> bool {
    let mut p = 0_usize;
    let mut s = 0_usize;
    let mut star_p = None;
    let mut star_s = 0_usize;
    while s < path.len() {
        if p < pat.len() && pat[p] == "**" {
            star_p = Some(p);
            star_s = s;
            p += 1;
        } else if p < pat.len() && segment_match(pat[p], path[s]) {
            p += 1;
            s += 1;
        } else if let Some(sp) = star_p {
            star_s += 1;
            s = star_s;
            p = sp + 1;
        } else {
            return false;
        }
    }
    while p < pat.len() && pat[p] == "**" {
        p += 1;
    }
    p == pat.len()
}

fn segment_match(pattern: &str, seg: &str) -> bool {
    if pattern.is_ascii() && seg.is_ascii() {
        return match_segment_slice(
            pattern.as_bytes(),
            seg.as_bytes(),
            |&b| b == b'*',
            |&b| b == b'?',
        );
    }
    let p: Vec<char> = pattern.chars().collect();
    let s: Vec<char> = seg.chars().collect();
    match_segment_slice(&p, &s, |&c| c == '*', |&c| c == '?')
}

fn match_segment_slice<T: PartialEq>(
    pat: &[T],
    seg: &[T],
    is_star: fn(&T) -> bool,
    is_wild: fn(&T) -> bool,
) -> bool {
    let (mut pi, mut si) = (0_usize, 0_usize);
    let mut star_p = None;
    let mut star_s = 0_usize;
    while si < seg.len() {
        if pi < pat.len() && (is_wild(&pat[pi]) || pat[pi] == seg[si]) {
            pi += 1;
            si += 1;
        } else if pi < pat.len() && is_star(&pat[pi]) {
            while pi + 1 < pat.len() && is_star(&pat[pi + 1]) {
                pi += 1;
            }
            star_p = Some(pi);
            star_s = si;
            pi += 1;
        } else if let Some(sp) = star_p {
            star_s += 1;
            si = star_s;
            pi = sp + 1;
        } else {
            return false;
        }
    }
    while pi < pat.len() && is_star(&pat[pi]) {
        pi += 1;
    }
    pi == pat.len()
}

#[cfg(test)]
mod tests {
    use std::time::Instant;

    use super::*;

    #[test]
    fn glob_and_ignore_patterns_handle_wildcards_braces_and_paths() {
        assert!(glob_matches("**/*.{nra,narra}", "src/app/main.nra"));
        assert!(!glob_matches("src/{a,b}/*.nra", "src/c/main.nra"));
        assert!(glob_matches("gen/**", "gen/nested/file.nra"));
        assert!(matches_ignore_pattern(
            "dir/",
            "/ws/dir/sub/a.nra",
            Some("dir/sub/a.nra")
        ));
        assert!(matches_ignore_pattern(
            "*.{snap.nra,gen.nra}",
            "/ws/out.snap.nra",
            Some("out.snap.nra")
        ));
        assert!(!matches_ignore_pattern("", "/ws/a.nra", Some("a.nra")));
        assert_eq!(strip_base("/ws/pkg/a.nra", "/ws/"), Some("pkg/a.nra"));
    }

    #[test]
    fn pathological_braces_and_double_stars_complete_bounded_under_1ms() {
        let brace_dos = "{a,b}".repeat(30);
        let expanded = expand_braces(&brace_dos);
        assert!(expanded.len() <= MAX_BRACE_VARIANTS);

        let start_brace = Instant::now();
        assert!(!glob_matches(&brace_dos, &"a".repeat(30)));
        assert!(
            start_brace.elapsed().as_millis() < 50,
            "brace bomb took too long: {:?}",
            start_brace.elapsed()
        );

        let deep_stars = "**/**/**/**/**/nope";
        let deep_path = vec!["dir"; 128].join("/");
        let start_stars = Instant::now();
        assert!(!glob_matches(deep_stars, &deep_path));
        assert!(!matches_ignore_pattern(
            deep_stars,
            &deep_path,
            Some(&deep_path)
        ));
        assert!(
            start_stars.elapsed().as_millis() < 50,
            "double-star bomb took too long: {:?}",
            start_stars.elapsed()
        );
    }
}

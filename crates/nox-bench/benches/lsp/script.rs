use serde_json::Value;

/// A scripted bench session, parsed from `sessions/*.txt`
pub(crate) struct Script {
    pub(crate) root_variable: String,
    pub(crate) checks: Vec<String>,
    pub(crate) options: Option<Value>,
    pub(crate) steps: Vec<Step>,
}

pub(crate) struct Step {
    pub(crate) label: String,
    pub(crate) repeat: usize,
    pub(crate) actions: Vec<Action>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Position {
    pub(crate) line: u32,
    pub(crate) character: u32,
}

pub(crate) enum Action {
    Start,
    Open(String),
    Change {
        file: String,
        position: Position,
        text: String,
    },
    Diagnostics(String),
    Request {
        method: Method,
        file: String,
        position: Option<Position>,
        count: usize,
    },
}

#[derive(Clone, Copy)]
pub(crate) enum Method {
    Definition,
    Hover,
    References,
    Symbols,
    Formatting,
}

impl Method {
    fn parse(word: &str) -> Option<Self> {
        Some(match word {
            "definition" => Self::Definition,
            "hover" => Self::Hover,
            "references" => Self::References,
            "symbols" => Self::Symbols,
            "formatting" => Self::Formatting,
            _ => return None,
        })
    }

    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::Definition => "textDocument/definition",
            Self::Hover => "textDocument/hover",
            Self::References => "textDocument/references",
            Self::Symbols => "textDocument/documentSymbol",
            Self::Formatting => "textDocument/formatting",
        }
    }
}

impl Script {
    pub(crate) fn parse(text: &str) -> Result<Self, String> {
        let mut script = Self {
            root_variable: String::new(),
            checks: Vec::new(),
            options: None,
            steps: Vec::new(),
        };
        for (index, line) in text.lines().enumerate() {
            let line = line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            script
                .parse_line(line)
                .map_err(|message| format!("line {}: {message}", index + 1))?;
        }
        if script.root_variable.is_empty() {
            return Err("no `root` line".to_owned());
        }
        if !matches!(
            script.steps.first().and_then(|step| step.actions.first()),
            Some(Action::Start)
        ) {
            return Err("the first step must begin with `start`".to_owned());
        }
        Ok(script)
    }

    fn parse_line(&mut self, line: &str) -> Result<(), String> {
        if let Some(variable) = line.strip_prefix("root ") {
            variable.trim().clone_into(&mut self.root_variable);
        } else if let Some(directory) = line.strip_prefix("check ") {
            self.checks.push(directory.trim().to_owned());
        } else if let Some(options) = line.strip_prefix("options ") {
            self.options = Some(serde_json::from_str(options).map_err(|error| error.to_string())?);
        } else {
            let (head, body) = line.split_once(':').ok_or("expected `label: actions`")?;
            let (label, repeat) = match head.rsplit_once(' ') {
                Some((label, count)) if count.starts_with('x') => (
                    label,
                    count[1..]
                        .parse()
                        .map_err(|_| format!("bad repeat count `{count}`"))?,
                ),
                _ => (head, 1),
            };
            let actions = split_actions(body)?
                .iter()
                .map(|words| parse_action(words))
                .collect::<Result<_, _>>()?;
            self.steps.push(Step {
                label: label.trim().to_owned(),
                repeat,
                actions,
            });
        }
        Ok(())
    }
}

fn parse_action(words: &[String]) -> Result<Action, String> {
    let (count, words) = match words {
        [burst, count, rest @ ..] if burst == "burst" => (
            count
                .parse()
                .map_err(|_| format!("bad burst count `{count}`"))?,
            rest,
        ),
        _ => (1, words),
    };
    Ok(match words {
        [start] if start == "start" => Action::Start,
        [open, file] if open == "open" => Action::Open(file.clone()),
        [diagnostics, file] if diagnostics == "diagnostics" => Action::Diagnostics(file.clone()),
        [change, file, position, text] if change == "change" => Action::Change {
            file: file.clone(),
            position: parse_position(position)?,
            text: text.clone(),
        },
        [method, file, rest @ ..] if rest.len() <= 1 => Action::Request {
            method: Method::parse(method).ok_or_else(|| format!("unknown action `{method}`"))?,
            file: file.clone(),
            position: rest
                .first()
                .map(|position| parse_position(position))
                .transpose()?,
            count,
        },
        _ => return Err(format!("cannot read action `{}`", words.join(" "))),
    })
}

fn parse_position(text: &str) -> Result<Position, String> {
    let parsed = text.split_once(':').and_then(|(line, character)| {
        Some(Position {
            line: line.parse().ok()?,
            character: character.parse().ok()?,
        })
    });
    parsed.ok_or_else(|| format!("expected `line:character`, got `{text}`"))
}

/// Actions split on `;`, their words on whitespace, with `"..."` read as one JSON string word
fn split_actions(text: &str) -> Result<Vec<Vec<String>>, String> {
    let mut actions = Vec::new();
    let mut words = Vec::new();
    let mut rest = text.trim_start();
    while let Some(first) = rest.chars().next() {
        if first == '"' {
            let mut strings = serde_json::Deserializer::from_str(rest).into_iter::<String>();
            let string = strings
                .next()
                .ok_or("unterminated string")?
                .map_err(|error| error.to_string())?;
            rest = &rest[strings.byte_offset()..];
            words.push(string);
        } else if first == ';' {
            actions.push(std::mem::take(&mut words));
            rest = &rest[1..];
        } else {
            let end = rest.find(|character: char| character.is_whitespace() || character == ';');
            let (word, tail) = rest.split_at(end.unwrap_or(rest.len()));
            words.push(word.to_owned());
            rest = tail;
        }
        rest = rest.trim_start();
    }
    actions.push(words);
    Ok(actions)
}

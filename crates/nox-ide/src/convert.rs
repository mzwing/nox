use lsp_types::{Position, Range};
use nox_syntax::ast::Pos;
use nox_syntax::line_index::{LineIndex, PositionEncoding};

#[must_use]
pub(crate) fn to_lsp_position(
    index: &LineIndex,
    text: &str,
    pos: Pos,
    encoding: PositionEncoding,
) -> Position {
    let (line, character) = index.pos_to_lsp(text, pos, encoding);
    Position { line, character }
}

#[must_use]
pub(crate) fn to_lsp_range(
    index: &LineIndex,
    text: &str,
    start: Pos,
    end: Pos,
    encoding: PositionEncoding,
) -> Range {
    Range {
        start: to_lsp_position(index, text, start, encoding),
        end: to_lsp_position(index, text, end, encoding),
    }
}

#[must_use]
pub(crate) fn from_lsp_position(
    index: &LineIndex,
    text: &str,
    position: Position,
    encoding: PositionEncoding,
) -> Pos {
    index.lsp_to_pos(text, position.line, position.character, encoding)
}

//! `derives Shape` code generation and refinement formatting (`check/deriveshape.nra` +
//! `tools/querysignature.nra` refinement helpers)

use std::sync::Arc;

use nox_syntax::arena::{AstArena, ExprId, PatId};
use nox_syntax::ast::{
    Decl, DistinctDecl, EnumDecl, Expr, FieldDecl, Pattern, Pos, StructDecl, TypeExpr, VariantDecl,
};
use nox_syntax::lexer::{Token, TokenKind};
use nox_syntax::parser::{self, Diagnostic, Parsed};
use smol_str::SmolStr;

const TO_VALUE_PREFIX: &str = "__shapeToValue_";
const FROM_VALUE_PREFIX: &str = "__shapeFromValue_";

/// The name under which generated code sees the `Shape` trait of `std/shape`
pub const HIDDEN_SHAPE: &str = "__Shape";

/// The unwrap function of a distinct type under a name independent of its base type
pub const HIDDEN_UNWRAP: &str = "__unwrap";

const HIDDEN_PREFIXES: [&str; 3] = ["__Shape", "__shape", "__Value"];
const VALUE_KINDS: [&str; 7] = ["Null", "Bool", "Int", "Float", "Text", "List", "Record"];

/// Returns the generated helper function name (`__shapeToValue_<T>` or `__shapeFromValue_<T>`)
#[must_use]
pub fn shape_function_name(function_name: &str, type_name: &str) -> String {
    if function_name == "toValue" {
        format!("{TO_VALUE_PREFIX}{type_name}")
    } else {
        format!("{FROM_VALUE_PREFIX}{type_name}")
    }
}

/// Whether `function_name` is a generated `Shape.toValue` helper
#[must_use]
pub fn is_shape_to_value_name(function_name: &str) -> bool {
    function_name.starts_with(TO_VALUE_PREFIX)
}

/// Extracts the derived type name from a generated `Shape` helper name, or `""` if unrelated
#[must_use]
pub fn derived_shape_type(function_name: &str) -> &str {
    function_name
        .strip_prefix(TO_VALUE_PREFIX)
        .or_else(|| function_name.strip_prefix(FROM_VALUE_PREFIX))
        .unwrap_or("")
}

/// Whether `type_expr` is an unqualified `Shape` derive entry
#[must_use]
pub fn is_shape_derive(type_expr: &TypeExpr) -> bool {
    type_expr.name == "Shape" && type_expr.arguments.is_empty() && !type_expr.is_tuple
}

fn derives_shape(derived: &[TypeExpr]) -> bool {
    derived.iter().any(is_shape_derive)
}

/// Appends generated `Shape` encoder/decoder functions for types deriving `Shape`
///
/// # Errors
///
/// Returns `E0203` if user code references a hidden generated name (`__Shape*`, `__shape*`,
/// `__Value`), or `E0213` if the generated helper code fails to parse
pub fn add_shape_derives(parsed: Parsed, source: &str) -> Result<Parsed, Diagnostic> {
    use std::fmt::Write as _;

    let mut builder = String::new();
    let mut found = false;
    let mut derive_pos = Pos { line: 1, column: 1 };
    let mut type_names: Vec<SmolStr> = Vec::new();
    let arena = &parsed.file.arena;
    for declaration in parsed.file.declarations.iter() {
        match declaration {
            Decl::Struct(struct_decl) => {
                if derives_shape(&struct_decl.derived) {
                    append_struct_derive(arena, &mut builder, &mut type_names, struct_decl);
                    if !found {
                        derive_pos = struct_decl.pos;
                        found = true;
                    }
                }
            }
            Decl::Enum(enum_decl) => {
                if derives_shape(&enum_decl.derived) {
                    append_enum_derive(arena, &mut builder, &mut type_names, enum_decl);
                    if !found {
                        derive_pos = enum_decl.pos;
                        found = true;
                    }
                }
            }
            Decl::Distinct(distinct_decl) if derives_shape(&distinct_decl.derived) => {
                append_distinct_derive(arena, &mut builder, &mut type_names, distinct_decl);
                if !found {
                    derive_pos = distinct_decl.pos;
                    found = true;
                }
            }
            _ => {}
        }
    }
    if !found {
        return Ok(parsed);
    }
    // The generated names are written into this file, so user code must not reach them
    if let Some(diagnostic) = find_hidden_shape_name(&parsed.tokens) {
        return Err(diagnostic);
    }
    write_helpers(&mut builder);

    // Start the text after the file's last line, then the hidden imports
    let mut text = "\n".repeat(count_lines(source));
    writeln!(
        text,
        "import {{ Shape as {HIDDEN_SHAPE}, Value as __Value }} from \"std/shape\""
    )
    .expect("writing to String");
    text.push_str("import * as __ShapeText from \"std/string\"\n");
    text.push_str(&builder);
    let mut file = Arc::unwrap_or_clone(parsed.file);
    let next_id = parser::parse_into_file(&mut file, parsed.next_id, &text, &type_names).map_err(
        |diagnostic| Diagnostic {
            code: "E0213",
            pos: derive_pos,
            message: format!(
                "derives Shape wrote code that does not parse: {}",
                diagnostic.message
            ),
            fixes: Vec::new(),
        },
    )?;
    Ok(Parsed {
        file: Arc::new(file),
        next_id,
        tokens: parsed.tokens,
    })
}

fn append_struct_derive(
    arena: &AstArena,
    builder: &mut String,
    type_names: &mut Vec<SmolStr>,
    struct_decl: &StructDecl,
) {
    type_names.push(struct_decl.name.clone());
    for field in &struct_decl.fields {
        collect_type_names(type_names, &field.ty);
    }
    let header = TypeHeader {
        name: &struct_decl.name,
        parameters: &struct_decl.type_parameters,
    };
    write_struct_to_value(arena, builder, &header, &struct_decl.fields);
    write_struct_from_value(builder, &header, &struct_decl.fields);
}

fn append_enum_derive(
    arena: &AstArena,
    builder: &mut String,
    type_names: &mut Vec<SmolStr>,
    enum_decl: &EnumDecl,
) {
    type_names.push(enum_decl.name.clone());
    for variant in &enum_decl.variants {
        for field in &variant.fields {
            collect_type_names(type_names, &field.ty);
        }
    }
    let header = TypeHeader {
        name: &enum_decl.name,
        parameters: &enum_decl.type_parameters,
    };
    write_enum_to_value(arena, builder, &header, &enum_decl.variants);
    write_enum_from_value(builder, &header, &enum_decl.variants);
}

fn append_distinct_derive(
    arena: &AstArena,
    builder: &mut String,
    type_names: &mut Vec<SmolStr>,
    distinct_decl: &DistinctDecl,
) {
    type_names.push(distinct_decl.name.clone());
    collect_type_names(type_names, &distinct_decl.base);
    write_distinct_to_value(builder, &distinct_decl.name);
    write_distinct_from_value(arena, builder, distinct_decl);
}

fn collect_type_names(names: &mut Vec<SmolStr>, type_expr: &TypeExpr) {
    // Generated text is parsed on its own, so lowercase names need to be listed as known types
    if !type_expr.is_func && !type_expr.is_tuple {
        names.push(type_expr.name.clone());
    }
    for argument in &type_expr.arguments {
        collect_type_names(names, argument);
    }
}

fn is_hidden_shape_name(name: &str) -> bool {
    name.starts_with("__Shape") || name.starts_with("__shape") || name == "__Value"
}

fn find_hidden_shape_name(tokens: &[Token]) -> Option<Diagnostic> {
    for token in tokens {
        if token.kind == TokenKind::TokIdent && is_hidden_shape_name(&token.text) {
            return Some(hidden_name_diagnostic(
                token.line,
                token.column,
                &token.text,
            ));
        }
        if token.kind == TokenKind::TokTemplate {
            for prefix in HIDDEN_PREFIXES {
                if token.text.contains(prefix) {
                    return Some(hidden_name_diagnostic(token.line, token.column, prefix));
                }
            }
        }
    }
    None
}

fn hidden_name_diagnostic(line: i32, column: i32, name: &str) -> Diagnostic {
    Diagnostic {
        code: "E0203",
        pos: Pos { line, column },
        message: format!("unknown name {name:?}"),
        fixes: Vec::new(),
    }
}

fn count_lines(source: &str) -> usize {
    1 + source.bytes().filter(|&byte| byte == b'\n').count()
}

struct TypeHeader<'a> {
    name: &'a str,
    parameters: &'a [SmolStr],
}

fn type_text(header: &TypeHeader<'_>) -> String {
    if header.parameters.is_empty() {
        header.name.to_owned()
    } else {
        format!("{}<{}>", header.name, join_smol(header.parameters, ", "))
    }
}

fn bounds_text(header: &TypeHeader<'_>) -> String {
    if header.parameters.is_empty() {
        return String::new();
    }
    let parts: Vec<String> = header
        .parameters
        .iter()
        .map(|param| format!("{param}: {HIDDEN_SHAPE}"))
        .collect();
    format!("<{}>", parts.join(", "))
}

fn join_smol(items: &[SmolStr], sep: &str) -> String {
    items
        .iter()
        .map(SmolStr::as_str)
        .collect::<Vec<_>>()
        .join(sep)
}

fn field_type_text(type_expr: &TypeExpr) -> String {
    // Functions don't implement Shape; emit int so the skipped body stays valid syntax
    if has_function(type_expr) {
        return "int".to_owned();
    }
    if type_expr.arguments.is_empty() && !type_expr.is_tuple {
        return type_expr.name.to_string();
    }
    let parts: Vec<String> = type_expr.arguments.iter().map(field_type_text).collect();
    if type_expr.is_tuple {
        format!("#[{}]", parts.join(", "))
    } else {
        format!("{}<{}>", type_expr.name, parts.join(", "))
    }
}

fn has_function(type_expr: &TypeExpr) -> bool {
    type_expr.is_func || type_expr.arguments.iter().any(has_function)
}

fn is_option_type(type_expr: &TypeExpr) -> bool {
    type_expr.name == "Option" && type_expr.arguments.len() == 1
}

fn is_required(field: &FieldDecl) -> bool {
    field.default.is_none() && !is_option_type(&field.ty)
}

fn write_line(builder: &mut String, depth: usize, text: &str) {
    for _ in 0..depth {
        builder.push_str("  ");
    }
    builder.push_str(text);
    builder.push('\n');
}

fn is_none_expression(arena: &AstArena, expression: ExprId) -> bool {
    match &arena[expression] {
        Expr::Ident { name, .. } => name == "None",
        Expr::CallExpr { data, .. } => {
            matches!(&arena[data.callee], Expr::Ident { name, .. } if name == "None")
                && data.arguments.is_empty()
        }
        _ => false,
    }
}

fn keeps_none(arena: &AstArena, field: &FieldDecl) -> bool {
    // A missing entry decodes as the default, so a non-None default needs an explicit Null
    field
        .default
        .is_some_and(|expr| !is_none_expression(arena, expr))
}

fn write_encode_field(
    arena: &AstArena,
    builder: &mut String,
    depth: usize,
    field: &FieldDecl,
    read: &str,
) {
    if is_option_type(&field.ty) && !keeps_none(arena, field) {
        write_line(
            builder,
            depth,
            &format!("if ({read} is Some(__present)) {{"),
        );
        write_line(
            builder,
            depth + 1,
            &format!(
                "__fields[\"{}\"] = {HIDDEN_SHAPE}.toValue(__present)",
                field.name
            ),
        );
        write_line(builder, depth, "}");
        return;
    }
    write_line(
        builder,
        depth,
        &format!(
            "__fields[\"{}\"] = {HIDDEN_SHAPE}.toValue({read})",
            field.name
        ),
    );
}

fn write_decode_required(builder: &mut String, depth: usize, field: &FieldDecl, index: usize) {
    write_line(
        builder,
        depth,
        &format!("const __entry{index} = __fields[\"{}\"]", field.name),
    );
    write_line(builder, depth, &format!("if (__entry{index} is None) {{"));
    write_line(
        builder,
        depth + 1,
        &format!("return Err(\".{}: missing field\")", field.name),
    );
    write_line(builder, depth, "}");
    write_line(
        builder,
        depth,
        &format!(
            "const __field{index} = {HIDDEN_SHAPE}.fromValue<{}>(__entry{index}.value)",
            field_type_text(&field.ty)
        ),
    );
    write_decode_error(builder, depth, &format!("__field{index}"), &field.name);
}

fn write_decode_optional(
    builder: &mut String,
    depth: usize,
    field: &FieldDecl,
    index: usize,
    target: &str,
) {
    write_line(
        builder,
        depth,
        &format!(
            "if (__fields[\"{}\"] is Some(__entry{index})) {{",
            field.name
        ),
    );
    write_line(
        builder,
        depth + 1,
        &format!(
            "const __decoded{index} = {HIDDEN_SHAPE}.fromValue<{}>(__entry{index})",
            field_type_text(&field.ty)
        ),
    );
    write_decode_error(
        builder,
        depth + 1,
        &format!("__decoded{index}"),
        &field.name,
    );
    write_line(
        builder,
        depth + 1,
        &format!("{target} = __decoded{index}.value"),
    );
    write_line(builder, depth, "}");
}

fn write_decode_error(builder: &mut String, depth: usize, local: &str, field_name: &str) {
    write_line(
        builder,
        depth,
        &format!("if ({local} is Err(__message)) {{"),
    );
    write_line(
        builder,
        depth + 1,
        &format!("return Err(__shapePath(\".{field_name}\", __message))"),
    );
    write_line(builder, depth, "}");
}

fn write_struct_to_value(
    arena: &AstArena,
    builder: &mut String,
    header: &TypeHeader<'_>,
    fields: &[FieldDecl],
) {
    let name = shape_function_name("toValue", header.name);
    builder.push('\n');
    write_line(
        builder,
        0,
        &format!(
            "function {name}{}(__value: {}): __Value from __value uses alloc {{",
            bounds_text(header),
            type_text(header)
        ),
    );
    let keyword = if fields.is_empty() { "const" } else { "let" };
    write_line(
        builder,
        1,
        &format!("{keyword} __fields: Map<string, __Value> = Map {{}}"),
    );
    for field in fields {
        write_encode_field(arena, builder, 1, field, &format!("__value.{}", field.name));
    }
    write_line(builder, 1, "return __Value.Record(__fields)");
    write_line(builder, 0, "}");
}

fn write_distinct_to_value(builder: &mut String, type_name: &str) {
    let name = shape_function_name("toValue", type_name);
    builder.push('\n');
    write_line(
        builder,
        0,
        &format!("function {name}(__value: {type_name}): __Value from __value uses alloc {{"),
    );
    write_line(
        builder,
        1,
        &format!("return {HIDDEN_SHAPE}.toValue({type_name}.{HIDDEN_UNWRAP}(__value))"),
    );
    write_line(builder, 0, "}");
}

fn write_distinct_from_value(arena: &AstArena, builder: &mut String, distinct_decl: &DistinctDecl) {
    let type_name = &distinct_decl.name;
    let name = shape_function_name("fromValue", type_name);
    builder.push('\n');
    write_line(
        builder,
        0,
        &format!(
            "function {name}(__value: __Value): Result<{type_name}, string> from __value uses alloc {{"
        ),
    );
    write_line(
        builder,
        1,
        &format!(
            "const __base = {HIDDEN_SHAPE}.fromValue<{}>(__value)",
            field_type_text(&distinct_decl.base)
        ),
    );
    write_line(builder, 1, "if (__base is Err(__message)) {");
    write_line(builder, 2, "return Err(__message)");
    write_line(builder, 1, "}");
    if distinct_decl.refinement.is_empty() {
        write_line(
            builder,
            1,
            &format!("return Ok({type_name}.from(__base.value))"),
        );
        write_line(builder, 0, "}");
        return;
    }
    // A refined type goes through check; a value that fails is a decode error (D116)
    let items = escape_template_text(&write_refinement_items(arena, &distinct_decl.refinement));
    write_line(
        builder,
        1,
        &format!("if ({type_name}.check(__base.value) is Some(__checked)) {{"),
    );
    write_line(builder, 2, "return Ok(__checked)");
    write_line(builder, 1, "}");
    write_line(
        builder,
        1,
        &format!(
            "return Err(`${{Show.show(__base.value)}} does not satisfy {type_name} ({items})`)"
        ),
    );
    write_line(builder, 0, "}");
}

fn escape_template_text(text: &str) -> String {
    let mut builder = String::with_capacity(text.len());
    for character in text.chars() {
        if matches!(character, '`' | '$' | '\\') {
            builder.push('\\');
        }
        builder.push(character);
    }
    builder
}

fn write_struct_from_value(builder: &mut String, header: &TypeHeader<'_>, fields: &[FieldDecl]) {
    let name = shape_function_name("fromValue", header.name);
    let ty = type_text(header);
    builder.push('\n');
    write_line(
        builder,
        0,
        &format!(
            "function {name}{}(__value: __Value): Result<{ty}, string> from __value uses alloc {{",
            bounds_text(header)
        ),
    );
    if fields.is_empty() {
        write_line(builder, 1, "if (__value is __Value.Record(_)) {");
    } else {
        write_line(builder, 1, "if (__value is __Value.Record(__fields)) {");
    }

    let mut parts = Vec::new();
    let mut optional = false;
    for (index, field) in fields.iter().enumerate() {
        if is_required(field) {
            write_decode_required(builder, 2, field, index);
            parts.push(format!("{}: __field{index}.value", field.name));
        } else {
            optional = true;
            if field.default.is_none() {
                parts.push(format!("{}: None", field.name));
            }
        }
    }
    let binding = if optional { "let" } else { "const" };
    write_line(
        builder,
        2,
        &format!("{binding} __result = {ty} {{ {} }}", parts.join(", ")),
    );
    for (index, field) in fields.iter().enumerate() {
        if !is_required(field) {
            write_decode_optional(
                builder,
                2,
                field,
                index,
                &format!("__result.{}", field.name),
            );
        }
    }
    write_line(builder, 2, "return Ok(__result)");
    write_line(builder, 1, "}");
    write_line(
        builder,
        1,
        "return Err(`expected Record, found ${__shapeKind(__value)}`)",
    );
    write_line(builder, 0, "}");
}

fn write_enum_to_value(
    arena: &AstArena,
    builder: &mut String,
    header: &TypeHeader<'_>,
    variants: &[VariantDecl],
) {
    let name = shape_function_name("toValue", header.name);
    builder.push('\n');
    write_line(
        builder,
        0,
        &format!(
            "function {name}{}(__value: {}): __Value from __value uses alloc {{",
            bounds_text(header),
            type_text(header)
        ),
    );
    let keyword = if variants.is_empty() { "const" } else { "let" };
    write_line(
        builder,
        1,
        &format!("{keyword} __fields: Map<string, __Value> = Map {{}}"),
    );
    write_line(builder, 1, "match (__value) {");
    for variant in variants {
        let pattern = if variant.fields.is_empty() {
            format!("{}.{}", header.name, variant.name)
        } else {
            let bindings: Vec<String> = (0..variant.fields.len())
                .map(|index| format!("__field{index}"))
                .collect();
            format!("{}.{}({})", header.name, variant.name, bindings.join(", "))
        };
        write_line(builder, 2, &format!("{pattern} => {{"));
        write_line(
            builder,
            3,
            &format!("__fields[\"type\"] = __Value.Text(\"{}\")", variant.name),
        );
        for (index, field) in variant.fields.iter().enumerate() {
            write_encode_field(arena, builder, 3, field, &format!("__field{index}"));
        }
        write_line(builder, 2, "}");
    }
    write_line(builder, 1, "}");
    write_line(builder, 1, "return __Value.Record(__fields)");
    write_line(builder, 0, "}");
}

fn write_enum_from_value(builder: &mut String, header: &TypeHeader<'_>, variants: &[VariantDecl]) {
    let name = shape_function_name("fromValue", header.name);
    let ty = type_text(header);
    builder.push('\n');
    write_line(
        builder,
        0,
        &format!(
            "function {name}{}(__value: __Value): Result<{ty}, string> from __value uses alloc {{",
            bounds_text(header)
        ),
    );
    write_line(builder, 1, "if (__value is __Value.Record(__fields)) {");
    write_line(builder, 2, "const __tag = __fields[\"type\"]");
    write_line(builder, 2, "if (__tag is None) {");
    write_line(
        builder,
        3,
        &format!(
            "return Err(\".type: missing field; expected a constructor of {}\")",
            header.name
        ),
    );
    write_line(builder, 2, "}");
    write_line(builder, 2, "if (__tag.value is __Value.Text(__name)) {");
    for variant in variants {
        write_line(
            builder,
            3,
            &format!("if (__name == \"{}\") {{", variant.name),
        );
        let mut arguments = Vec::new();
        for (index, field) in variant.fields.iter().enumerate() {
            if is_required(field) {
                write_decode_required(builder, 4, field, index);
                arguments.push(format!("__field{index}.value"));
            } else {
                write_line(
                    builder,
                    4,
                    &format!("let __field{index}: {} = None", field_type_text(&field.ty)),
                );
                write_decode_optional(builder, 4, field, index, &format!("__field{index}"));
                arguments.push(format!("__field{index}"));
            }
        }
        let construct = if arguments.is_empty() {
            format!("{}.{}", header.name, variant.name)
        } else {
            format!("{}.{}({})", header.name, variant.name, arguments.join(", "))
        };
        write_line(builder, 4, &format!("return Ok({construct})"));
        write_line(builder, 3, "}");
    }
    write_line(
        builder,
        3,
        &format!(
            "return Err(`.type: {} has no constructor \"${{__name}}\"`)",
            header.name
        ),
    );
    write_line(builder, 2, "}");
    write_line(
        builder,
        2,
        "return Err(`.type: expected Text, found ${__shapeKind(__tag.value)}`)",
    );
    write_line(builder, 1, "}");
    write_line(
        builder,
        1,
        "return Err(`expected Record, found ${__shapeKind(__value)}`)",
    );
    write_line(builder, 0, "}");
}

fn write_helpers(builder: &mut String) {
    // The path and kind helpers of std/shape are private there
    builder.push('\n');
    write_line(
        builder,
        0,
        "function __shapePath(__segment: string, __message: string): string uses alloc {",
    );
    write_line(
        builder,
        1,
        "if (__ShapeText.startsWith(__message, \".\") || __ShapeText.startsWith(__message, \"[\")) {",
    );
    write_line(builder, 2, "return `${__segment}${__message}`");
    write_line(builder, 1, "}");
    write_line(builder, 1, "return `${__segment}: ${__message}`");
    write_line(builder, 0, "}");
    builder.push('\n');
    write_line(
        builder,
        0,
        "function __shapeKind(__value: __Value): string {",
    );
    write_line(builder, 1, "return match (__value) {");
    for kind in VALUE_KINDS {
        let pattern = if kind == "Null" {
            "__Value.Null".to_owned()
        } else {
            format!("__Value.{kind}(_)")
        };
        write_line(builder, 2, &format!("{pattern} => \"{kind}\""));
    }
    write_line(builder, 1, "}");
    write_line(builder, 0, "}");
}

/// The items of a `requires` list as written: `>= 1 && <= 65535`
#[must_use]
pub fn write_refinement_items(arena: &AstArena, items: &[PatId]) -> String {
    items
        .iter()
        .map(|&item| write_pattern(arena, item))
        .collect::<Vec<_>>()
        .join(" && ")
}

fn write_pattern(arena: &AstArena, pattern: PatId) -> String {
    match &arena[pattern] {
        Pattern::PatCompare {
            operator, bound, ..
        } => format!("{operator} {}", write_constant(arena, *bound)),
        Pattern::PatLit { literal, .. } => write_constant(arena, *literal),
        Pattern::PatOr { alternatives, .. } => alternatives
            .iter()
            .map(|&alt| write_pattern(arena, alt))
            .collect::<Vec<_>>()
            .join(" | "),
        _ => "_".to_owned(),
    }
}

/// Wraps `value` in double quotes, escaping quotes, backslashes, and `\n`/`\t`/`\r`
#[must_use]
pub fn quote_string(value: &str) -> String {
    let mut builder = String::with_capacity(value.len() + 2);
    builder.push('"');
    for character in value.chars() {
        match character {
            '"' => builder.push_str("\\\""),
            '\\' => builder.push_str("\\\\"),
            '\n' => builder.push_str("\\n"),
            '\t' => builder.push_str("\\t"),
            '\r' => builder.push_str("\\r"),
            other => builder.push(other),
        }
    }
    builder.push('"');
    builder
}

fn write_constant(arena: &AstArena, expression: ExprId) -> String {
    match &arena[expression] {
        Expr::IntLit { text, .. } => text.to_string(),
        Expr::StringLit { value, .. } => quote_string(value),
        Expr::Ident { name, .. } => name.to_string(),
        Expr::FieldExpr { target, name, .. } => {
            if let Expr::Ident { name: alias, .. } = &arena[*target] {
                format!("{alias}.{name}")
            } else {
                "...".to_owned()
            }
        }
        Expr::UnaryExpr {
            operator, operand, ..
        } => format!("{operator}{}", write_constant(arena, *operand)),
        _ => "...".to_owned(),
    }
}

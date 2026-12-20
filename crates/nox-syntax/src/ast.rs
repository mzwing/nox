//! The syntax tree, a port of `syntax/ast.nra`
//!
//! Differences from upstream:
//! - Keyword field names: `ty` (type)
//! - Children are boxed; declarations, trait and impl functions and defaults are behind `Arc` so
//!   checker tables can share them
//! - Fact maps keyed upstream by `getPosKey(letter, pos)` are keyed by the `Pos` itself

use std::sync::Arc;

use rustc_hash::{FxHashMap, FxHashSet};
use smol_str::SmolStr;

use crate::arena::{AstArena, ExprId, PatId, StmtId};

/// Ids of expressions, patterns, parameters and locals, unique within one package
pub type NodeId = i32;

/// A source position. Lines and columns start at 1; columns count characters
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Pos {
    /// 1-based line number
    pub line: i32,
    /// 1-based Unicode scalar column number
    pub column: i32,
}

/// The local of `const input = yield value`
#[derive(Clone, Debug)]
pub struct YieldBinding {
    /// Unique `NodeId` assigned to the bound local
    pub id: NodeId,
    /// Whether the binding was declared with `let` instead of `const`
    pub is_mutable: bool,
    /// Identifier name bound to the value yielded back into the generator
    pub name: SmolStr,
    /// Start position of the binding keyword or name
    pub pos: Pos,
}

/// Parsed representation of a single Narra source file
#[derive(Clone, Debug)]
pub struct File {
    /// Shared arena owning all expressions, statements, and patterns in this file
    pub arena: Arc<AstArena>,
    /// Top-level `import` declarations in source order
    pub imports: Vec<ImportDecl>,
    /// Top-level declarations (functions, types, constants, traits, impls, tests) in source order
    pub declarations: Arc<[Decl]>,
    /// Side-table facts collected for diagnostics, quick fixes, and IDE queries
    pub facts: SourceFacts,
}

/// An identifier written before a `.` and not after one, with the name after the dot
#[derive(Clone, Debug)]
pub struct DotUse {
    /// Position of the identifier preceding the dot
    pub pos: Pos,
    /// Member or variant name immediately after the dot
    pub member: SmolStr,
}

/// Facts about the source text for fixes and queries, not part of the AST dump. See
/// `SourceFacts` in `syntax/ast.nra` for each field
#[derive(Clone, Debug)]
pub struct SourceFacts {
    /// Full UTF-8 source text of the parsed file
    pub source: Arc<str>,
    /// 1-based line where add-import fixes insert when the file has no imports yet (after leading `//` header comments)
    pub header: i32,
    /// Identifiers followed by `.` inside template literal interpolation text
    pub in_template: FxHashSet<SmolStr>,
    /// Member accesses indexed by the unqualified receiver identifier name
    pub dot_uses: FxHashMap<SmolStr, Vec<DotUse>>,
    /// Position of the bound identifier token, keyed by declaration or binding `NodeId`
    pub name_positions: FxHashMap<NodeId, Pos>,
    /// Node ids of struct field init or pattern entries written in shorthand form
    pub shorthand_ids: FxHashSet<NodeId>,
    /// Exclusive end position of the closing `)` for call expressions, keyed by call `NodeId`
    pub call_ends: FxHashMap<NodeId, Pos>,
    /// By token start
    pub template_token_ends: FxHashMap<Pos, Pos>,
    /// Node ids of calls written as tagged template literals
    pub tagged_calls: FxHashSet<NodeId>,
    /// Identifier names referenced anywhere in the file, including template interpolations
    pub referenced: FxHashSet<SmolStr>,
    /// By the result type's pos
    pub result_ends: FxHashMap<Pos, Pos>,
    /// By the result type's pos
    pub from_names: FxHashMap<Pos, Pos>,
    /// Exclusive end position of an assigned or returned value expression, keyed by value `NodeId`
    pub value_ends: FxHashMap<NodeId, Pos>,
    /// Position of the `let` keyword for desugared mutable `for` bindings, keyed by synthetic declaration `NodeId`
    pub let_positions: FxHashMap<NodeId, Pos>,
    /// Whether the file contains at least one `typeof` type expression
    pub has_typeof: bool,
}

/// Returns an empty `SourceFacts` initialized with an empty source and header line `1`
#[must_use]
pub fn create_empty_facts() -> SourceFacts {
    SourceFacts {
        source: Arc::from(""),
        header: 1,
        in_template: FxHashSet::default(),
        dot_uses: FxHashMap::default(),
        name_positions: FxHashMap::default(),
        shorthand_ids: FxHashSet::default(),
        call_ends: FxHashMap::default(),
        template_token_ends: FxHashMap::default(),
        tagged_calls: FxHashSet::default(),
        referenced: FxHashSet::default(),
        result_ends: FxHashMap::default(),
        from_names: FxHashMap::default(),
        value_ends: FxHashMap::default(),
        let_positions: FxHashMap::default(),
        has_typeof: false,
    }
}

/// Top-level `import` declaration
#[derive(Clone, Debug)]
pub struct ImportDecl {
    /// Start position of the `import` keyword
    pub pos: Pos,
    /// `import * as alias from "path"`; empty otherwise
    pub alias: SmolStr,
    /// Start position of the namespace alias identifier
    pub alias_pos: Pos,
    /// Named imports inside `{ ... }`; empty for namespace imports
    pub names: Vec<ImportName>,
    /// Resolved module path used by the compiler
    pub path: SmolStr,
    /// The path as the importer wrote it; differs from path for a package export key
    pub written_path: SmolStr,
}

/// One name of `import { name as local } from "path"`
#[derive(Clone, Debug)]
pub struct ImportName {
    /// Start position of the imported name
    pub pos: Pos,
    /// Exported symbol name in the source module
    pub name: SmolStr,
    /// Local binding name in this file (equals `name` without `as`)
    pub local: SmolStr,
    /// Just after the last name written
    pub end: Pos,
}

/// A type as written. A function type has `is_func`, a tuple type `is_tuple`; `name` is empty
/// for both
#[derive(Debug, Default)]
pub struct TypeExpr {
    /// Start position of the type expression
    pub pos: Pos,
    /// Named type or type parameter identifier; empty for function and tuple types
    pub name: SmolStr,
    /// Generic type arguments, function parameter types, or tuple element types
    pub arguments: Vec<Self>,
    /// Whether this represents a function type `(args) -> result`
    pub is_func: bool,
    /// Return type of a function type
    pub result: Option<Box<Self>>,
    /// Effect names attached to a function type's `uses` clause
    pub effects: Vec<SmolStr>,
    /// Whether this represents a tuple type `#[T, U]`
    pub is_tuple: bool,
    /// Parameter name from a dependent return clause (`-> R from param`)
    pub result_from: SmolStr,
    /// Parameter names written in a function type signature
    pub parameter_names: Vec<SmolStr>,
    /// Referenced value identifier when written as `typeof name`
    pub typeof_name: SmolStr,
    /// Whether this is a compile-time constant type annotation
    pub is_constant: bool,
}

/// Function or arrow-function parameter declaration
#[derive(Clone, Debug)]
pub struct Param {
    /// Unique `NodeId` assigned to this parameter binding
    pub id: NodeId,
    /// Start position of the parameter
    pub pos: Pos,
    /// Parameter binding name
    pub name: SmolStr,
    /// Whether the parameter is marked `mutable`
    pub is_mutable: bool,
    /// None in an arrow function when it comes from context
    pub ty: Option<TypeExpr>,
    /// Whether the parameter is allowed to escape its call frame
    pub escaping: bool,
    /// Optional default value expression
    pub default: Option<ExprId>,
}

/// Top-level, trait, impl, or `extern` function declaration
#[derive(Clone, Debug, Default)]
pub struct FuncDecl {
    /// Start position of the declaration
    pub pos: Pos,
    /// Function identifier name
    pub name: SmolStr,
    /// Generic type parameter names in declaration order
    pub type_parameters: Vec<SmolStr>,
    /// Trait bounds for each type parameter, parallel to `type_parameters`
    pub bounds: Vec<Vec<TypeExpr>>,
    /// Whether the function is marked `export`
    pub exported: bool,
    /// Whether the function is a generator (`function*`)
    pub generator: bool,
    /// Whether the function is marked `async`
    pub is_async: bool,
    /// Formal parameters in declaration order
    pub parameters: Vec<Param>,
    /// Explicit return type annotation, if written
    pub result: Option<TypeExpr>,
    /// Effect names listed in the `uses` clause
    pub effects: Vec<SmolStr>,
    /// Generic effect parameter names declared with `<effect E>`
    pub effect_parameters: Vec<SmolStr>,
    /// Generic constant parameter names declared in `<...>`
    pub constant_parameters: Vec<SmolStr>,
    /// Precondition expressions from `requires` clauses
    pub requires: Vec<ExprId>,
    /// Postcondition patterns from `ensures` clauses
    pub ensures: Vec<PatId>,
    /// None for a trait function
    pub body: Option<Block>,
    /// Attributes attached to the function declaration
    pub attributes: Vec<Attribute>,
    /// Enclosing `extern { ... } from "..."` block metadata, if any
    pub extern_block: Option<Arc<ExternBlock>>,
}

/// An `extern { ... } from "library"` block, shared by its members
#[derive(Clone, Debug)]
pub struct ExternBlock {
    /// Start position of the `extern` keyword
    pub pos: Pos,
    /// Exclusive end position of the closing `}` or library literal
    pub end: Pos,
    /// Library name or relative path written after `from`
    pub library: SmolStr,
    /// Start position of the library string literal
    pub library_pos: Pos,
    /// Attributes applied to the whole `extern` block
    pub attributes: Vec<Attribute>,
}

/// Returns whether `library` is a relative C source path starting with `./` or `../`
#[must_use]
pub fn is_c_file_path(library: &str) -> bool {
    library.starts_with("./") || library.starts_with("../")
}

/// Returns whether `library` has the `<package>/<path>` form of a package-relative extern file
#[must_use]
pub fn is_package_file_path(library: &str) -> bool {
    if is_c_file_path(library) {
        return false;
    }
    let Some(slash) = library.find('/') else {
        return false;
    };
    let rest = &library[slash + 1..];
    if slash == 0 || rest.is_empty() || rest.ends_with('/') {
        return false;
    }
    library[..slash]
        .chars()
        .enumerate()
        .all(|(position, character)| {
            character.is_ascii_alphabetic()
                || (position > 0 && (character.is_ascii_digit() || character == '_'))
        })
}

/// `@name` or `@name(argument, ...)`; pos is the `@`
#[derive(Clone, Debug)]
pub struct Attribute {
    /// Position of the leading `@`
    pub pos: Pos,
    /// Attribute identifier following `@`
    pub name: SmolStr,
    /// Whether an argument list `(...)` was written
    pub has_parentheses: bool,
    /// Arguments passed inside `(...)`
    pub arguments: Vec<AttributeArgument>,
}

/// One `os = Os.Windows` of an Attribute, or a string argument in `text`
#[derive(Clone, Debug)]
pub struct AttributeArgument {
    /// Start position of the argument
    pub pos: Pos,
    /// Named key before `=`, empty for positional string arguments
    pub name: SmolStr,
    /// Enum type qualifier before `.` in a variant argument
    pub type_name: SmolStr,
    /// Start position of `type_name`
    pub type_pos: Pos,
    /// Enum variant name after `.`
    pub variant: SmolStr,
    /// String literal value for text arguments such as `@extern("sym")`
    pub text: Option<SmolStr>,
}

/// Returns the first attribute named `name` on `func_decl`, if present
#[must_use]
pub fn find_attribute<'a>(func_decl: &'a FuncDecl, name: &str) -> Option<&'a Attribute> {
    func_decl
        .attributes
        .iter()
        .find(|attribute| attribute.name == name)
}

/// Top-level `const` declaration
#[derive(Clone, Debug)]
pub struct ConstDecl {
    /// Start position of the declaration
    pub pos: Pos,
    /// Constant identifier name
    pub name: SmolStr,
    /// Whether the constant is marked `export`
    pub exported: bool,
    /// Optional explicit type annotation
    pub ty: Option<TypeExpr>,
    /// Initializer expression id
    pub value: ExprId,
}

/// Field declaration inside a struct or enum variant
#[derive(Clone, Debug)]
pub struct FieldDecl {
    /// Start position of the field name
    pub pos: Pos,
    /// Field identifier name
    pub name: SmolStr,
    /// Field type annotation
    pub ty: TypeExpr,
    /// Optional default value expression
    pub default: Option<ExprId>,
}

/// Top-level `struct` declaration
#[derive(Clone, Debug)]
pub struct StructDecl {
    /// Start position of the declaration
    pub pos: Pos,
    /// Struct type name
    pub name: SmolStr,
    /// Generic type parameter names
    pub type_parameters: Vec<SmolStr>,
    /// Trait bounds parallel to `type_parameters`
    pub bounds: Vec<Vec<TypeExpr>>,
    /// Generic constant parameter names
    pub constant_parameters: Vec<SmolStr>,
    /// Whether the struct is marked `export`
    pub exported: bool,
    /// Trait types listed in `implements`
    pub implementations: Vec<TypeExpr>,
    /// Trait types listed in `derives`
    pub derived: Vec<TypeExpr>,
    /// Struct fields in declaration order
    pub fields: Vec<FieldDecl>,
    /// Whether external modules see the struct as opaque
    pub opaque: bool,
}

/// `distinct type A = B`
#[derive(Clone, Debug)]
pub struct DistinctDecl {
    /// Start position of the declaration
    pub pos: Pos,
    /// Distinct type name
    pub name: SmolStr,
    /// Whether the distinct type is marked `export`
    pub exported: bool,
    /// Whether external modules see the type as opaque
    pub opaque: bool,
    /// Underlying wrapped type
    pub base: TypeExpr,
    /// Trait types listed in `implements`
    pub implementations: Vec<TypeExpr>,
    /// Trait types listed in `derives`
    pub derived: Vec<TypeExpr>,
    /// The `requires` items, joined by `&&`
    pub refinement: Vec<PatId>,
}

/// `type Name<T> = Type`
#[derive(Clone, Debug)]
pub struct AliasDecl {
    /// Start position of the declaration
    pub pos: Pos,
    /// Alias type name
    pub name: SmolStr,
    /// Generic type parameter names
    pub type_parameters: Vec<SmolStr>,
    /// Whether the alias is marked `export`
    pub exported: bool,
    /// Target type expression
    pub body: TypeExpr,
}

/// Single variant inside an `enum` declaration
#[derive(Clone, Debug)]
pub struct VariantDecl {
    /// Start position of the variant name
    pub pos: Pos,
    /// Variant constructor name
    pub name: SmolStr,
    /// Named payload fields; empty for unit variants
    pub fields: Vec<FieldDecl>,
}

/// Top-level `enum` declaration
#[derive(Clone, Debug)]
pub struct EnumDecl {
    /// Start position of the declaration
    pub pos: Pos,
    /// Enum type name
    pub name: SmolStr,
    /// Generic type parameter names
    pub type_parameters: Vec<SmolStr>,
    /// Trait bounds parallel to `type_parameters`
    pub bounds: Vec<Vec<TypeExpr>>,
    /// Whether the enum is marked `export`
    pub exported: bool,
    /// Trait types listed in `implements`
    pub implementations: Vec<TypeExpr>,
    /// Trait types listed in `derives`
    pub derived: Vec<TypeExpr>,
    /// Variants in declaration order
    pub variants: Vec<VariantDecl>,
}

/// Top-level `test "name" { ... }` declaration
#[derive(Clone, Debug)]
pub struct TestDecl {
    /// Start position of the `test` keyword
    pub pos: Pos,
    /// Display name written in the test header string literal
    pub name: SmolStr,
    /// Test body block
    pub body: Block,
}

/// Top-level `trait` declaration
#[derive(Clone, Debug)]
pub struct TraitDecl {
    /// Start position of the declaration
    pub pos: Pos,
    /// Trait name
    pub name: SmolStr,
    /// Whether the trait is marked `export`
    pub exported: bool,
    /// Required or default method declarations
    pub functions: Vec<Arc<FuncDecl>>,
}

/// `implement Trait for Type { ... }`
#[derive(Clone, Debug)]
pub struct ImplDecl {
    /// Start position of the `implement` keyword
    pub pos: Pos,
    /// Trait being implemented
    pub trait_type: TypeExpr,
    /// Concrete or generic target type
    pub ty: TypeExpr,
    /// Method implementations inside the block
    pub functions: Vec<Arc<FuncDecl>>,
}

/// Top-level declaration inside a Narra file
#[derive(Clone, Debug)]
pub enum Decl {
    /// Top-level or `extern` function declaration
    Func(Arc<FuncDecl>),
    /// Top-level constant declaration
    Const(Arc<ConstDecl>),
    /// Struct type declaration
    Struct(Arc<StructDecl>),
    /// Enum type declaration
    Enum(Arc<EnumDecl>),
    /// Refined or nominal distinct type declaration
    Distinct(Arc<DistinctDecl>),
    /// Type alias declaration
    Alias(Arc<AliasDecl>),
    /// Test block declaration
    Test(Arc<TestDecl>),
    /// Trait definition declaration
    Trait(Arc<TraitDecl>),
    /// Trait implementation declaration
    Impl(Arc<ImplDecl>),
}

/// Braced sequence of statements
#[derive(Clone, Debug, Default)]
pub struct Block {
    /// Start position of the opening `{` (or `unsafe` keyword for unsafe blocks)
    pub pos: Pos,
    /// The closing brace
    pub end: Pos,
    /// Statements in source order
    pub statements: Vec<StmtId>,
    /// Whether this block was written as `unsafe { ... }`
    pub is_unsafe: bool,
    /// Position of the `unsafe` keyword when `is_unsafe` is true
    pub keyword_pos: Option<Pos>,
}

/// Single argument in a call expression
#[derive(Clone, Debug)]
pub struct Arg {
    /// The first token of the argument: its name, `mutable`, or its value
    pub pos: Pos,
    /// Label for named arguments (`name: value`)
    pub name: Option<SmolStr>,
    /// Whether the argument was passed with `mutable`
    pub is_mutable: bool,
    /// Argument value expression id
    pub value: ExprId,
}

/// Single field initializer in a struct literal
#[derive(Clone, Debug)]
pub struct FieldInit {
    /// Start position of the field name
    pub pos: Pos,
    /// Target field name
    pub name: SmolStr,
    /// Value expression id (an `Ident` matching `name` when shorthand)
    pub value: ExprId,
    /// Whether the field used `{ x }` shorthand instead of `{ x: x }`
    pub is_shorthand: bool,
}

/// Single field matcher in a struct destructuring pattern
#[derive(Clone, Debug)]
pub struct FieldPattern {
    /// Start position of the field name
    pub pos: Pos,
    /// Struct field name being matched
    pub name: SmolStr,
    /// Sub-pattern bound to that field
    pub pattern: PatId,
}

/// One arm of a `match` expression
#[derive(Clone, Debug)]
pub struct MatchArm {
    /// Start position of the arm pattern
    pub pos: Pos,
    /// Pattern matched against the subject
    pub pattern: PatId,
    /// Optional `if (...)` guard expression
    pub guard: Option<ExprId>,
    /// Expression body for `=> expr` arms
    pub body: Option<ExprId>,
    /// Block body for `=> { ... }` arms
    pub block: Option<Block>,
    /// Where the next arm, or the closing brace, starts
    pub next: Pos,
}

/// Payload for `Stmt::VarStmt`
#[derive(Clone, Debug)]
pub struct VarStmtData {
    /// Unique `NodeId` assigned to this binding statement
    pub id: NodeId,
    /// Start position of `const` or `let`
    pub pos: Pos,
    /// Whether declared with `let` instead of `const`
    pub is_mutable: bool,
    /// Bound identifier name; empty when `pattern` is present
    pub name: SmolStr,
    /// Destructuring pattern when not a plain identifier binding
    pub pattern: Option<PatId>,
    /// Optional explicit type annotation
    pub ty: Option<TypeExpr>,
    /// Initializer expression id
    pub value: ExprId,
}

/// Payload for `Stmt::IfStmt`
#[derive(Clone, Debug)]
pub struct IfStmtData {
    /// Start position of `if`
    pub pos: Pos,
    /// Branch condition expression id
    pub condition: ExprId,
    /// Body executed when `condition` is true
    pub then: Block,
    /// Optional `else` block or chained `else if` statement
    pub or_else: Option<StmtId>,
}

/// Payload for `Stmt::WhileStmt`
#[derive(Clone, Debug)]
pub struct WhileStmtData {
    /// Start position of `while` (or its label)
    pub pos: Pos,
    /// Optional loop label; empty when unlabeled
    pub label: SmolStr,
    /// Loop condition expression id
    pub condition: ExprId,
    /// Loop body block
    pub body: Block,
}

/// Payload for `Stmt::CForStmt` (`for (init; condition; step) { ... }`)
#[derive(Clone, Debug)]
pub struct CForStmtData {
    /// Start position of `for` (or its label)
    pub pos: Pos,
    /// Optional loop label; empty when unlabeled
    pub label: SmolStr,
    /// Optional initializer statement
    pub init: Option<StmtId>,
    /// Optional continuation condition expression
    pub condition: Option<ExprId>,
    /// Optional per-iteration step statement
    pub step: Option<StmtId>,
    /// Loop body block
    pub body: Block,
}

/// Payload for `Stmt::ForStmt` (`for (item of iterable) { ... }`)
#[derive(Clone, Debug)]
pub struct ForStmtData {
    /// Unique `NodeId` assigned to the loop item binding
    pub id: NodeId,
    /// Start position of `for` (or its label)
    pub pos: Pos,
    /// Optional loop label; empty when unlabeled
    pub label: SmolStr,
    /// Bound loop variable name
    pub name: SmolStr,
    /// Iterable or stream expression evaluated once before looping
    pub iterable: ExprId,
    /// Loop body block
    pub body: Block,
    /// Reference-iteration metadata when written with `mutable`
    pub reference: Option<LoopReference>,
    /// Position of `await` for `for await (...)` loops
    pub await_pos: Option<Pos>,
}

/// Payload for `Stmt::YieldStmt`
#[derive(Clone, Debug)]
pub struct YieldStmtData {
    /// Start position of `yield`
    pub pos: Pos,
    /// Yielded value or delegated stream expression id
    pub value: ExprId,
    /// Whether written as `yield*` to delegate to another generator
    pub delegate: bool,
    /// Optional binding receiving the value sent back into the generator
    pub binding: Option<YieldBinding>,
}

/// Statement node stored in `AstArena`
#[expect(
    clippy::enum_variant_names,
    reason = "matches upstream Narra syntax/ast.nra node names"
)]
#[derive(Clone, Debug)]
pub enum Stmt {
    /// Standalone braced block statement
    BlockStmt(Box<Block>),
    /// A destructuring declaration has a pattern and an empty name
    VarStmt(Box<VarStmtData>),
    /// Assignment statement (`target = value`)
    AssignStmt {
        /// Start position of the assignment target
        pos: Pos,
        /// Assigned place expression id
        target: ExprId,
        /// Assigned value expression id
        value: ExprId,
    },
    /// `x++` and `x--` have operator `++` or `--` and an `IntLit` 1 as value
    CompoundAssignStmt {
        /// Start position of the assignment target
        pos: Pos,
        /// Updated place expression id
        target: ExprId,
        /// Compound operator lexeme such as `+=`, `++`, or `--`
        operator: SmolStr,
        /// Right-hand operand expression id
        value: ExprId,
    },
    /// Expression evaluated as a statement
    ExprStmt {
        /// Start position of the expression
        pos: Pos,
        /// Evaluated expression id
        expression: ExprId,
    },
    /// `return` statement with optional return value
    ReturnStmt {
        /// Start position of `return`
        pos: Pos,
        /// Returned expression id, if any
        value: Option<ExprId>,
    },
    /// The else branch is a `BlockStmt` or an `IfStmt`
    IfStmt(Box<IfStmtData>),
    /// `while` loop statement
    WhileStmt(Box<WhileStmtData>),
    /// C-style three-clause `for` loop statement
    CForStmt(Box<CForStmtData>),
    /// `for ... of` or `for await ... of` loop statement
    ForStmt(Box<ForStmtData>),
    /// Generator `yield` or `yield*` statement
    YieldStmt(Box<YieldStmtData>),
    /// `break` statement with optional target loop label
    BreakStmt {
        /// Start position of `break`
        pos: Pos,
        /// Target loop label; empty when unlabeled
        label: SmolStr,
    },
    /// `continue` statement with optional target loop label
    ContinueStmt {
        /// Start position of `continue`
        pos: Pos,
        /// Target loop label; empty when unlabeled
        label: SmolStr,
    },
}

/// The `mutable` marker of a `for` head; `index_name` is empty without an index
#[derive(Clone, Debug)]
pub struct LoopReference {
    /// `NodeId` of the index binding, or `-1` when no index variable was written
    pub index_id: NodeId,
    /// Index variable name for `#[idx, mutable item]`, empty otherwise
    pub index_name: SmolStr,
}

/// An escape of a tagged template part that does not decode, at the backslash
#[derive(Clone, Debug)]
pub struct TemplatePartError {
    /// Diagnostic code for the invalid escape sequence
    pub code: &'static str,
    /// Human-readable description of the escape failure
    pub message: String,
    /// Position of the offending backslash
    pub pos: Pos,
}

/// One text part of a tagged template
#[derive(Clone, Debug)]
pub struct TemplatePart {
    /// Raw source text of this template segment without escape decoding
    pub raw: SmolStr,
    /// Escape-decoded segment text, or the first invalid escape error
    pub decoded: Result<SmolStr, TemplatePartError>,
    /// Start position of this template segment
    pub pos: Pos,
}

/// Payload for `Expr::MapLit`
#[derive(Clone, Debug)]
pub struct MapLitData {
    /// Explicit `<K, V>` type arguments, if written
    pub type_arguments: Vec<TypeExpr>,
    /// Key expressions parallel to `values`
    pub keys: Vec<ExprId>,
    /// Value expressions parallel to `keys`
    pub values: Vec<ExprId>,
}

/// Payload for `Expr::CallExpr`
#[derive(Clone, Debug)]
pub struct CallExprData {
    /// Callee expression id
    pub callee: ExprId,
    /// Explicit generic type arguments at the call site
    pub type_arguments: Vec<TypeExpr>,
    /// Arguments passed to the callee in source order
    pub arguments: Vec<Arg>,
}

/// Payload for `Expr::StructLit`
#[derive(Clone, Debug)]
pub struct StructLitData {
    /// Struct type name; empty for context-inferred anonymous struct literals
    pub type_name: SmolStr,
    /// Explicit generic type arguments, if written
    pub type_arguments: Vec<TypeExpr>,
    /// Field initializers in source order
    pub fields: Vec<FieldInit>,
    /// Optional `...base` spread source expression
    pub spread: Option<ExprId>,
}

/// Payload for `Expr::MatchExpr`
#[derive(Clone, Debug)]
pub struct MatchExprData {
    /// Scrutinee expression matched against each arm
    pub subject: ExprId,
    /// Match arms in source order
    pub arms: Vec<MatchArm>,
}

/// Payload for `Expr::ArrowExpr`
#[derive(Clone, Debug)]
pub struct ArrowExprData {
    /// Closure parameters in declaration order
    pub parameters: Vec<Param>,
    /// Optional explicit return type annotation
    pub result: Option<TypeExpr>,
    /// Single-expression body when not using braces
    pub body: Option<ExprId>,
    /// Block body when written with `{ ... }`
    pub block: Option<Block>,
}

/// Expression node stored in `AstArena`
#[expect(
    clippy::enum_variant_names,
    reason = "matches upstream Narra syntax/ast.nra node names"
)]
#[derive(Clone, Debug)]
pub enum Expr {
    /// Integer literal storing its raw source text
    IntLit {
        /// Unique `NodeId` of this expression
        id: NodeId,
        /// Start position of the literal
        pos: Pos,
        /// Raw numeric lexeme
        text: SmolStr,
    },
    /// Floating-point literal storing its raw source text
    FloatLit {
        /// Unique `NodeId` of this expression
        id: NodeId,
        /// Start position of the literal
        pos: Pos,
        /// Raw numeric lexeme
        text: SmolStr,
    },
    /// Decoded string literal
    StringLit {
        /// Unique `NodeId` of this expression
        id: NodeId,
        /// Start position of the opening quote
        pos: Pos,
        /// Decoded UTF-8 string value
        value: SmolStr,
        /// Exclusive end position after the closing quote
        end: Pos,
    },
    /// value holds one character
    CharLit {
        /// Unique `NodeId` of this expression
        id: NodeId,
        /// Start position of the opening quote
        pos: Pos,
        /// Single decoded Unicode scalar value
        value: SmolStr,
    },
    /// Boolean literal (`true` or `false`)
    BoolLit {
        /// Unique `NodeId` of this expression
        id: NodeId,
        /// Start position of the literal
        pos: Pos,
        /// Boolean truth value
        value: bool,
    },
    /// parts are `StringLit` pieces and string expressions, in order
    TemplateLit {
        /// Unique `NodeId` of this expression
        id: NodeId,
        /// Start position of the opening backtick
        pos: Pos,
        /// Alternating literal chunks and interpolated expressions
        parts: Box<[ExprId]>,
    },
    /// The text parts of a tagged template, the first argument of its call
    TemplateParts {
        /// Unique `NodeId` of this expression
        id: NodeId,
        /// Start position of the opening backtick
        pos: Pos,
        /// Raw and decoded template text segments
        parts: Box<[TemplatePart]>,
    },
    /// Variable, function, type, or module identifier reference
    Ident {
        /// Unique `NodeId` of this expression
        id: NodeId,
        /// Start position of the identifier
        pos: Pos,
        /// Identifier text
        name: SmolStr,
    },
    /// Member or enum-variant access (`target.name`)
    FieldExpr {
        /// Unique `NodeId` of this expression
        id: NodeId,
        /// Start position of the target expression
        pos: Pos,
        /// Receiver or qualifier expression id
        target: ExprId,
        /// Accessed field, method, or variant name
        name: SmolStr,
    },
    /// Pattern test expression (`subject is pattern`)
    IsExpr {
        /// Unique `NodeId` of this expression
        id: NodeId,
        /// Start position of the subject expression
        pos: Pos,
        /// Tested value expression id
        subject: ExprId,
        /// Pattern tested against `subject`
        pattern: PatId,
    },
    /// Subscript expression (`target[index]`)
    IndexExpr {
        /// Unique `NodeId` of this expression
        id: NodeId,
        /// Start position of the target expression
        pos: Pos,
        /// Container expression id
        target: ExprId,
        /// Index or key expression id
        index: ExprId,
    },
    /// `Map { key: value, ... }` literal
    MapLit {
        /// Unique `NodeId` of this expression
        id: NodeId,
        /// Start position of `Map`
        pos: Pos,
        /// Boxed map literal payload
        data: Box<MapLitData>,
    },
    /// Function, method, or tagged-template call
    CallExpr {
        /// Unique `NodeId` of this expression
        id: NodeId,
        /// Start position of the callee expression
        pos: Pos,
        /// Boxed call payload
        data: Box<CallExprData>,
    },
    /// Prefix unary operator expression
    UnaryExpr {
        /// Unique `NodeId` of this expression
        id: NodeId,
        /// Start position of the operator token
        pos: Pos,
        /// Operator lexeme such as `!`, `-`, or `~`
        operator: SmolStr,
        /// Operand expression id
        operand: ExprId,
    },
    /// Infix binary operator expression
    BinaryExpr {
        /// Unique `NodeId` of this expression
        id: NodeId,
        /// Start position of the left operand
        pos: Pos,
        /// Binary operator lexeme
        operator: SmolStr,
        /// Left operand expression id
        left: ExprId,
        /// Right operand expression id
        right: ExprId,
    },
    /// The type name is empty when the type comes from context
    StructLit {
        /// Unique `NodeId` of this expression
        id: NodeId,
        /// Start position of the struct name or opening `{`
        pos: Pos,
        /// Boxed struct literal payload
        data: Box<StructLitData>,
    },
    /// Array `[e, ...]` or tuple `#[e, ...]` literal
    ArrayLit {
        /// Unique `NodeId` of this expression
        id: NodeId,
        /// Start position of `[` or `#[`
        pos: Pos,
        /// Element expressions in source order
        elements: Box<[ExprId]>,
        /// Whether this is a tuple literal (`#[...]`) rather than an array literal
        is_tuple: bool,
    },
    /// Pattern-matching `match` expression
    MatchExpr {
        /// Unique `NodeId` of this expression
        id: NodeId,
        /// Start position of `match`
        pos: Pos,
        /// Boxed match payload
        data: Box<MatchExprData>,
    },
    /// A block in value position. An `if` as a value is a `BlockExpr` holding one `IfStmt`
    /// whose branches each return a `BlockExpr`
    BlockExpr {
        /// Unique `NodeId` of this expression
        id: NodeId,
        /// Start position of the block
        pos: Pos,
        /// Boxed block contents
        block: Box<Block>,
    },
    /// Arrow function closure expression
    ArrowExpr {
        /// Unique `NodeId` of this expression
        id: NodeId,
        /// Start position of the parameter list
        pos: Pos,
        /// Boxed closure payload
        data: Box<ArrowExprData>,
    },
    /// `await operand` expression
    AwaitExpr {
        /// Unique `NodeId` of this expression
        id: NodeId,
        /// Start position of `await`
        pos: Pos,
        /// Awaited expression id
        operand: ExprId,
    },
    /// body is the `ArrowExpr` or the `BlockExpr` after the keyword
    AsyncExpr {
        /// Unique `NodeId` of this expression
        id: NodeId,
        /// Start position of `async`
        pos: Pos,
        /// Inner arrow or block expression id
        body: ExprId,
    },
}

/// Payload for `Pattern::PatCtor`
#[derive(Clone, Debug)]
pub struct PatCtorData {
    /// Enum qualifier before `.`, empty when unqualified
    pub enum_name: SmolStr,
    /// Variant constructor name
    pub name: SmolStr,
    /// Sub-patterns for constructor arguments
    pub arguments: Vec<PatId>,
    /// True when written without parentheses
    pub bare: bool,
}

/// Pattern node stored in `AstArena`
#[expect(
    clippy::enum_variant_names,
    reason = "matches upstream Narra syntax/ast.nra node names"
)]
#[derive(Clone, Debug)]
pub enum Pattern {
    /// Wildcard `_` pattern matching any value
    PatWildcard {
        /// Unique `NodeId` of this pattern
        id: NodeId,
        /// Start position of `_`
        pos: Pos,
    },
    /// Identifier binding pattern
    PatName {
        /// Unique `NodeId` of this pattern
        id: NodeId,
        /// Start position of the identifier
        pos: Pos,
        /// Bound variable name
        name: SmolStr,
    },
    /// `Name(p, ...)` or `Enum.Name`; bare is true without parentheses
    PatCtor {
        /// Unique `NodeId` of this pattern
        id: NodeId,
        /// Start position of the enum qualifier or variant name
        pos: Pos,
        /// Boxed constructor pattern payload
        data: Box<PatCtorData>,
    },
    /// Struct destructuring `{ field: pat, ... }` pattern
    PatStruct {
        /// Unique `NodeId` of this pattern
        id: NodeId,
        /// Start position of the opening `{`
        pos: Pos,
        /// Field sub-patterns in source order
        fields: Box<[FieldPattern]>,
    },
    /// Tuple destructuring `#[p, ...]` pattern
    PatTuple {
        /// Unique `NodeId` of this pattern
        id: NodeId,
        /// Start position of `#[`
        pos: Pos,
        /// Element sub-patterns in source order
        arguments: Box<[PatId]>,
    },
    /// Array destructuring `[p, ..., ...rest]` pattern
    PatArray {
        /// Unique `NodeId` of this pattern
        id: NodeId,
        /// Start position of `[`
        pos: Pos,
        /// Positional prefix element sub-patterns
        elements: Box<[PatId]>,
        /// Optional `...rest` trailing pattern
        rest: Option<PatId>,
    },
    /// A literal expression, or a `UnaryExpr` `-` over a number
    PatLit {
        /// Unique `NodeId` of this pattern
        id: NodeId,
        /// Start position of the literal
        pos: Pos,
        /// Literal or negated numeric expression id
        literal: ExprId,
    },
    /// Disjunctive `p1 | p2` pattern
    PatOr {
        /// Unique `NodeId` of this pattern
        id: NodeId,
        /// Start position of the first alternative
        pos: Pos,
        /// Alternative sub-patterns in source order
        alternatives: Box<[PatId]>,
    },
    /// `>= 0`, only in an `ensures` line or a refinement
    PatCompare {
        /// Unique `NodeId` of this pattern
        id: NodeId,
        /// Start position of the comparison operator
        pos: Pos,
        /// Comparison operator lexeme (`<`, `<=`, `>`, `>=`, `==`, or `!=`)
        operator: SmolStr,
        /// Right-hand bound expression id
        bound: ExprId,
    },
}

const _: () = assert!(size_of::<Expr>() <= 48, "Expr must fit within 48 bytes");
const _: () = assert!(size_of::<Stmt>() <= 48, "Stmt must fit within 48 bytes");
const _: () = assert!(
    size_of::<Pattern>() <= 48,
    "Pattern must fit within 48 bytes"
);

impl Decl {
    /// Returns the 1-based start position of this declaration
    #[must_use]
    pub fn pos(&self) -> Pos {
        match self {
            Self::Func(inner) => inner.pos,
            Self::Const(inner) => inner.pos,
            Self::Struct(inner) => inner.pos,
            Self::Enum(inner) => inner.pos,
            Self::Distinct(inner) => inner.pos,
            Self::Alias(inner) => inner.pos,
            Self::Test(inner) => inner.pos,
            Self::Trait(inner) => inner.pos,
            Self::Impl(inner) => inner.pos,
        }
    }
}

impl Stmt {
    /// Returns the 1-based start position of this statement
    #[must_use]
    pub fn pos(&self) -> Pos {
        match self {
            Self::BlockStmt(block) => block.pos,
            Self::VarStmt(data) => data.pos,
            Self::AssignStmt { pos, .. }
            | Self::CompoundAssignStmt { pos, .. }
            | Self::ExprStmt { pos, .. }
            | Self::ReturnStmt { pos, .. }
            | Self::BreakStmt { pos, .. }
            | Self::ContinueStmt { pos, .. } => *pos,
            Self::IfStmt(data) => data.pos,
            Self::WhileStmt(data) => data.pos,
            Self::CForStmt(data) => data.pos,
            Self::ForStmt(data) => data.pos,
            Self::YieldStmt(data) => data.binding.as_ref().map_or(data.pos, |b| b.pos),
        }
    }
}

impl Expr {
    /// Returns the unique `NodeId` assigned to this expression
    #[must_use]
    pub const fn id(&self) -> NodeId {
        match self {
            Self::IntLit { id, .. }
            | Self::FloatLit { id, .. }
            | Self::StringLit { id, .. }
            | Self::CharLit { id, .. }
            | Self::BoolLit { id, .. }
            | Self::TemplateLit { id, .. }
            | Self::TemplateParts { id, .. }
            | Self::Ident { id, .. }
            | Self::FieldExpr { id, .. }
            | Self::IsExpr { id, .. }
            | Self::IndexExpr { id, .. }
            | Self::MapLit { id, .. }
            | Self::CallExpr { id, .. }
            | Self::UnaryExpr { id, .. }
            | Self::BinaryExpr { id, .. }
            | Self::StructLit { id, .. }
            | Self::ArrayLit { id, .. }
            | Self::MatchExpr { id, .. }
            | Self::BlockExpr { id, .. }
            | Self::ArrowExpr { id, .. }
            | Self::AwaitExpr { id, .. }
            | Self::AsyncExpr { id, .. } => *id,
        }
    }

    /// Returns the 1-based start position of this expression
    #[must_use]
    pub const fn pos(&self) -> Pos {
        match self {
            Self::IntLit { pos, .. }
            | Self::FloatLit { pos, .. }
            | Self::StringLit { pos, .. }
            | Self::CharLit { pos, .. }
            | Self::BoolLit { pos, .. }
            | Self::TemplateLit { pos, .. }
            | Self::TemplateParts { pos, .. }
            | Self::Ident { pos, .. }
            | Self::FieldExpr { pos, .. }
            | Self::IsExpr { pos, .. }
            | Self::IndexExpr { pos, .. }
            | Self::MapLit { pos, .. }
            | Self::CallExpr { pos, .. }
            | Self::UnaryExpr { pos, .. }
            | Self::BinaryExpr { pos, .. }
            | Self::StructLit { pos, .. }
            | Self::ArrayLit { pos, .. }
            | Self::MatchExpr { pos, .. }
            | Self::BlockExpr { pos, .. }
            | Self::ArrowExpr { pos, .. }
            | Self::AwaitExpr { pos, .. }
            | Self::AsyncExpr { pos, .. } => *pos,
        }
    }
}

impl Pattern {
    /// Returns the unique `NodeId` assigned to this pattern
    #[must_use]
    pub const fn id(&self) -> NodeId {
        match self {
            Self::PatWildcard { id, .. }
            | Self::PatName { id, .. }
            | Self::PatCtor { id, .. }
            | Self::PatStruct { id, .. }
            | Self::PatTuple { id, .. }
            | Self::PatArray { id, .. }
            | Self::PatLit { id, .. }
            | Self::PatOr { id, .. }
            | Self::PatCompare { id, .. } => *id,
        }
    }

    /// Returns the 1-based start position of this pattern
    #[must_use]
    pub const fn pos(&self) -> Pos {
        match self {
            Self::PatWildcard { pos, .. }
            | Self::PatName { pos, .. }
            | Self::PatCtor { pos, .. }
            | Self::PatStruct { pos, .. }
            | Self::PatTuple { pos, .. }
            | Self::PatArray { pos, .. }
            | Self::PatLit { pos, .. }
            | Self::PatOr { pos, .. }
            | Self::PatCompare { pos, .. } => *pos,
        }
    }
}

/// A call written as a tagged template has the template's parts as its first argument
#[must_use]
pub fn is_tagged_arguments(arena: &AstArena, arguments: &[Arg]) -> bool {
    arguments.len() == 2 && matches!(arena[arguments[0].value], Expr::TemplateParts { .. })
}

/// Returns the left-spine child of a binary, call, field, or index expression for iterative traversal
#[must_use]
pub fn find_chain_child(arena: &AstArena, expression: ExprId) -> Option<ExprId> {
    match &arena[expression] {
        Expr::BinaryExpr { left, .. } => Some(*left),
        Expr::CallExpr { data, .. } => Some(data.callee),
        Expr::FieldExpr { target, .. } | Expr::IndexExpr { target, .. } => Some(*target),
        _ => None,
    }
}

/// Walks `find_chain_child` from `root` to collect a left-associated expression spine without recursion
#[must_use]
pub fn collect_chain(arena: &AstArena, root: ExprId) -> Vec<ExprId> {
    let mut links = Vec::new();
    let mut current = root;
    while let Some(next) = find_chain_child(arena, current) {
        links.push(current);
        current = next;
    }
    links
}

const CLONE_RED_ZONE: usize = 64 * 1024;
const CLONE_STACK_SIZE: usize = 1024 * 1024;

impl TypeExpr {
    fn clone_fields(&self) -> Self {
        Self {
            pos: self.pos,
            name: self.name.clone(),
            arguments: self.arguments.clone(),
            is_func: self.is_func,
            result: self.result.clone(),
            effects: self.effects.clone(),
            is_tuple: self.is_tuple,
            result_from: self.result_from.clone(),
            parameter_names: self.parameter_names.clone(),
            typeof_name: self.typeof_name.clone(),
            is_constant: self.is_constant,
        }
    }
}

impl Clone for TypeExpr {
    fn clone(&self) -> Self {
        if self.arguments.is_empty() && self.result.is_none() {
            return self.clone_fields();
        }
        stacker::maybe_grow(CLONE_RED_ZONE, CLONE_STACK_SIZE, || self.clone_fields())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run_on_2mib_stack(work: impl FnOnce() + Send + 'static) {
        let handle = std::thread::Builder::new()
            .stack_size(2 * 1024 * 1024)
            .spawn(work)
            .expect("spawn 2 MiB test thread");
        assert!(handle.join().is_ok(), "2 MiB stack thread panicked");
    }

    #[test]
    fn deep_ast_clone_and_drop_succeed_on_2mib_thread() {
        run_on_2mib_stack(|| {
            let pos = Pos { line: 1, column: 1 };
            let mut arena = AstArena::new();
            let mut expr = arena.alloc_expr(Expr::IntLit {
                id: 0,
                pos,
                text: SmolStr::new_static("1"),
            });
            let mut stmt = arena.alloc_stmt(Stmt::BreakStmt {
                pos,
                label: SmolStr::new_static(""),
            });
            let mut pattern = arena.alloc_pattern(Pattern::PatWildcard { id: 0, pos });
            let mut ty = TypeExpr {
                pos,
                name: SmolStr::new_static("int"),
                ..TypeExpr::default()
            };

            for index in 1..=2500 {
                let right = arena.alloc_expr(Expr::IntLit {
                    id: index + 10_000,
                    pos,
                    text: SmolStr::new_static("1"),
                });
                expr = arena.alloc_expr(Expr::BinaryExpr {
                    id: index,
                    pos,
                    operator: SmolStr::new_static("+"),
                    left: expr,
                    right,
                });
                let condition = arena.alloc_expr(Expr::BoolLit {
                    id: index + 20_000,
                    pos,
                    value: true,
                });
                stmt = arena.alloc_stmt(Stmt::IfStmt(Box::new(IfStmtData {
                    pos,
                    condition,
                    then: Block::default(),
                    or_else: Some(stmt),
                })));
                pattern = arena.alloc_pattern(Pattern::PatArray {
                    id: index + 30_000,
                    pos,
                    elements: Box::default(),
                    rest: Some(pattern),
                });
                ty = TypeExpr {
                    pos,
                    is_func: true,
                    result: Some(Box::new(ty)),
                    ..TypeExpr::default()
                };
            }

            let cloned_arena = arena.clone();
            let cloned_ty = ty.clone();
            assert_eq!(cloned_arena[expr].id(), 2500, "cloned expr root id");
            assert_eq!(cloned_arena[pattern].id(), 32500, "cloned pattern root id");
            assert!(cloned_ty.is_func, "cloned type root kind");
            assert!(
                matches!(cloned_arena[stmt], Stmt::IfStmt(_)),
                "cloned stmt root kind"
            );

            drop(cloned_arena);
            drop(arena);
            drop(cloned_ty);
            drop(ty);
        });
    }

    #[test]
    fn parsed_2000_link_chain_clones_and_drops_on_2mib_thread() {
        run_on_2mib_stack(|| {
            let mut source = String::from("async function chain(): int {\n  return 1");
            for _ in 0..2000 {
                source.push_str(" + 1");
            }
            source.push_str("\n}\n");
            let parsed = crate::parser::parse(&source, 0).expect("2000-link chain parses");
            let cloned_file = (*parsed.file).clone();
            assert_eq!(
                cloned_file.declarations.len(),
                1,
                "cloned file declaration count"
            );
            drop(cloned_file);
            drop(parsed);
        });
    }

    #[test]
    fn ast_node_sizes_stay_within_cache_budget() {
        let expr_size = size_of::<Expr>();
        let stmt_size = size_of::<Stmt>();
        let pattern_size = size_of::<Pattern>();
        println!("sizes: Expr={expr_size}B Stmt={stmt_size}B Pattern={pattern_size}B");
        assert!(expr_size <= 48, "Expr={expr_size}");
        assert!(stmt_size <= 48, "Stmt={stmt_size}");
        assert!(pattern_size <= 48, "Pattern={pattern_size}");
    }
}

//! The checker context (`check/check.nra`)
//!
//! One [`Checker`] holds declaration tables, per-module scopes and per-body results
//! After the declare pass, [`DeclaredPackage`] freezes the declaration view behind `Arc` so
//! downstream queries and parallel body checks can share immutable declaration state

use std::fmt::Write as _;
use std::sync::Arc;

use nox_project::modules::SourceModule;
use nox_syntax::arena::{AstArena, ExprId, PatId};
use nox_syntax::ast::{
    Arg, Block, ConstDecl, Decl, Expr, FieldInit, FuncDecl, ImportDecl, NodeId, Param, Pattern,
    Pos, SourceFacts, TypeExpr, create_empty_facts,
};
use nox_syntax::fixes::{Fix, create_edit, create_fix, insert_at, move_column};
use nox_syntax::idcheck::{collect_block_ids, collect_expression_ids, collect_func_ids};
use nox_syntax::lexer::TokenKind;
use smol_str::SmolStr;
use xxhash_rust::xxh3::Xxh3;

use crate::check::typeuses::write_type_uses;
use crate::collections::{Map, Set, Table};
use crate::driver::buildtarget::{
    BuildTarget, DroppedRange, TargetRequirement, create_unknown_target,
};
use crate::std::builtins::Registry;
use crate::std::stdlib::shared_std_registry;
use crate::types::{
    AliasInfo, DistinctInfo, EnumInfo, Field, GenericInfo, ImplInfo, ImplRef, MapKeyCheck,
    ParamInfo, PointerCheck, StructInfo, TraitInfo, Type, TypeTraits, find_fixed_length,
    find_lane_size, format_vector_name, is_boxed_enum, is_integer, plain_type_key, type_key,
};

/// Top-level constant resolution state: not started yet
pub const CONST_NEW: i32 = 0;
/// Top-level constant resolution state: currently resolving (cycle guard)
pub const CONST_BUSY: i32 = 1;
/// Top-level constant resolution state: resolved
pub const CONST_DONE: i32 = 2;

/// Values larger than this many bytes are passed to functions by pointer
const POINTER_PARAMETER_LIMIT: i64 = 16;

/// The most bytes one `FixedArray` value may take
pub const FIXED_ARRAY_SIZE_LIMIT: i64 = 1_048_576;

/// Sizes stop growing here so arithmetic never overflows `i64`
const SATURATED_SIZE: i64 = 1_099_511_627_776;

/// Payloads up to this many bytes are stored inline in the enum value
const INLINE_PAYLOAD_LIMIT: i64 = 32;

/// The names one module sees: its own declarations, imported names, and prelude types
#[derive(Clone, Debug)]
pub struct ModScope {
    /// Canonical module path (such as `"std/string"`)
    pub path: SmolStr,
    /// Source file path used in diagnostics
    pub file: SmolStr,
    /// Whether this scope originates from parsed Narra source
    pub is_source: bool,
    /// AST arena owning nodes declared in this module
    pub arena: Arc<AstArena>,
    /// Import declarations written in this module
    pub imports: Arc<[ImportDecl]>,
    /// Top-level declarations in this module
    pub declarations: Arc<[Decl]>,
    /// Exported declaration name mapped to its index in `declarations`
    pub exports: Map<SmolStr, usize>,
    /// Visible concrete types keyed by local name
    pub types: Map<SmolStr, Type>,
    /// Visible generic declarations keyed by local name (`Checker.generics` index)
    pub generics: Map<SmolStr, i32>,
    /// Visible type aliases keyed by local name (`Checker.aliases` index)
    pub aliases: Map<SmolStr, i32>,
    /// Visible functions keyed by local name (`Checker.functions` index)
    pub functions: Map<SmolStr, i32>,
    /// Visible constants keyed by local name (`Checker.consts` index)
    pub consts: Map<SmolStr, i32>,
    /// Visible traits keyed by local name (`Checker.traits` index)
    pub traits: Map<SmolStr, i32>,
    /// Module import alias mapped to canonical module path
    pub modules: Map<SmolStr, SmolStr>,
    /// Imported symbol name mapped to the scope index supplying it
    pub imported: Map<SmolStr, i32>,
    /// Source metadata extracted during parsing
    pub facts: Arc<SourceFacts>,
}

/// The entry function of one binary (`func_index == -1` when unresolved)
#[derive(Clone, Debug)]
pub struct EntryInfo {
    /// Binary name from the package manifest
    pub binary: SmolStr,
    /// Index into `Checker.functions`, or `-1` when unresolved
    pub func_index: i32,
}

/// Module and function name a binary's entry targets, known before bodies run
#[derive(Clone, Debug)]
pub struct EntryTarget {
    /// Canonical module path containing the entry function
    pub module: SmolStr,
    /// Exported entry function name
    pub name: SmolStr,
}

/// A top-level function declaration and resolved signature
#[derive(Clone, Debug)]
pub struct FuncInfo {
    /// Declared function name (or digit-prefixed unique name for `implement` members)
    pub name: SmolStr,
    /// Owning module path
    pub module: SmolStr,
    /// Declaring scope index into `Checker.scopes`
    pub scope: i32,
    /// Raw AST function declaration
    pub declaration: Arc<FuncDecl>,
    /// Indices into `Checker.parameters` for generic type and const parameters
    pub type_parameters: Vec<i32>,
    /// Resolved return type
    pub result: Type,
    /// Implementing target type for `implement` members, or `None` for free functions
    pub self_type: Option<Type>,
}

/// A written use of a constrained struct or enum waiting for `flush_type_bounds`
#[derive(Clone, Debug)]
pub struct TypeBoundCheck {
    /// Source position of the written generic type
    pub pos: Pos,
    /// Index into `Checker.generics`
    pub generic: i32,
    /// Written type arguments to check against bounds
    pub arguments: Vec<Type>,
    /// Source file containing the written type
    pub file: String,
}

/// A written `Dynamic<Trait>` waiting for `flush_dynamic_traits`
#[derive(Clone, Debug)]
pub struct DynamicTraitUse {
    /// Source position where `Dynamic<Trait>` was written
    pub pos: Pos,
    /// Index into `Checker.traits`
    pub trait_index: i32,
    /// Source file containing the written type
    pub file: String,
}

/// A top-level constant declaration
#[derive(Clone, Debug)]
pub struct ConstInfo {
    /// Declared constant name
    pub name: SmolStr,
    /// Owning module path
    pub module: SmolStr,
    /// Declaring scope index into `Checker.scopes`
    pub scope: i32,
    /// Raw AST constant declaration
    pub declaration: Arc<ConstDecl>,
    /// Explicit type annotation once resolved
    pub declared_type: Option<Type>,
    /// Resolution state (`CONST_NEW`, `CONST_BUSY`, or `CONST_DONE`)
    pub state: i32,
    /// Inferred initializer type once checked
    pub value_type: Option<Type>,
}

/// What a name or call resolves to, recorded per checked body by node id
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ref {
    /// Node does not yet refer to a resolved symbol
    Unresolved,
    /// Local variable or parameter indexed into `BodyInfo.locals`
    Local(i32),
    /// Top-level constant indexed into `Checker.consts`
    Const(i32),
    /// User-defined function indexed into `Checker.functions`
    Function(i32),
    /// Standard-library builtin indexed into `Registry.functions`
    Builtin(i32),
    /// Local narrowed to an enum variant `(local, variant)`
    Narrow(i32, i32),
    /// Enum variant constructor `(enum_index, variant_index)`
    Constructor(i32, i32),
    /// Trait method implementation `(impl_block, method_index)`
    Implementation(i32, i32),
    /// Method on a trait type parameter or `Dynamic<Trait>` (`trait_index`)
    TraitFunction(i32),
    /// Distinct type wrapper or helper call (`distinct_index`)
    Distinct(i32),
    /// Call performed through a first-class function value
    Value,
    /// Constant generic parameter reference `(value, is_signed)`
    ConstantParameter(i64, bool),
}

/// A resolved trait function ref also tracks its method name
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BodyRef {
    /// Node does not yet refer to a resolved symbol
    Unresolved,
    /// Local variable or parameter indexed into `BodyInfo.locals`
    Local(i32),
    /// Top-level constant indexed into `Checker.consts`
    Const(i32),
    /// User-defined function indexed into `Checker.functions`
    Function(i32),
    /// Standard-library builtin indexed into `Registry.functions`
    Builtin(i32),
    /// Local narrowed to an enum variant `(local, variant)`
    Narrow(i32, i32),
    /// Enum variant constructor `(enum_index, variant_index)`
    Constructor(i32, i32),
    /// Trait method implementation `(impl_block, method_index)`
    Implementation(i32, i32),
    /// Method on a trait type parameter or `Dynamic<Trait>` `(trait_index, method_name)`
    TraitFunction(i32, Box<SmolStr>),
    /// Distinct type wrapper or helper call (`distinct_index`)
    Distinct(i32),
    /// Call performed through a first-class function value
    Value,
    /// Constant generic parameter reference `(value, is_signed)`
    ConstantParameter(i64, bool),
}

const _: () = assert!(size_of::<BodyRef>() == 16, "BodyRef must stay 16 bytes");

/// One function in `Program.Funcs` emission order
#[expect(
    clippy::enum_variant_names,
    reason = "matches upstream Narra check/check.nra enum variant names"
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProgramFunc {
    /// Non-generic function indexed into `Checker.functions`
    PlainFunc(i32),
    /// Monomorphized generic function instance indexed into `Checker.instance_list`
    InstanceFunc(i32),
    /// Trait implementation method `(impl_block, method_index)`
    ImplFunc(i32, i32),
}

/// Origin kind of a local binding affecting mutation and borrow rules
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BindingKind {
    /// Ordinary `let` or `const` local binding
    Plain,
    /// Binding introduced by a `match` or `if is` pattern
    Pattern,
    /// Binding introduced by a `for` loop header
    Loop,
    /// Binding introduced by destructuring assignment
    Destructured,
    /// Reference-like binding allowing contents mutation
    Reference,
}

/// Active loop borrow tracked to prevent invalidating an iterated collection
#[derive(Clone, Debug)]
pub struct LoopBorrow {
    /// Borrowed root local index in `BodyInfo.locals`
    pub local: i32,
    /// Field path traversed from `local` to the iterated collection
    pub path: Vec<SmolStr>,
    /// Formatted description of the borrowed expression for diagnostics
    pub source: String,
    /// Loop variable name borrowing from `source`
    pub name: SmolStr,
}

/// Metadata for one local variable or parameter inside a checked body
#[derive(Clone, Debug)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "faithful 1:1 port of upstream LocalInfo fields"
)]
pub struct LocalInfo {
    /// Declared variable or parameter name
    pub name: SmolStr,
    /// Resolved type of the local binding
    pub local_type: Type,
    /// Whether the binding was declared `mutable`
    pub is_mutable: bool,
    /// Whether the binding is a function or arrow parameter
    pub param: bool,
    /// Declaration source position
    pub pos: Pos,
    /// Whether this function-typed parameter may not escape its callee
    pub no_escape: bool,
    /// Whether the binding has been read at least once
    pub used: bool,
    /// Source position of the binding identifier itself
    pub name_pos: Pos,
    /// Whether the binding came from shorthand syntax
    pub shorthand: bool,
    /// Source positions where the binding is written to
    pub writes: Vec<Pos>,
    /// Line number of the introducing `let`/`const` keyword
    pub let_line: i32,
    /// Column number of the introducing `let`/`const` keyword
    pub let_column: i32,
    /// Whether the binding was assigned after initialization
    pub assigned: bool,
    /// Origin kind governing mutability of contents
    pub binding: BindingKind,
    /// Source description when bound by a `for` loop
    pub loop_source: String,
    /// Whether a `for` loop iterates over the contents of this local
    pub loop_contents: bool,
    /// Unique local sequence number within the checker
    pub number: i32,
    /// Lexical block depth where the binding was declared
    pub depth: i32,
}

/// A name bound in a block scope and the `BodyInfo.locals` index it replaced (-1 for none)
#[derive(Clone, Debug)]
pub struct ScopeBinding {
    /// Bound identifier or internal narrowing/fact key
    pub name: SmolStr,
    /// Previous value in `Checker.local_names`, or `-1` for none
    pub previous: i64,
}

/// Closure metadata for one arrow expression or async block
#[derive(Clone, Debug)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "faithful 1:1 port of upstream ClosureInfo fields"
)]
pub struct ClosureInfo {
    /// AST node ID of the arrow or async block expression
    pub node_id: NodeId,
    /// Whether the closure is known not to escape its call frame
    pub stack: bool,
    /// Captured outer local indices
    pub captures: Vec<i32>,
    /// Captured outer local indices passed by reference
    pub ref_captures: Vec<i32>,
    /// Whether the closure mutates any captured outer local
    pub writes_captured: bool,
    /// Whether this closure represents an `async` task body
    pub is_task: bool,
    /// Whether the task closure expects freshly moved values
    pub expects_fresh: bool,
    /// Whether call-site type hints were supplied for this arrow
    pub has_hint: bool,
    /// Optional hinted parameter types from the enclosing call
    pub hint_parameters: Vec<Option<Type>>,
    /// Optional hinted return type from the enclosing call
    pub hint_result: Option<Type>,
    /// Shared-effect parameter index hinted by the enclosing call, or `-1`
    pub hint_shared: i32,
}

/// Saved arrow nesting depth and closure index pushed while checking an arrow body
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArrowContext {
    /// Outer block scope depth when the arrow began
    pub outer_depth: i32,
    /// Index into `BodyInfo.closures`
    pub closure: i32,
}

/// AST root that owns a checked [`BodyInfo`]
#[expect(
    clippy::enum_variant_names,
    reason = "matches upstream Narra check/check.nra enum variant names"
)]
#[derive(Clone, Debug)]
pub enum BodyRoot {
    /// Top-level function or method declaration
    RootFunc(Arc<FuncDecl>),
    /// Standalone block root (such as a test or module block)
    RootBlock(Arc<AstArena>, Arc<Block>),
    /// Standalone expression root (such as a constant initializer or default)
    RootExpr(Arc<AstArena>, ExprId),
}

/// Per-body type, symbol ref, local, and closure tables indexed by `node_id - first`
#[derive(Clone, Debug)]
pub struct BodyInfo {
    /// Owning module path
    pub module: SmolStr,
    /// Body category label (`"func"`, `"impl"`, `"const"`, `"default"`, etc)
    pub kind: SmolStr,
    /// Human-readable body name for dumps and diagnostics
    pub name: String,
    /// Concrete type arguments when this body is a generic instantiation
    pub type_arguments: Vec<Type>,
    /// AST arena owning the body's nodes
    pub arena: Arc<AstArena>,
    /// Root AST declaration, block, or expression
    pub root: BodyRoot,
    /// First AST node ID in this body's dense table range
    pub first: NodeId,
    /// Resolved node types indexed by `node_id - first`
    pub types: Table<Option<Type>>,
    /// Resolved symbol references indexed by `node_id - first`
    pub refs: Table<BodyRef>,
    /// Local indices declared at pattern/binding nodes indexed by `node_id - first`
    pub declared: Table<i32>,
    /// Local variables and parameters allocated in this body
    pub locals: Table<LocalInfo>,
    /// Error count emitted while checking this body
    pub error_count: usize,
    /// Closures and task blocks nested within this body
    pub closures: Table<ClosureInfo>,
    /// Maps arrow/async AST node IDs to indices in `closures`
    pub closure_index: Map<NodeId, i32>,
    /// Active stack of enclosing arrow contexts during checking
    pub arrows: Vec<ArrowContext>,
    /// Current nesting depth into `arrows`
    pub arrow_depth: usize,
    /// Node ID permitted to read a non-escaping parameter directly as callee
    pub allowed_id: NodeId,
    /// Maps call node IDs to monomorphized generic instance indices
    pub instance_refs: Map<NodeId, i32>,
    /// Concrete `Self` type recorded on trait-method call nodes
    pub trait_self: Map<NodeId, Type>,
    /// Resolved field index recorded on tuple indexing nodes
    pub tuple_indexes: Map<NodeId, i32>,
}

/// Dispatch trait breaking module cycles below the expression checker
pub trait Walker {
    /// Checks an expression node with optional expected type `want`
    fn check_expression(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        expr_id: ExprId,
        want: Option<&Type>,
    ) -> Type;
    /// Checks every statement in `block`
    fn check_block(&self, checker: &mut Checker, arena: &AstArena, block: &Block);
    /// Resolves a pattern against `value_type` and binds declared locals
    fn resolve_pattern(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        pat_id: PatId,
        value_type: &Type,
    );
    /// Checks a pattern-based expression such as `match` or `is`
    fn check_patterns(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        expr_id: ExprId,
        want: Option<&Type>,
    ) -> Type;
    /// Checks a map literal expression
    fn check_map_literal(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        expr_id: ExprId,
        want: Option<&Type>,
    ) -> Type;
    /// Checks a tuple literal expression
    fn check_tuple(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        pos: Pos,
        elements: &[ExprId],
        want: Option<&Type>,
    ) -> Type;
    /// Checks a struct literal containing a spread expression
    #[expect(clippy::too_many_arguments, reason = "matches checkSpread signature")]
    fn check_spread(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        pos: Pos,
        type_name: &str,
        fields: &[FieldInit],
        spread: ExprId,
        want: Option<&Type>,
    ) -> Type;
    /// Checks indexing into a `Map` expression
    fn check_map_index(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        node_id: NodeId,
        index: ExprId,
        map_key: &Type,
        map_value: &Type,
    ) -> Type;
    /// Checks a call expression
    #[expect(clippy::too_many_arguments, reason = "matches checkCall signature")]
    fn check_call(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        node_id: NodeId,
        pos: Pos,
        callee: ExprId,
        arguments: &[Arg],
        want: Option<&Type>,
    ) -> Type;
    /// Checks a zero-argument enum variant constructor reference, if matched
    fn check_constructor_name(
        &self,
        checker: &mut Checker,
        node_id: NodeId,
        pos: Pos,
        enum_name: &str,
        name: &str,
        want: Option<&Type>,
    ) -> Option<Type>;
    /// Checks a block expression node
    fn check_block_expression(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        expr_id: ExprId,
        want: Option<&Type>,
    ) -> Type;
    /// Checks a block used directly as an expression value
    fn check_block_body(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        pos: Pos,
        block: &Block,
        want: Option<&Type>,
    ) -> Type;
    /// Checks an arrow function expression
    fn check_arrow(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        expr_id: ExprId,
        want: Option<&Type>,
    ) -> Type;
    /// Checks a specialized stdlib builtin call
    #[expect(clippy::too_many_arguments, reason = "matches checkStdCall signature")]
    fn check_std_call(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        pos: Pos,
        arguments: &[Arg],
        name: &str,
        kind: &str,
        want: Option<&Type>,
    ) -> Type;
    /// Verifies that `got` satisfies optional expected type `want`
    fn expect_type(&self, checker: &mut Checker, pos: Pos, want: Option<&Type>, got: &Type);
    /// Checks an arrow or async call argument using parameter/return hints
    fn check_arrow_argument(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        argument: ExprId,
        hint_parameters: &[Type],
        hint_result: Option<&Type>,
    ) -> Type;
    /// Checks an index expression against a `FixedArray` length
    fn check_fixed_index(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        array_type: &Type,
        index: ExprId,
    );
    /// Checks a call to `Async.next` on a stream generator
    fn check_stream_next(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        pos: Pos,
        arguments: &[Arg],
        name: &str,
    ) -> Type;
    /// Rejects overlapping mutable and aliased call arguments
    fn check_exclusive(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        arguments: &[Arg],
        mutables: &[usize],
    );
    /// Validates a single argument passed to a `mutable` parameter
    fn check_mutable_argument(&self, checker: &mut Checker, arena: &AstArena, value: ExprId);
    /// Rejects passing a local mutably alongside a closure capturing it
    fn check_borrowed(&self, checker: &mut Checker, arena: &AstArena, arguments: &[Arg]);
    /// Checks arguments without expected types after an invalid callee error
    fn check_arguments_loosely(&self, checker: &mut Checker, arena: &AstArena, arguments: &[Arg]);
    /// Checks a call with a fixed parameter list and return type
    #[expect(
        clippy::too_many_arguments,
        reason = "matches checkFixedCall signature"
    )]
    fn check_fixed_call(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        pos: Pos,
        arguments: &[Arg],
        name: &str,
        parameters: &[Type],
        result: &Type,
    ) -> Type;
}

/// One instantiated generic function queued for body checking
#[derive(Clone, Debug)]
pub struct FuncInstance {
    /// Index into `Checker.functions` for the generic declaration
    pub func_index: i32,
    /// Scope index owning the generic function
    pub scope: i32,
    /// Type parameter substitutions applied to this instance
    pub environment: Map<SmolStr, Type>,
    /// Concrete type arguments in declaration order
    pub type_arguments: Vec<Type>,
    /// Substituted parameter types
    pub parameters: Vec<Type>,
    /// Substituted return type
    pub result: Type,
}

/// Diagnostic emitted by the checker before formatting or JSON export
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckError {
    /// Diagnostic code (such as `"E0203"`)
    pub code: String,
    /// Source file path
    pub file: String,
    /// Source position where the error occurred
    pub pos: Pos,
    /// Human-readable error message
    pub message: String,
    /// Optional quick fixes attached to this error
    pub fixes: Vec<Fix>,
}

/// Active block-expression context used for `return`/`break` validation
#[derive(Clone, Debug)]
pub struct BlockContext {
    /// Expected result type of the enclosing block expression
    pub result: Option<Type>,
    /// Number of return statements seen in this block
    pub returns: i32,
    /// Loop nesting depth at entry to the block
    pub loops: i32,
    /// Active loop labels visible inside the block
    pub labels: Vec<SmolStr>,
    /// Whether the block appears in a conditional context
    pub cond: bool,
    /// Whether an error was already reported for this block
    pub reported: bool,
}

/// Computed C struct or enum layout size and alignment in bytes
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CLayout {
    /// Total byte size, saturated at `SATURATED_SIZE`
    pub size: i64,
    /// Required byte alignment
    pub align: i64,
}

/// Recorded assignment or call passing a generator where effect compatibility must hold
#[derive(Clone, Debug)]
pub struct GeneratorUse {
    /// Source position of the use
    pub pos: Pos,
    /// Source file containing the use
    pub file: String,
    /// Expected generator type
    pub want: Type,
    /// Actual generator type provided
    pub got: Type,
}

/// Recorded store of a function value into a typed location for post-pass effect checks
#[derive(Clone, Debug)]
pub struct FunctionStore {
    /// Source position of the store
    pub pos: Pos,
    /// Source file containing the store
    pub file: String,
    /// Index into `Checker.bodies` containing the store
    pub body: i32,
    /// Expected function type
    pub want: Type,
    /// Actual function type stored
    pub got: Type,
}

/// Saved per-body checker state pushed while checking nested bodies
#[derive(Clone, Debug)]
pub struct BodyState {
    /// Active `Checker.bodies` index
    pub body: i32,
    /// Active name-to-local (or internal key) map
    pub local_names: Map<SmolStr, i64>,
    /// Undo log entries for lexical scope bindings
    pub scope_undo: Table<ScopeBinding>,
    /// Current logical length of `scope_undo`
    pub scope_undo_count: i32,
    /// Starting `scope_undo_count` per lexical scope depth
    pub scope_starts: Table<i32>,
    /// Current lexical block depth
    pub scope_depth: i32,
    /// Expected return type of the body
    pub result_type: Type,
    /// Current loop nesting depth
    pub loops: i32,
    /// Stack of active loop labels
    pub labels: Vec<SmolStr>,
    /// Stack of active block-expression contexts
    pub blocks: Vec<BlockContext>,
    /// Active generic type parameter bindings
    pub environment: Map<SmolStr, Type>,
    /// Active `Checker.functions` index, or `-1`
    pub function_index: i32,
    /// Whether the body is a generator (`function*`)
    pub generator: bool,
    /// Whether the body is `async`
    pub async_body: bool,
}

/// Compile-time evaluated value for `@const` functions
#[expect(
    clippy::rc_buffer,
    reason = "uses Arc::make_mut for copy-on-write mutation in consteval"
)]
#[derive(Clone, Debug)]
pub enum ConstValue {
    /// Unit / `void` value
    Unit,
    /// 64-bit integer bit pattern
    Integer(i64),
    /// 64-bit floating-point value
    Float(f64),
    /// Boolean value
    Boolean(bool),
    /// Unicode scalar value
    Character(char),
    /// UTF-8 string value
    Text(String),
    /// Array or fixed-array elements
    Items(Arc<Vec<Self>>),
    /// Struct or tuple field values in declaration order
    Fields(Arc<Vec<Self>>),
    /// Enum variant tag and payload values
    Variant(i32, Arc<Vec<Self>>),
    /// Ordered map entries and key-to-index lookup table
    Entries {
        /// Keys in insertion order
        keys: Arc<Vec<Self>>,
        /// Values aligned with `keys`
        values: Arc<Vec<Self>>,
        /// Serialized key mapped to slot index in `keys`/`values`
        positions: Arc<Map<String, usize>>,
    },
    /// Integer range triple `(start, end, step)`
    Span {
        /// Inclusive start value
        start: i64,
        /// Exclusive end value
        end: i64,
        /// Step increment
        step: i64,
    },
    /// Accumulated `StringBuilder` chunks
    Builder(Arc<Vec<String>>),
}

impl PartialEq for ConstValue {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((left, right)) = stack.pop() {
            let matches = match (left, right) {
                (Self::Unit, Self::Unit) => true,
                (Self::Integer(a), Self::Integer(b)) => a == b,
                (Self::Float(a), Self::Float(b)) => a == b,
                (Self::Boolean(a), Self::Boolean(b)) => a == b,
                (Self::Character(a), Self::Character(b)) => a == b,
                (Self::Text(a), Self::Text(b)) => a == b,
                (Self::Items(a), Self::Items(b)) | (Self::Fields(a), Self::Fields(b)) => {
                    Arc::ptr_eq(a, b)
                        || (a.len() == b.len() && {
                            stack.extend(a.iter().zip(b.iter()));
                            true
                        })
                }
                (Self::Variant(t1, a), Self::Variant(t2, b)) => {
                    t1 == t2
                        && (Arc::ptr_eq(a, b)
                            || (a.len() == b.len() && {
                                stack.extend(a.iter().zip(b.iter()));
                                true
                            }))
                }
                (
                    Self::Entries {
                        keys: k1,
                        values: v1,
                        positions: p1,
                    },
                    Self::Entries {
                        keys: k2,
                        values: v2,
                        positions: p2,
                    },
                ) => {
                    (Arc::ptr_eq(k1, k2) && Arc::ptr_eq(v1, v2) && Arc::ptr_eq(p1, p2))
                        || (k1.len() == k2.len() && v1.len() == v2.len() && p1 == p2 && {
                            stack.extend(k1.iter().zip(k2.iter()));
                            stack.extend(v1.iter().zip(v2.iter()));
                            true
                        })
                }
                (
                    Self::Span {
                        start: s1,
                        end: e1,
                        step: st1,
                    },
                    Self::Span {
                        start: s2,
                        end: e2,
                        step: st2,
                    },
                ) => s1 == s2 && e1 == e2 && st1 == st2,
                (Self::Builder(a), Self::Builder(b)) => a == b,
                _ => false,
            };
            if !matches {
                return false;
            }
        }
        true
    }
}

impl Drop for ConstValue {
    fn drop(&mut self) {
        let mut pending = Vec::new();
        drain_const_children(self, &mut pending);
        while let Some(mut next) = pending.pop() {
            drain_const_children(&mut next, &mut pending);
        }
    }
}

fn drain_const_children(value: &mut ConstValue, pending: &mut Vec<ConstValue>) {
    match value {
        ConstValue::Items(children)
        | ConstValue::Fields(children)
        | ConstValue::Variant(_, children) => {
            if let Some(vec) = Arc::get_mut(children) {
                pending.append(vec);
            }
        }
        ConstValue::Entries { keys, values, .. } => {
            if let Some(vec) = Arc::get_mut(keys) {
                pending.append(vec);
            }
            if let Some(vec) = Arc::get_mut(values) {
                pending.append(vec);
            }
        }
        _ => {}
    }
}

/// Parsed `ensures` contract patterns and integer bounds attached to a function or body
#[derive(Clone, Debug)]
pub struct ResultContract {
    /// AST arena owning `patterns`
    pub arena: Arc<AstArena>,
    /// Contract patterns checked against returned values
    pub patterns: Vec<PatId>,
    /// Constant integer bounds keyed by pattern node ID
    pub bounds: Map<NodeId, i64>,
}

/// One parsed `requires` constraint on a function parameter
#[derive(Clone, Debug)]
pub struct Requirement {
    /// Zero-based index of the constrained parameter
    pub parameter: i32,
    /// Comparison operator string (such as `">="` or `"!="`)
    pub comparison: SmolStr,
    /// Constant integer bound when comparing against a literal
    pub bound: i64,
    /// Textual form of the bound for diagnostics
    pub bound_text: String,
    /// Disjunction clause index grouping conjunctive terms
    pub clause: i32,
    /// Index of the compared second parameter, or `-1` for constant bounds
    pub other: i32,
}

/// Proven interval and constant facts for one argument passed to a contracted call
#[derive(Clone, Copy, Debug)]
pub struct ContractArgument {
    /// Source position of the argument expression
    pub pos: Pos,
    /// Proven inclusive lower bound
    pub low: i64,
    /// Proven inclusive upper bound
    pub high: i64,
    /// Whether the argument is known to be nonzero
    pub nonzero: bool,
    /// Whether the argument evaluated to an exact constant
    pub constant: bool,
    /// Constant value when `constant` is true
    pub value: i64,
}

/// Recorded call to a function with `requires` preconditions waiting for verification
#[derive(Clone, Debug)]
pub struct ContractCall {
    /// Source file containing the call site
    pub file: String,
    /// Index into `Checker.functions` for the callee
    pub func_index: i32,
    /// Fact summaries for each call argument
    pub arguments: Vec<ContractArgument>,
    /// Proven pairwise relational flags between arguments
    pub relations: Vec<i32>,
}

/// Function type expression paired with the scope index in which it was written
#[derive(Clone, Debug)]
pub struct WrittenFunctionType {
    /// Scope index into `Checker.scopes`
    pub scope: i32,
    /// Written function type AST node
    pub ty: TypeExpr,
}

/// Immutable declaration snapshot produced after the declare phase (`Send + Sync`)
#[derive(Clone, Debug)]
pub struct DeclaredPackage {
    /// Shared checker holding declaration tables after declaration checking
    pub checker: Arc<Checker>,
    /// Per-module interface xxh3 hashes keyed by canonical module path
    pub interface_hashes: Map<SmolStr, u64>,
}

impl DeclaredPackage {
    /// Returns the cached interface hash for `module_path`, if present
    #[must_use]
    pub fn interface_hash(&self, module_path: &str) -> Option<u64> {
        self.interface_hashes.get(module_path).copied()
    }
}

/// Full semantic checker state across declaration, body, contract, and effect passes
#[derive(Clone, Debug)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "faithful 1:1 port of upstream Checker fields"
)]
pub struct Checker {
    /// Table of declared structs, generic struct instances, and tuples
    pub structs: Table<StructInfo>,
    /// Table of declared enums and generic enum instances
    pub enums: Table<EnumInfo>,
    /// Table of `distinct type` declarations
    pub distincts: Table<DistinctInfo>,
    /// Table of `type` alias declarations
    pub aliases: Table<AliasInfo>,
    /// Table of generic type and const parameters
    pub parameters: Table<ParamInfo>,
    /// Table of generic struct and enum declarations
    pub generics: Table<GenericInfo>,
    /// Table of top-level functions and `implement` members
    pub functions: Table<FuncInfo>,
    /// Table of top-level `const` declarations
    pub consts: Table<ConstInfo>,
    /// Memoized generic instantiations keyed by canonical instance key
    pub instances: Map<String, Type>,
    /// Display alias names recorded per canonical type key
    pub alias_names: Map<String, SmolStr>,
    /// Instantiated generic types queued for finish checks
    pub instance_types: Vec<Type>,
    /// Concrete types gathered for layout and emission ordering
    pub concrete: Vec<Type>,
    /// Module scopes (`0` is prelude)
    pub scopes: Table<ModScope>,
    /// Index into `scopes` for the active module
    pub current: i32,
    /// Active generic type parameter bindings
    pub environment: Map<SmolStr, Type>,
    /// Resolved parameter types indexed by `Param.id`
    pub param_types: Table<Type>,
    /// Monotonic counter assigning unique numbers to local bindings
    pub local_count: i32,
    /// Table of declared traits
    pub traits: Table<TraitInfo>,
    /// Table of trait conformance metadata per type
    pub type_traits: Table<TypeTraits>,
    /// Maps `"<module>|<name>"` to an index in `type_traits`
    pub type_trait_index: Map<String, i32>,
    /// Trait bound indices keyed by `Checker.parameters` index
    pub bounds: Map<i32, Vec<i32>>,
    /// Active recursion guards during type/alias resolution
    pub busy: Map<String, bool>,
    /// Active `typeof` resolution chain formatted for cycle errors
    pub typeof_chain: String,
    /// Named type parameters visible while checking a function signature
    pub signature_names: Map<SmolStr, Type>,
    /// Table of checked `implement` blocks
    pub implementations: Table<ImplInfo>,
    /// Maps implementation method keys to `(block, index)` references
    pub impl_functions: Map<String, ImplRef>,
    /// Deferred `Map` key trait checks
    pub map_keys: Vec<MapKeyCheck>,
    /// Deferred `Ptr<T>` element layout checks
    pub pointer_elements: Vec<PointerCheck>,
    /// Deferred generic type-bound checks
    pub type_bounds: Vec<TypeBoundCheck>,
    /// Deferred `Dynamic<Trait>` validity checks
    pub dynamic_traits: Vec<DynamicTraitUse>,
    /// Collected semantic diagnostics in emission order
    pub errors: Vec<CheckError>,
    /// Deduplication keys for emitted diagnostics
    pub error_keys: Set<String>,
    /// Maps quick-fix span keys to the index of the error currently owning that fix
    pub fix_owners: Map<String, usize>,
    /// Concrete types ordered topologically by dependency
    pub order: Vec<Type>,
    /// Per-enum flags indicating heap-boxed representation
    pub heap_enums: Table<bool>,
    /// Per-struct flags indicating reference-counted contents
    pub counted_structs: Table<bool>,
    /// Per-enum flags indicating reference-counted contents
    pub counted_enums: Table<bool>,
    /// Cached C layouts indexed by struct index
    pub struct_layouts: Table<CLayout>,
    /// Cached C layouts indexed by enum index
    pub enum_layouts: Table<CLayout>,
    /// Shared standard-library builtin registry
    pub registry: Arc<Registry>,
    /// Maps canonical module paths to indices in `scopes`
    pub scope_index: Map<SmolStr, i32>,
    /// Name of the package being checked
    pub package_name: SmolStr,
    /// Whether the package is a single-file program
    pub single: bool,
    /// Dependency package names declared in the manifest
    pub dependency_names: Set<SmolStr>,
    /// Internal runtime std modules required by checked code
    pub used: Vec<SmolStr>,
    /// Whether thread support is used by the program
    pub threads: bool,
    /// Resolved binary entry functions
    pub entries: Vec<EntryInfo>,
    /// Target module and function names for each binary entry
    pub entry_targets: Vec<EntryTarget>,
    /// Whether the checker is currently inside body checking
    pub checking_bodies: bool,
    /// Generic parameter default indices queued for checking
    pub pending_defaults: Vec<i32>,
    /// Default parameter indices whose check already failed
    pub failed_defaults: Set<i32>,
    /// AST node IDs already prechecked during default resolution
    pub prechecked: Set<NodeId>,
    /// Generic instance default indices queued for checking
    pub pending_instance_defaults: Vec<i32>,
    /// Table of checked function, block, and expression bodies
    pub bodies: Table<BodyInfo>,
    /// Index into `bodies` currently being checked, or `-1` outside a body
    pub body: i32,
    /// Active lexical map of local names and internal narrowing/fact keys
    pub local_names: Map<SmolStr, i64>,
    /// Undo stack entries for `local_names`
    pub scope_undo: Table<ScopeBinding>,
    /// Logical length of `scope_undo`
    pub scope_undo_count: i32,
    /// Saved `scope_undo_count` per lexical scope depth
    pub scope_starts: Table<i32>,
    /// Current lexical block scope depth
    pub scope_depth: i32,
    /// Expected return type of the active body
    pub result_type: Type,
    /// Whether return-type inference is active for the current arrow body
    pub inferring: bool,
    /// Current loop nesting depth
    pub loops: i32,
    /// Line of the active `for` loop source expression
    pub for_source_line: i32,
    /// Column of the active `for` loop source expression
    pub for_source_column: i32,
    /// Stack of active loop labels
    pub labels: Vec<SmolStr>,
    /// Stack of active block-expression contexts
    pub blocks: Vec<BlockContext>,
    /// Whether checking is currently inside a `test` block
    pub in_test: bool,
    /// Index into `functions` for the active body, or `-1`
    pub function_index: i32,
    /// Whether the active body is a synchronous generator
    pub generator: bool,
    /// Whether the active body is `async`
    pub async_body: bool,
    /// Deferred generator effect compatibility checks
    pub generator_uses: Vec<GeneratorUse>,
    /// Deferred function-value store compatibility checks
    pub function_stores: Vec<FunctionStore>,
    /// Whether function-type effect checks are relaxed during inference
    pub loose_functions: bool,
    /// Whether `type_string` includes `uses ...` effect clauses
    pub print_effects: bool,
    /// Active callee `functions` index while checking call arguments, or `-1`
    pub callee_index: i32,
    /// AST node ID of the active tagged template values expression, or `-1`
    pub tagged_values: NodeId,
    /// Inferred generator effect lists keyed by [`generator_key`]
    pub generator_effects: Map<String, Vec<SmolStr>>,
    /// Explicit generic type arguments recorded per call node ID
    pub call_type_arguments: Map<NodeId, Vec<TypeExpr>>,
    /// Reordered argument-index mappings for named-argument calls
    pub argument_orders: Map<NodeId, Vec<usize>>,
    /// Effect lists bound to generator effect binders
    pub bound_generators: Table<Vec<SmolStr>>,
    /// Call node IDs associated with bound generator entries
    pub bound_call_ids: Table<NodeId>,
    /// Effect names bound per effect binder slot
    pub bound_names: Table<Vec<SmolStr>>,
    /// AST node ID of the active assignment left-hand side, or `-1`
    pub assigning_id: NodeId,
    /// Active loop borrows preventing mutation of iterated containers
    pub loop_borrows: Vec<LoopBorrow>,
    /// Node IDs already checked for borrow conflicts
    pub borrow_checked: Vec<NodeId>,
    /// AST node ID of a literal currently under unary negation, or `-1`
    pub negated_literal_id: NodeId,
    /// Table of monomorphized generic function instances
    pub instance_list: Table<FuncInstance>,
    /// Maps generic instance keys to indices in `instance_list`
    pub func_instances: Map<String, i32>,
    /// Call-site metadata keyed by generic instance key
    pub instance_calls: Map<String, String>,
    /// Queue of `instance_list` indices awaiting body checking
    pub pending: Vec<i32>,
    /// Next unread offset inside `pending`
    pub pending_next: usize,
    /// Functions recorded in emission order
    pub program_functions: Vec<ProgramFunc>,
    /// Top-level constant indices recorded in emission order
    pub program_consts: Vec<i32>,
    /// Interned concrete composite types keyed by [`plain_type_key`]
    pub composites: Map<String, Type>,
    /// Maps body keys to indices in `bodies`
    pub body_keys: Map<String, i32>,
    /// Whether checked items should be appended to `program_functions`/`program_consts`
    pub program_recorded: bool,
    /// Written function types recorded by canonical key for later validation
    pub written_function_types: Map<String, Vec<WrittenFunctionType>>,
    /// Cached sets of held type keys per container type key
    pub held_type_sets: Map<String, Set<String>>,
    /// Active target configuration for `std/build` and `@target`
    pub build_target: BuildTarget,
    /// Compile-time folded outcomes of `std/build` branch conditions
    pub folded_conditions: Map<NodeId, bool>,
    /// Parsed `requires` constraints keyed by `functions` index
    pub requirements: Map<i32, Vec<Requirement>>,
    /// Deferred precondition checks for calls to contracted functions
    pub contract_calls: Vec<ContractCall>,
    /// `@target` requirements keyed by `functions` index
    pub function_targets: Map<i32, TargetRequirement>,
    /// Source ranges dropped by folded `std/build` branches
    pub dropped_ranges: Vec<DroppedRange>,
    /// Parsed `ensures` contracts keyed by `functions` index
    pub result_contracts: Map<i32, ResultContract>,
    /// Parsed `ensures` contracts keyed by `bodies` index
    pub body_contracts: Map<i32, ResultContract>,
    /// Evaluated compile-time values keyed by `consts` index
    pub const_values: Map<i32, ConstValue>,
}

const _: fn() = || {
    const fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<Checker>();
    assert_send_sync::<DeclaredPackage>();
};

/// Computes the xxh3 hash of a module's declaration surface, omitting non-generic
/// function bodies (matching `lspcache.nra::makeSignature`)
#[must_use]
pub fn module_interface_hash(module: &SourceModule) -> u64 {
    let tokens = &module.parsed.tokens;
    let mut hasher = Xxh3::new();
    if tokens.is_empty() {
        hasher.update(module.parsed.ast.facts.source.as_bytes());
        return hasher.digest();
    }
    let mut body_starts: Set<Pos> = Set::default();
    for declaration in module.parsed.ast.declarations.iter() {
        if let Decl::Func(func_decl) = declaration
            && func_decl.type_parameters.is_empty()
            && let Some(block) = &func_decl.body
        {
            body_starts.insert(block.pos);
        }
    }
    let mut depth: i32 = 0;
    for token in tokens {
        if depth > 0 {
            if token.kind == TokenKind::TokPunct && token.text == "{" {
                depth += 1;
            } else if token.kind == TokenKind::TokPunct && token.text == "}" {
                depth -= 1;
            }
            continue;
        }
        if token.kind == TokenKind::TokPunct
            && token.text == "{"
            && body_starts.contains(&Pos {
                line: token.line,
                column: token.column,
            })
        {
            depth = 1;
            hasher.update(b"{}\n");
            continue;
        }
        hasher.update(token.text.as_bytes());
        hasher.update(b"\n");
    }
    hasher.digest()
}

/// Creates an empty [`Checker`] with `param_types` pre-sized to `ids`
#[must_use]
pub fn new_checker(ids: i32) -> Checker {
    Checker {
        structs: Table::new(),
        enums: Table::new(),
        distincts: Table::new(),
        aliases: Table::new(),
        parameters: Table::new(),
        generics: Table::new(),
        functions: Table::new(),
        consts: Table::new(),
        instances: Map::default(),
        alias_names: Map::default(),
        instance_types: Vec::new(),
        concrete: Vec::new(),
        scopes: Table::new(),
        current: 0,
        environment: Map::default(),
        param_types: Table::filled(Type::TVoid, ids),
        local_count: 0,
        traits: Table::new(),
        type_traits: Table::new(),
        type_trait_index: Map::default(),
        bounds: Map::default(),
        busy: Map::default(),
        typeof_chain: String::new(),
        signature_names: Map::default(),
        implementations: Table::new(),
        impl_functions: Map::default(),
        map_keys: Vec::new(),
        pointer_elements: Vec::new(),
        type_bounds: Vec::new(),
        dynamic_traits: Vec::new(),
        errors: Vec::new(),
        error_keys: Set::default(),
        fix_owners: Map::default(),
        order: Vec::new(),
        heap_enums: Table::new(),
        counted_structs: Table::new(),
        counted_enums: Table::new(),
        struct_layouts: Table::new(),
        enum_layouts: Table::new(),
        registry: shared_std_registry(),
        scope_index: Map::default(),
        package_name: SmolStr::default(),
        single: false,
        dependency_names: Set::default(),
        used: Vec::new(),
        threads: false,
        entries: Vec::new(),
        entry_targets: Vec::new(),
        checking_bodies: false,
        pending_defaults: Vec::new(),
        failed_defaults: Set::default(),
        prechecked: Set::default(),
        pending_instance_defaults: Vec::new(),
        bodies: Table::new(),
        body: -1,
        local_names: Map::default(),
        scope_undo: Table::new(),
        scope_undo_count: 0,
        scope_starts: Table::new(),
        scope_depth: 0,
        result_type: Type::TVoid,
        inferring: false,
        loops: 0,
        for_source_line: 0,
        for_source_column: 0,
        labels: Vec::new(),
        blocks: Vec::new(),
        in_test: false,
        function_index: -1,
        generator: false,
        async_body: false,
        generator_uses: Vec::new(),
        function_stores: Vec::new(),
        loose_functions: false,
        print_effects: true,
        callee_index: -1,
        tagged_values: -1,
        generator_effects: Map::default(),
        call_type_arguments: Map::default(),
        argument_orders: Map::default(),
        bound_generators: Table::new(),
        bound_call_ids: Table::new(),
        bound_names: Table::new(),
        assigning_id: -1,
        loop_borrows: Vec::new(),
        borrow_checked: Vec::new(),
        negated_literal_id: -1,
        instance_list: Table::new(),
        func_instances: Map::default(),
        instance_calls: Map::default(),
        pending: Vec::new(),
        pending_next: 0,
        program_functions: Vec::new(),
        program_consts: Vec::new(),
        composites: Map::default(),
        body_keys: Map::default(),
        program_recorded: true,
        written_function_types: Map::default(),
        held_type_sets: Map::default(),
        build_target: create_unknown_target(true),
        folded_conditions: Map::default(),
        requirements: Map::default(),
        contract_calls: Vec::new(),
        function_targets: Map::default(),
        dropped_ranges: Vec::new(),
        result_contracts: Map::default(),
        body_contracts: Map::default(),
        const_values: Map::default(),
    }
}

/// Records a diagnostic at `pos` in the current scope's file
pub fn report_error(checker: &mut Checker, pos: Pos, code: &str, message: &str) {
    let file = checker
        .scopes
        .get(checker.current)
        .map_or("", |scope| scope.file.as_str())
        .to_owned();
    report_error_with_fixes(checker, &file, pos, code, Vec::new(), message);
}

/// Records a diagnostic at `pos` in the specified `file`
pub fn report_error_in(checker: &mut Checker, file: &str, pos: Pos, code: &str, message: &str) {
    report_error_with_fixes(checker, file, pos, code, Vec::new(), message);
}

/// Records a diagnostic with quick fixes at `pos` in the current scope's file
pub fn report_error_fix(
    checker: &mut Checker,
    pos: Pos,
    code: &str,
    fixes: Vec<Fix>,
    message: &str,
) {
    let file = checker
        .scopes
        .get(checker.current)
        .map_or("", |scope| scope.file.as_str())
        .to_owned();
    report_error_with_fixes(checker, &file, pos, code, fixes, message);
}

fn report_error_with_fixes(
    checker: &mut Checker,
    file: &str,
    pos: Pos,
    code: &str,
    fixes: Vec<Fix>,
    message: &str,
) {
    let key = format!("{code}|{file}|{}:{}|{message}", pos.line, pos.column);
    if !checker.error_keys.insert(key) {
        return;
    }
    // In a chain `a + b + c` only the outermost error keeps its fix
    if let Some(first) = fixes.first()
        && let Some(first_edit) = first.edits.first()
    {
        let fix_key = format!(
            "{}|{}:{}",
            first.title, first_edit.start.line, first_edit.start.column
        );
        if let Some(&owner) = checker.fix_owners.get(&fix_key) {
            checker.errors[owner].fixes.clear();
        }
        checker.fix_owners.insert(fix_key, checker.errors.len());
    }
    checker.errors.push(CheckError {
        code: code.to_owned(),
        file: file.to_owned(),
        pos,
        message: message.to_owned(),
        fixes,
    });
}

/// Returns whether any recorded error lies at `pos` in the current scope's file
#[must_use]
pub fn has_error_at(checker: &Checker, pos: Pos) -> bool {
    let file = checker
        .scopes
        .get(checker.current)
        .map_or("", |scope| scope.file.as_str());
    checker
        .errors
        .iter()
        .any(|error| error.file == file && error.pos == pos)
}

/// Returns the insertion position for a new import line in the current module
#[must_use]
pub fn find_import_at(checker: &Checker) -> Pos {
    let scope = &checker.scopes[checker.current];
    scope.imports.first().map_or(
        Pos {
            line: scope.facts.header,
            column: 1,
        },
        |first| Pos {
            line: first.pos.line,
            column: 1,
        },
    )
}

/// Builds a quick fix inserting `import * as <namespace> from "<path>"`
#[must_use]
pub fn build_import_fix(checker: &Checker, namespace: &str, path: &str) -> Fix {
    let at = find_import_at(checker);
    create_fix(
        format!("import {path}"),
        vec![insert_at(
            at,
            format!("import * as {namespace} from \"{path}\"\n"),
        )],
    )
}

/// Formats recorded errors as `error <file>:<line>:<column>: <message>` lines
#[must_use]
pub fn error_text(errors: &[CheckError]) -> String {
    let mut out = String::new();
    for error in errors {
        let _ = writeln!(
            out,
            "error {}:{}:{}: {}",
            error.file, error.pos.line, error.pos.column, error.message
        );
    }
    out
}

/// Registers a new module scope populated with primitive and prelude types and returns its index
pub fn new_scope(
    checker: &mut Checker,
    path: &str,
    file: &str,
    is_source: bool,
    arena: Arc<AstArena>,
    imports: Arc<[ImportDecl]>,
    declarations: Arc<[Decl]>,
) -> i32 {
    let mut types: Map<SmolStr, Type> = [
        ("int", Type::TInt),
        ("i64", Type::TInt),
        ("i8", Type::TI8),
        ("i16", Type::TI16),
        ("i32", Type::TI32),
        ("u8", Type::TU8),
        ("u16", Type::TU16),
        ("u32", Type::TU32),
        ("u64", Type::TU64),
        ("f64", Type::TF64),
        ("f32", Type::TF32),
        ("bool", Type::TBool),
        ("char", Type::TChar),
        ("string", Type::TStr),
        ("bytes", Type::TBytes),
    ]
    .into_iter()
    .map(|(name, ty)| (SmolStr::new_static(name), ty))
    .collect();
    let mut generics = Map::default();
    if let Some(prelude) = checker.scopes.get(0) {
        for (name, ty) in &prelude.types {
            types.insert(name.clone(), ty.clone());
        }
        for (name, &generic) in &prelude.generics {
            generics.insert(name.clone(), generic);
        }
    }
    let path_key = SmolStr::new(path);
    let scope = ModScope {
        path: path_key.clone(),
        file: SmolStr::new(file),
        is_source,
        arena,
        imports,
        declarations,
        exports: Map::default(),
        types,
        generics,
        aliases: Map::default(),
        functions: Map::default(),
        consts: Map::default(),
        traits: Map::default(),
        modules: Map::default(),
        imported: Map::default(),
        facts: Arc::new(create_empty_facts()),
    };
    let index = checker.scopes.push(scope);
    checker.scope_index.insert(path_key, index);
    index
}

/// Switches the active module scope to `scope` and returns the previous scope index
pub const fn enter(checker: &mut Checker, scope: i32) -> i32 {
    let previous = checker.current;
    checker.current = scope;
    previous
}

/// Looks up a concrete type by local name in the current module scope
#[must_use]
pub fn lookup_type<'a>(checker: &'a Checker, name: &str) -> Option<&'a Type> {
    checker.scopes[checker.current].types.get(name)
}

/// Looks up a generic type index by local name in the current module scope
#[must_use]
pub fn lookup_generic(checker: &Checker, name: &str) -> Option<i32> {
    checker.scopes[checker.current].generics.get(name).copied()
}

/// Stores the resolved parameter type for `node_id` in `Checker.param_types` when in bounds
pub fn set_parameter_type(checker: &mut Checker, node_id: NodeId, ty: Type) {
    if node_id >= 0 && node_id < checker.param_types.len() {
        checker.param_types[node_id] = ty;
    }
}

/// Looks up a trait index in the current module scope or prelude, or `-1`
#[must_use]
pub fn lookup_trait(checker: &Checker, name: &str) -> i32 {
    if let Some(&index) = checker.scopes[checker.current].traits.get(name) {
        return index;
    }
    if let Some(prelude) = checker.scopes.get(0)
        && let Some(&prelude_index) = prelude.traits.get(name)
    {
        return prelude_index;
    }
    -1
}

/// Looks up a prelude standard trait index by name, or `-1`
#[must_use]
pub fn std_trait(checker: &Checker, name: &str) -> i32 {
    if let Some(prelude) = checker.scopes.get(0)
        && let Some(&index) = prelude.traits.get(name)
        && checker.traits[index].std
    {
        return index;
    }
    -1
}

/// Queues a concrete `Map` key type for deferred `Equatable`/`Hashable` validation
pub fn check_map_key(checker: &mut Checker, pos: Pos, key: Type) {
    if contains_type_parameter(checker, &key) {
        return;
    }
    let file = checker
        .scopes
        .get(checker.current)
        .map_or_else(SmolStr::default, |s| s.file.clone());
    checker.map_keys.push(MapKeyCheck { pos, key, file });
}

/// Queues a written generic instantiation for deferred trait-bound validation when constrained
pub fn note_type_bounds(checker: &mut Checker, pos: Pos, generic: i32, arguments: Vec<Type>) {
    let constrained = checker.generics[generic]
        .parameters
        .iter()
        .any(|parameter| checker.bounds.contains_key(parameter));
    if !constrained {
        return;
    }
    let file = checker
        .scopes
        .get(checker.current)
        .map_or("", |s| s.file.as_str())
        .to_owned();
    checker.type_bounds.push(TypeBoundCheck {
        pos,
        generic,
        arguments,
        file,
    });
}

/// Formats `ty` as human-readable Narra type syntax for diagnostics
#[must_use]
pub fn type_string(checker: &Checker, ty: &Type) -> String {
    match ty {
        Type::TInt => "int".to_owned(),
        Type::TI8 => "i8".to_owned(),
        Type::TI16 => "i16".to_owned(),
        Type::TI32 => "i32".to_owned(),
        Type::TU8 => "u8".to_owned(),
        Type::TU16 => "u16".to_owned(),
        Type::TU32 => "u32".to_owned(),
        Type::TU64 => "u64".to_owned(),
        Type::TF64 => "f64".to_owned(),
        Type::TF32 => "f32".to_owned(),
        Type::TBool => "bool".to_owned(),
        Type::TChar => "char".to_owned(),
        Type::TStr => "string".to_owned(),
        Type::TBytes => "bytes".to_owned(),
        Type::TVoid => "void".to_owned(),
        Type::TStringBuilder => "StringBuilder".to_owned(),
        Type::THandle => "Handle".to_owned(),
        Type::TSync => "Sync".to_owned(),
        Type::TStruct(index) => struct_string(checker, *index),
        Type::TEnum(index) => {
            let info = &checker.enums[*index];
            format!("{}{}", info.name, type_arguments(checker, &info.arguments))
        }
        Type::TDistinct(index) => checker.distincts[*index].name.to_string(),
        Type::TParam(index) => checker.parameters[*index].name.to_string(),
        Type::TArray(element) => format!("Array<{}>", type_string(checker, element)),
        Type::TBox(element) => format!("Box<{}>", type_string(checker, element)),
        Type::TDynamic(trait_index) => format!("Dynamic<{}>", checker.traits[*trait_index].name),
        Type::TPtr(element) => format!("Ptr<{}>", type_string(checker, element)),
        Type::TMap(pair) => {
            format!(
                "Map<{}, {}>",
                type_string(checker, &pair.0),
                type_string(checker, &pair.1)
            )
        }
        Type::TFunc(func) => {
            format!(
                "({}) => {}{}{}",
                list_shared_types(checker, &func.parameters, func.shared),
                type_string(checker, &func.result),
                format_shared_suffix(func.shared),
                function_uses_suffix(checker, &func.effects, func.binder),
            )
        }
        Type::TRange => "Range".to_owned(),
        Type::TGenerator(gen_ty) => {
            format!(
                "{}{}",
                generator_name(checker, &gen_ty.element, &gen_ty.input),
                write_type_uses(&generator_effect_list(checker, ty))
            )
        }
        Type::TAsync(value) => format!("Async<{}>", type_string(checker, value)),
        Type::TAsyncGenerator(gen_ty) => {
            format!(
                "AsyncGenerator<{}>{}",
                type_string(checker, &gen_ty.element),
                write_type_uses(&generator_effect_list(checker, ty))
            )
        }
        Type::TModule(path) => format!("module {path}"),
        Type::TConst(value) => value.to_string(),
        Type::TFixedArray(pair) => {
            format!(
                "FixedArray<{}, {}>",
                type_string(checker, &pair.0),
                type_string(checker, &pair.1)
            )
        }
        Type::TVector(lane, count) => format_vector_name(lane, *count),
    }
}

fn generator_name(checker: &Checker, element: &Type, input: &Type) -> String {
    if *input == Type::TVoid {
        format!("Generator<{}>", type_string(checker, element))
    } else {
        format!(
            "Coroutine<{}, {}>",
            type_string(checker, input),
            type_string(checker, element)
        )
    }
}

/// Returns the effective effect list carried by a generator or stream type
#[must_use]
pub fn generator_effect_list(checker: &Checker, ty: &Type) -> Vec<SmolStr> {
    let origin = match ty {
        Type::TGenerator(gen_ty) => {
            if gen_ty.origin == -1 {
                return gen_ty.effects.to_vec();
            }
            gen_ty.origin
        }
        Type::TAsyncGenerator(gen_ty) => {
            if gen_ty.origin == -1 {
                return gen_ty.effects.to_vec();
            }
            gen_ty.origin
        }
        _ => return Vec::new(),
    };
    if origin < -1 {
        let slot = -2 - origin;
        return checker
            .bound_generators
            .get(slot)
            .cloned()
            .unwrap_or_default();
    }
    let key = generator_key(checker, origin);
    checker
        .generator_effects
        .get(&key)
        .cloned()
        .unwrap_or_default()
}

/// Builds the map key indexing inferred generator effects for function `index`
#[must_use]
pub fn generator_key(checker: &Checker, index: i32) -> String {
    let info = &checker.functions[index];
    format!(
        "{}|{}:{}",
        info.module, info.declaration.pos.line, info.declaration.pos.column
    )
}

/// Formats the ` uses ...` suffix of a function type when visible for the active binder
#[must_use]
pub fn function_uses_suffix(checker: &Checker, effects: &[SmolStr], binder: i32) -> String {
    if !checker.print_effects || (binder >= 0 && binder != checker.function_index) {
        return String::new();
    }
    write_type_uses(effects)
}

fn list_shared_types(checker: &Checker, parameters: &[Type], shared: i32) -> String {
    let texts: Vec<String> = parameters
        .iter()
        .map(|parameter| type_string(checker, parameter))
        .collect();
    join_shared_types(&texts, shared)
}

/// Joins formatted parameter types, prefixing `shared ` on the shared source parameter
#[must_use]
pub fn join_shared_types(texts: &[String], shared: i32) -> String {
    let mut out = String::new();
    for (index, text) in texts.iter().enumerate() {
        if index > 0 {
            out.push_str(", ");
        }
        if i32::try_from(index).ok() == Some(shared) {
            out.push_str("source: ");
        }
        out.push_str(text);
    }
    out
}

/// Returns `" from source"` when `shared >= 0`, or empty otherwise
#[must_use]
pub const fn format_shared_suffix(shared: i32) -> &'static str {
    if shared < 0 { "" } else { " from source" }
}

/// Returns the index of the parameter named in `result_from`, or `-1`
#[must_use]
pub fn find_shared_parameter(func_decl: &FuncDecl) -> i32 {
    func_decl.result.as_ref().map_or(-1, |result| {
        find_parameter_index(&func_decl.parameters, &result.result_from)
    })
}

/// Returns the source position of the `from <param>` name on `result_type`
#[must_use]
pub fn find_from_name_pos(checker: &Checker, result_type: &TypeExpr) -> Pos {
    checker.scopes[checker.current]
        .facts
        .from_names
        .get(&result_type.pos)
        .copied()
        .unwrap_or(result_type.pos)
}

/// Returns the index of parameter `name` in `parameters`, or `-1`
#[must_use]
pub fn find_parameter_index(parameters: &[Param], name: &str) -> i32 {
    if name.is_empty() {
        return -1;
    }
    for (index, parameter) in parameters.iter().enumerate() {
        if parameter.name == name {
            return i32::try_from(index).unwrap_or(-1);
        }
    }
    -1
}

fn struct_string(checker: &Checker, index: i32) -> String {
    let info = &checker.structs[index];
    if info.tuple {
        format!("#[{}]", type_list(checker, &info.arguments))
    } else {
        format!("{}{}", info.name, type_arguments(checker, &info.arguments))
    }
}

fn type_arguments(checker: &Checker, arguments: &[Type]) -> String {
    if arguments.is_empty() {
        String::new()
    } else {
        format!("<{}>", type_list(checker, arguments))
    }
}

/// Formats a slice of types as a comma-separated list
#[must_use]
pub fn type_list(checker: &Checker, types: &[Type]) -> String {
    let mut out = String::new();
    for (index, ty) in types.iter().enumerate() {
        if index > 0 {
            out.push_str(", ");
        }
        out.push_str(&type_string(checker, ty));
    }
    out
}

/// Returns the declaring module path for nominal types, or empty otherwise
#[must_use]
pub fn type_module<'a>(checker: &'a Checker, ty: &Type) -> &'a str {
    match ty {
        Type::TStruct(index) => &checker.structs[*index].module,
        Type::TEnum(index) => &checker.enums[*index].module,
        Type::TDistinct(index) => &checker.distincts[*index].module,
        _ => "",
    }
}

/// Returns whether `ty` mentions any type or constant parameter (`TParam`)
#[must_use]
pub fn contains_type_parameter(checker: &Checker, ty: &Type) -> bool {
    match ty {
        Type::TParam(_) => true,
        Type::TFunc(func) => {
            any_type_parameter(checker, &func.parameters)
                || contains_type_parameter(checker, &func.result)
        }
        Type::TArray(element)
        | Type::TBox(element)
        | Type::TPtr(element)
        | Type::TAsync(element) => contains_type_parameter(checker, element),
        Type::TAsyncGenerator(gen_ty) => contains_type_parameter(checker, &gen_ty.element),
        Type::TFixedArray(pair) | Type::TMap(pair) => {
            contains_type_parameter(checker, &pair.0) || contains_type_parameter(checker, &pair.1)
        }
        Type::TGenerator(gen_ty) => {
            contains_type_parameter(checker, &gen_ty.element)
                || contains_type_parameter(checker, &gen_ty.input)
        }
        Type::TStruct(index) => any_type_parameter(checker, &checker.structs[*index].arguments),
        Type::TEnum(index) => any_type_parameter(checker, &checker.enums[*index].arguments),
        _ => false,
    }
}

/// Returns whether any type in `types` mentions a type parameter
#[must_use]
pub fn any_type_parameter(checker: &Checker, types: &[Type]) -> bool {
    types.iter().any(|ty| contains_type_parameter(checker, ty))
}

/// Reports a diagnostic at the declaration site of struct or enum `ty`
pub fn report_type_error(checker: &mut Checker, ty: &Type, code: &str, message: &str) {
    let (scope, pos) = match ty {
        Type::TStruct(index) => (checker.structs[*index].scope, checker.structs[*index].pos),
        Type::TEnum(index) => (checker.enums[*index].scope, checker.enums[*index].pos),
        _ => (0, Pos { line: 0, column: 0 }),
    };
    let saved = enter(checker, scope);
    report_error(checker, pos, code, message);
    enter(checker, saved);
}

/// Computes dependency order, heap/counted flags, and C layouts for all concrete types
pub fn finish(checker: &mut Checker, concrete: Vec<Type>) {
    let mut all = concrete;
    for ty in &checker.instance_types {
        if !contains_type_parameter(checker, ty) {
            all.push(ty.clone());
        }
    }
    for composite in checker.composites.values() {
        if matches!(composite, Type::TFixedArray(_)) && !contains_type_parameter(checker, composite)
        {
            all.push(composite.clone());
        }
    }
    decide_heap_enums(checker);
    let mut state: Map<String, i32> = Map::default();
    for ty in &all {
        visit_order(checker, &mut state, ty);
    }
    if !checker.errors.is_empty() {
        return;
    }
    decide_layouts(checker);
    report_large_fixed_arrays(checker);
}

fn decide_heap_enums(checker: &mut Checker) {
    let mut memo = LayoutMemo {
        heap_enums: Map::default(),
        sizes: Map::default(),
    };
    let mut heap_enums = Table::new();
    for index in 0..checker.enums.len() {
        heap_enums.push(decide_heap_enum(checker, index, &mut memo));
    }
    checker.heap_enums = heap_enums;
}

fn decide_layouts(checker: &mut Checker) {
    let mut counted_structs = Table::new();
    for index in 0..checker.structs.len() {
        counted_structs.push(is_counted_type(checker, &Type::TStruct(index)));
    }
    let mut counted_enums = Table::new();
    for index in 0..checker.enums.len() {
        counted_enums.push(is_counted_type(checker, &Type::TEnum(index)));
    }
    checker.counted_structs = counted_structs;
    checker.counted_enums = counted_enums;

    let mut layouts: Map<i32, CLayout> = Map::default();
    let mut struct_layouts = Table::new();
    for index in 0..checker.structs.len() {
        struct_layouts.push(layout_struct(checker, index, &mut layouts));
    }
    let mut enum_layouts = Table::new();
    for index in 0..checker.enums.len() {
        enum_layouts.push(layout_enum(checker, index, &mut layouts));
    }
    checker.struct_layouts = struct_layouts;
    checker.enum_layouts = enum_layouts;
}

/// Returns whether values of `ty` exceed `POINTER_PARAMETER_LIMIT` and pass by pointer
#[must_use]
pub fn is_passed_by_pointer(checker: &Checker, ty: &Type) -> bool {
    match ty {
        Type::TStruct(struct_index) => {
            read_struct_layout(checker, *struct_index).size > POINTER_PARAMETER_LIMIT
        }
        Type::TEnum(enum_index) => {
            read_enum_layout(checker, *enum_index).size > POINTER_PARAMETER_LIMIT
        }
        Type::TDistinct(distinct_index) => checker.distincts[*distinct_index]
            .base
            .as_ref()
            .is_some_and(|base| is_passed_by_pointer(checker, base)),
        Type::TFixedArray(_) => {
            let mut layouts = Map::default();
            layout_value(checker, ty, &mut layouts).size > POINTER_PARAMETER_LIMIT
        }
        // A range is three ints
        Type::TRange => true,
        _ => false,
    }
}

const fn multiply_saturated(size: i64, count: i64) -> i64 {
    if size > 0 && count > SATURATED_SIZE / size {
        return SATURATED_SIZE;
    }
    let product = size * count;
    if product < SATURATED_SIZE {
        product
    } else {
        SATURATED_SIZE
    }
}

/// Computes the total byte size of a `FixedArray` type
#[must_use]
pub fn find_fixed_array_size(checker: &Checker, ty: &Type) -> i64 {
    let mut layouts = Map::default();
    layout_value(checker, ty, &mut layouts).size
}

fn report_large_fixed_arrays(checker: &mut Checker) {
    let mut reported: Set<String> = Set::default();
    let order = checker.order.clone();
    for ty in &order {
        if !matches!(ty, Type::TFixedArray(_))
            || find_fixed_array_size(checker, ty) <= FIXED_ARRAY_SIZE_LIMIT
        {
            continue;
        }
        let shown = type_string(checker, ty);
        let mut holder = ty.clone();
        for owner in &order {
            if let Type::TStruct(struct_index) = owner {
                for field in &checker.structs[*struct_index].fields {
                    if field.ty == *ty {
                        holder = owner.clone();
                    }
                }
            }
        }
        let key = type_key(&holder);
        if !reported.insert(key) {
            continue;
        }
        report_type_error(
            checker,
            &holder,
            "E0995",
            &format!(
                "{shown} takes more than {FIXED_ARRAY_SIZE_LIMIT} bytes, the limit for a FixedArray; use an Array"
            ),
        );
    }
}

fn read_struct_layout(checker: &Checker, index: i32) -> CLayout {
    if let Some(&layout) = checker.struct_layouts.get(index) {
        return layout;
    }
    let mut layouts = Map::default();
    layout_struct(checker, index, &mut layouts)
}

fn read_enum_layout(checker: &Checker, index: i32) -> CLayout {
    if let Some(&layout) = checker.enum_layouts.get(index) {
        return layout;
    }
    let mut layouts = Map::default();
    layout_enum(checker, index, &mut layouts)
}

const fn align_up(offset: i64, align: i64) -> i64 {
    if align < 1 {
        return offset;
    }
    (offset + align - 1) / align * align
}

fn layout_value(checker: &Checker, ty: &Type, layouts: &mut Map<i32, CLayout>) -> CLayout {
    match ty {
        Type::TI8 | Type::TU8 | Type::TBool => CLayout { size: 1, align: 1 },
        Type::TI16 | Type::TU16 => CLayout { size: 2, align: 2 },
        Type::TI32 | Type::TU32 | Type::TF32 | Type::TChar => CLayout { size: 4, align: 4 },
        Type::TFunc(_) => CLayout { size: 16, align: 8 },
        Type::TRange => CLayout { size: 24, align: 8 },
        Type::TStruct(index) => layout_struct(checker, *index, layouts),
        Type::TEnum(index) => layout_enum(checker, *index, layouts),
        Type::TDistinct(index) => layout_distinct(checker, *index, layouts),
        Type::TFixedArray(pair) => {
            let item_layout = layout_value(checker, &pair.0, layouts);
            CLayout {
                size: multiply_saturated(item_layout.size, find_fixed_length(ty).max(1)),
                align: item_layout.align,
            }
        }
        Type::TVector(lane, count) => CLayout {
            size: i64::from(find_lane_size(lane) * *count),
            align: 8,
        },
        _ => CLayout { size: 8, align: 8 },
    }
}

fn layout_fields(checker: &Checker, fields: &[Field], layouts: &mut Map<i32, CLayout>) -> CLayout {
    let mut offset = 0;
    let mut align = 1;
    for field in fields {
        let field_layout = layout_value(checker, &field.ty, layouts);
        offset = align_up(offset, field_layout.align) + field_layout.size;
        if field_layout.align > align {
            align = field_layout.align;
        }
    }
    if offset == 0 {
        return CLayout { size: 1, align: 1 };
    }
    CLayout {
        size: align_up(offset, align),
        align,
    }
}

fn layout_struct(checker: &Checker, index: i32, layouts: &mut Map<i32, CLayout>) -> CLayout {
    if let Some(&layout) = checker.struct_layouts.get(index) {
        return layout;
    }
    let key = -1 - index;
    if let Some(&known) = layouts.get(&key) {
        return known;
    }
    layouts.insert(key, CLayout { size: 1, align: 1 });
    let layout = layout_fields(checker, &checker.structs[index].fields, layouts);
    layouts.insert(key, layout);
    layout
}

fn layout_enum(checker: &Checker, index: i32, layouts: &mut Map<i32, CLayout>) -> CLayout {
    if let Some(&layout) = checker.enum_layouts.get(index) {
        return layout;
    }
    if !is_boxed_enum(&checker.enums[index]) {
        return CLayout { size: 4, align: 4 };
    }
    if is_heap_enum(checker, index) {
        return CLayout { size: 16, align: 8 };
    }
    if let Some(&known) = layouts.get(&index) {
        return known;
    }
    layouts.insert(index, CLayout { size: 4, align: 4 });
    let mut union_size = 0;
    let mut union_align = 1;
    for variant in &checker.enums[index].variants {
        if !variant.fields.is_empty() {
            let variant_layout = layout_fields(checker, &variant.fields, layouts);
            if variant_layout.size > union_size {
                union_size = variant_layout.size;
            }
            if variant_layout.align > union_align {
                union_align = variant_layout.align;
            }
        }
    }
    let align = union_align.max(4);
    let union_offset = align_up(4, union_align);
    let layout = CLayout {
        size: align_up(union_offset + align_up(union_size, union_align), align),
        align,
    };
    layouts.insert(index, layout);
    layout
}

fn layout_distinct(checker: &Checker, index: i32, layouts: &mut Map<i32, CLayout>) -> CLayout {
    checker.distincts[index]
        .base
        .as_ref()
        .map_or(CLayout { size: 8, align: 8 }, |base| {
            layout_value(checker, base, layouts)
        })
}

/// Returns whether `ty` requires reference counting at runtime
#[must_use]
pub fn is_counted_type(checker: &Checker, ty: &Type) -> bool {
    match ty {
        Type::TStr
        | Type::TBytes
        | Type::TStringBuilder
        | Type::THandle
        | Type::TSync
        | Type::TArray(_)
        | Type::TFunc(_)
        | Type::TBox(_)
        | Type::TMap(_)
        | Type::TGenerator(_)
        | Type::TAsync(_)
        | Type::TAsyncGenerator(_)
        | Type::TDynamic(_) => true,
        Type::TStruct(index) => is_counted_struct(checker, *index),
        Type::TEnum(index) => is_counted_enum(checker, *index),
        Type::TDistinct(index) => is_counted_distinct(checker, *index),
        Type::TFixedArray(pair) => is_counted_type(checker, &pair.0),
        _ => false,
    }
}

fn is_counted_struct(checker: &Checker, index: i32) -> bool {
    if let Some(&counted) = checker.counted_structs.get(index) {
        return counted;
    }
    checker.structs[index]
        .fields
        .iter()
        .any(|field| is_counted_type(checker, &field.ty))
}

fn is_counted_enum(checker: &Checker, index: i32) -> bool {
    if let Some(&counted) = checker.counted_enums.get(index) {
        return counted;
    }
    if is_heap_enum(checker, index) {
        return true;
    }
    checker.enums[index]
        .variants
        .iter()
        .flat_map(|variant| variant.fields.iter())
        .any(|field| is_counted_type(checker, &field.ty))
}

fn is_counted_distinct(checker: &Checker, index: i32) -> bool {
    checker.distincts[index]
        .base
        .as_ref()
        .is_some_and(|base| is_counted_type(checker, base))
}

/// Returns whether enum `index` is heap-boxed (using the cached flag once finalized)
#[must_use]
pub fn is_heap_enum(checker: &Checker, index: i32) -> bool {
    if let Some(&heap) = checker.heap_enums.get(index) {
        return heap;
    }
    is_boxed_enum(&checker.enums[index])
}

struct LayoutMemo {
    heap_enums: Map<i32, bool>,
    sizes: Map<i32, i64>,
}

fn decide_heap_enum(checker: &Checker, index: i32, memo: &mut LayoutMemo) -> bool {
    if let Some(&decided) = memo.heap_enums.get(&index) {
        return decided;
    }
    let mut heap = false;
    if is_boxed_enum(&checker.enums[index]) {
        let mut visited: Set<i32> = Set::default();
        for variant in &checker.enums[index].variants {
            for field in &variant.fields {
                if reaches_enum(checker, &field.ty, index, &mut visited) {
                    heap = true;
                }
            }
        }
        if !heap {
            heap = measure_payload(checker, index, memo) > INLINE_PAYLOAD_LIMIT;
        }
    }
    memo.heap_enums.insert(index, heap);
    heap
}

fn reaches_enum(checker: &Checker, ty: &Type, target: i32, visited: &mut Set<i32>) -> bool {
    match ty {
        Type::TEnum(index) => {
            if *index == target {
                return true;
            }
            if !visited.insert(*index) {
                return false;
            }
            for variant in &checker.enums[*index].variants {
                for field in &variant.fields {
                    if reaches_enum(checker, &field.ty, target, visited) {
                        return true;
                    }
                }
            }
        }
        Type::TStruct(index) => {
            let key = -1 - index;
            if !visited.insert(key) {
                return false;
            }
            for field in &checker.structs[*index].fields {
                if reaches_enum(checker, &field.ty, target, visited) {
                    return true;
                }
            }
        }
        Type::TDistinct(index) => {
            if let Some(base) = &checker.distincts[*index].base {
                return reaches_enum(checker, base, target, visited);
            }
        }
        Type::TFixedArray(pair) => {
            return reaches_enum(checker, &pair.0, target, visited);
        }
        _ => {}
    }
    false
}

fn measure_payload(checker: &Checker, index: i32, memo: &mut LayoutMemo) -> i64 {
    let mut largest = 0;
    for variant in &checker.enums[index].variants {
        let mut size = 0;
        for field in &variant.fields {
            size += round_up(measure_value(checker, &field.ty, memo));
        }
        if size > largest {
            largest = size;
        }
    }
    largest
}

const fn round_up(size: i64) -> i64 {
    (size + 7) / 8 * 8
}

fn measure_value(checker: &Checker, ty: &Type, memo: &mut LayoutMemo) -> i64 {
    match ty {
        Type::TI8 | Type::TU8 | Type::TBool => 1,
        Type::TI16 | Type::TU16 => 2,
        Type::TI32 | Type::TU32 | Type::TF32 | Type::TChar => 4,
        Type::TFunc(_) => 16,
        Type::TRange => 24,
        Type::TStruct(index) => measure_struct(checker, *index, memo),
        Type::TEnum(index) => measure_enum(checker, *index, memo),
        Type::TDistinct(index) => measure_distinct(checker, *index, memo),
        Type::TFixedArray(pair) => multiply_saturated(
            round_up(measure_value(checker, &pair.0, memo)),
            find_fixed_length(ty).max(1),
        ),
        Type::TVector(lane, count) => i64::from(find_lane_size(lane) * *count),
        _ => 8,
    }
}

fn measure_struct(checker: &Checker, index: i32, memo: &mut LayoutMemo) -> i64 {
    let key = -1 - index;
    if let Some(&known) = memo.sizes.get(&key) {
        return known;
    }
    memo.sizes.insert(key, 0);
    let mut size = 0;
    for field in &checker.structs[index].fields {
        size += round_up(measure_value(checker, &field.ty, memo));
    }
    memo.sizes.insert(key, size);
    size
}

fn measure_enum(checker: &Checker, index: i32, memo: &mut LayoutMemo) -> i64 {
    if !is_boxed_enum(&checker.enums[index]) {
        return 4;
    }
    if decide_heap_enum(checker, index, memo) {
        return 16;
    }
    if let Some(&known) = memo.sizes.get(&index) {
        return known;
    }
    let size = 8 + measure_payload(checker, index, memo);
    memo.sizes.insert(index, size);
    size
}

fn measure_distinct(checker: &Checker, index: i32, memo: &mut LayoutMemo) -> i64 {
    checker.distincts[index]
        .base
        .as_ref()
        .map_or(8, |base| measure_value(checker, base, memo))
}

fn visit_order(checker: &mut Checker, state: &mut Map<String, i32>, ty: &Type) {
    let mut fields: Vec<Field> = Vec::new();
    let mut boxed = false;
    match ty {
        Type::TStruct(index) => {
            fields.clone_from(&checker.structs[*index].fields);
        }
        Type::TEnum(index) => {
            boxed = is_heap_enum(checker, *index);
            for variant in &checker.enums[*index].variants {
                fields.extend(variant.fields.iter().cloned());
            }
        }
        Type::TFixedArray(pair) => {
            fields.push(Field {
                name: SmolStr::new_static("items"),
                ty: pair.0.clone(),
                default: None,
                pos: Pos { line: 0, column: 0 },
            });
        }
        _ => return,
    }
    let key = type_key(ty);
    let mark = state.get(&key).copied().unwrap_or(0);
    if mark == 2 {
        return;
    }
    if mark == 1 {
        let text = type_string(checker, ty);
        report_type_error(
            checker,
            ty,
            "E0109",
            &format!(
                "type {text} contains itself; put the recursive field in an enum, Box or array"
            ),
        );
        return;
    }
    if boxed {
        state.insert(key, 2);
        checker.order.push(ty.clone());
        for field in &fields {
            if state.get(&type_key(&field.ty)).copied() == Some(1) {
                continue;
            }
            visit_order(checker, state, &field.ty);
        }
        return;
    }
    state.insert(key.clone(), 1);
    for field in &fields {
        visit_order(checker, state, &field.ty);
    }
    state.insert(key, 2);
    checker.order.push(ty.clone());
}

/// Allocates and activates a new [`BodyInfo`], returning the saved outer [`BodyState`]
pub fn start_body(
    checker: &mut Checker,
    kind: &str,
    name: &str,
    type_arguments: Vec<Type>,
    root: BodyRoot,
    result_type: Type,
    environment: Map<SmolStr, Type>,
) -> BodyState {
    let arena = match &root {
        BodyRoot::RootFunc(_) => Arc::clone(&checker.scopes[checker.current].arena),
        BodyRoot::RootBlock(block_arena, _) | BodyRoot::RootExpr(block_arena, _) => {
            Arc::clone(block_arena)
        }
    };
    let mut ids = Vec::new();
    match &root {
        BodyRoot::RootFunc(declaration) => collect_func_ids(&mut ids, &arena, declaration),
        BodyRoot::RootBlock(block_arena, block) => collect_block_ids(&mut ids, block_arena, block),
        BodyRoot::RootExpr(expr_arena, expression) => {
            collect_expression_ids(&mut ids, expr_arena, *expression);
        }
    }
    let mut first: NodeId = 0;
    let mut last: NodeId = -1;
    for node_id in ids {
        if last < first || node_id < first {
            first = node_id;
        }
        if node_id > last {
            last = node_id;
        }
    }
    let size = if last >= first { last - first + 1 } else { 0 };

    let saved = BodyState {
        body: checker.body,
        local_names: std::mem::take(&mut checker.local_names),
        scope_undo: std::mem::take(&mut checker.scope_undo),
        scope_undo_count: checker.scope_undo_count,
        scope_starts: std::mem::take(&mut checker.scope_starts),
        scope_depth: checker.scope_depth,
        result_type: std::mem::replace(&mut checker.result_type, result_type),
        loops: checker.loops,
        labels: std::mem::take(&mut checker.labels),
        blocks: std::mem::take(&mut checker.blocks),
        environment: std::mem::replace(&mut checker.environment, environment),
        function_index: checker.function_index,
        generator: checker.generator,
        async_body: checker.async_body,
    };

    let module = checker.scopes[checker.current].path.clone();
    let info = BodyInfo {
        module,
        kind: SmolStr::new(kind),
        name: name.to_owned(),
        type_arguments,
        arena,
        root,
        first,
        types: Table::filled(None, size),
        refs: Table::filled(BodyRef::Unresolved, size),
        declared: Table::filled(-1, size),
        locals: Table::new(),
        error_count: checker.errors.len(),
        closures: Table::new(),
        closure_index: Map::default(),
        arrows: Vec::new(),
        arrow_depth: 0,
        allowed_id: -1,
        instance_refs: Map::default(),
        trait_self: Map::default(),
        tuple_indexes: Map::default(),
    };
    let body_index = checker.bodies.push(info);
    checker.body = body_index;
    checker.scope_undo_count = 0;
    checker.scope_starts.push(0);
    checker.scope_depth = 1;
    checker.loops = 0;
    checker.function_index = -1;
    checker.generator = false;
    checker.async_body = false;
    saved
}

/// Reports unused locals in the current body and restores the saved outer [`BodyState`]
pub fn finish_body(checker: &mut Checker, saved: BodyState) {
    report_unused_locals(checker);
    checker.body = saved.body;
    checker.local_names = saved.local_names;
    checker.scope_undo = saved.scope_undo;
    checker.scope_undo_count = saved.scope_undo_count;
    checker.scope_starts = saved.scope_starts;
    checker.scope_depth = saved.scope_depth;
    checker.result_type = saved.result_type;
    checker.loops = saved.loops;
    checker.labels = saved.labels;
    checker.blocks = saved.blocks;
    checker.environment = saved.environment;
    checker.function_index = saved.function_index;
    checker.generator = saved.generator;
    checker.async_body = saved.async_body;
}

fn report_unused_locals(checker: &mut Checker) {
    if checker.body < 0 {
        return;
    }
    let body_index = checker.body;
    let error_count = checker.bodies[body_index].error_count;
    if checker.errors.len() > error_count {
        return;
    }

    let mut entry_parameter = false;
    match &checker.bodies[body_index].root {
        BodyRoot::RootFunc(declaration) => {
            if declaration.extern_block.is_some() {
                return;
            }
            if checker.bodies[body_index].kind == "func"
                && declaration.exported
                && declaration.parameters.len() == 1
            {
                let module = &checker.bodies[body_index].module;
                entry_parameter = checker
                    .entry_targets
                    .iter()
                    .any(|target| target.module == *module && target.name == declaration.name);
            }
        }
        BodyRoot::RootBlock(..) | BodyRoot::RootExpr(..) => {}
    }

    let mut unused: Vec<i32> = Vec::new();
    let locals_len = checker.bodies[body_index].locals.len();
    for index in 0..locals_len {
        let local = &checker.bodies[body_index].locals[index];
        if local.used || local.name.is_empty() || local.name.starts_with('_') {
            continue;
        }
        if entry_parameter && index == 0 {
            continue;
        }
        unused.push(index);
    }

    let body_snapshot = checker.bodies[body_index].clone();
    report_never_reassigned(checker, &body_snapshot, &unused);
    unused.sort_by_key(|&index| body_snapshot.locals[index].pos);
    for index in unused {
        let local = &body_snapshot.locals[index];
        let fixes = build_rename_unused_fix(local);
        if local.param {
            report_error_fix(
                checker,
                local.pos,
                "E0922",
                fixes,
                &format!(
                    "parameter \"{}\" is never read; remove it, or name it \"_{}\" to mark it as unused on purpose",
                    local.name, local.name
                ),
            );
        } else {
            report_error_fix(
                checker,
                local.pos,
                "E0921",
                fixes,
                &format!(
                    "\"{}\" is never read; remove it, or name it \"_{}\" to mark it as unused on purpose",
                    local.name, local.name
                ),
            );
        }
    }
}

fn report_never_reassigned(checker: &mut Checker, body: &BodyInfo, unused: &[i32]) {
    for index in 0..body.locals.len() {
        let local = &body.locals[index];
        if local.let_line == 0 || local.assigned || local.name.starts_with('_') {
            continue;
        }
        if unused.contains(&index) {
            continue;
        }
        let let_pos = Pos {
            line: local.let_line,
            column: local.let_column,
        };
        report_error_fix(
            checker,
            local.pos,
            "E1510",
            vec![create_fix(
                "Change `let` to `const`",
                vec![create_edit(let_pos, move_column(let_pos, 3), "const")],
            )],
            &format!(
                "\"{}\" is never reassigned; declare it with `const`",
                local.name
            ),
        );
    }
}

fn build_rename_unused_fix(local: &LocalInfo) -> Vec<Fix> {
    let unused = format!("_{}", local.name);
    let mut edits = if local.shorthand {
        let end = move_column(
            local.name_pos,
            i32::try_from(local.name.chars().count()).unwrap_or(i32::MAX),
        );
        vec![insert_at(end, format!(": {unused}"))]
    } else {
        vec![insert_at(local.name_pos, "_")]
    };
    for &written in &local.writes {
        edits.push(insert_at(written, "_"));
    }
    vec![create_fix(format!("Rename to {unused}"), edits)]
}

/// Returns the dense table slot `node_id - body.first`, or `-1` if out of range
#[must_use]
pub const fn find_body_slot(body: &BodyInfo, node_id: NodeId) -> i32 {
    let slot = node_id - body.first;
    if slot < 0 || slot >= body.types.len() {
        -1
    } else {
        slot
    }
}

fn find_slot(checker: &Checker, node_id: NodeId) -> i32 {
    if checker.body < 0 {
        -1
    } else {
        find_body_slot(&checker.bodies[checker.body], node_id)
    }
}

/// Records the resolved type for `node_id` in the active body when in range
pub fn set_node_type(checker: &mut Checker, node_id: NodeId, node_type: Type) {
    let slot = find_slot(checker, node_id);
    if slot >= 0 {
        let body = checker.body;
        checker.bodies[body].types[slot] = Some(node_type);
    }
}

/// Returns the resolved type recorded for `node_id` in the active body, if any
#[must_use]
pub fn get_node_type(checker: &Checker, node_id: NodeId) -> Option<&Type> {
    let slot = find_slot(checker, node_id);
    if slot < 0 {
        None
    } else {
        checker.bodies[checker.body].types[slot].as_ref()
    }
}

/// Records the resolved symbol reference for `node_id` in the active body when in range
pub fn set_ref(checker: &mut Checker, node_id: NodeId, body_ref: BodyRef) {
    let slot = find_slot(checker, node_id);
    if slot >= 0 {
        let body = checker.body;
        checker.bodies[body].refs[slot] = body_ref;
    }
}

/// Returns the resolved [`BodyRef`] for `node_id`, or [`BodyRef::Unresolved`] if absent
#[must_use]
pub fn get_ref(checker: &Checker, node_id: NodeId) -> &BodyRef {
    let slot = find_slot(checker, node_id);
    if slot < 0 {
        &BodyRef::Unresolved
    } else {
        &checker.bodies[checker.body].refs[slot]
    }
}

/// Looks up a local variable index by name in the active lexical scope, or `-1`
#[must_use]
pub fn find_local(checker: &Checker, name: &str) -> i32 {
    checker
        .local_names
        .get(name)
        .copied()
        .and_then(|value| i32::try_from(value).ok())
        .unwrap_or(-1)
}

/// Marks local `index` as assigned after initialization
pub fn mark_assigned(checker: &mut Checker, index: i32) {
    checker.bodies[checker.body].locals[index].assigned = true;
}

/// Returns metadata for local `index` in the active body
#[must_use]
pub fn get_local(checker: &Checker, index: i32) -> &LocalInfo {
    &checker.bodies[checker.body].locals[index]
}

/// Returns whether mutating contents through `local` is permitted
#[must_use]
pub fn can_change_contents(local: &LocalInfo) -> bool {
    if local.param {
        return local.is_mutable;
    }
    local.binding == BindingKind::Plain || local.binding == BindingKind::Reference
}

/// Records the origin [`BindingKind`] and loop source metadata for `local`
pub fn set_binding(
    checker: &mut Checker,
    local: i32,
    arena: &AstArena,
    value: ExprId,
    kind: BindingKind,
) {
    let body = checker.body;
    if let Expr::Ident { name, .. } = &arena[value]
        && name.starts_with("__for_")
    {
        let hidden = find_local(checker, name);
        if hidden >= 0 {
            let source_loop_source = checker.bodies[body].locals[hidden].loop_source.clone();
            let source_loop_contents = checker.bodies[body].locals[hidden].loop_contents;
            let entry = &mut checker.bodies[body].locals[local];
            entry.binding = BindingKind::Loop;
            entry.loop_source = source_loop_source;
            entry.loop_contents = source_loop_contents && kind != BindingKind::Destructured;
            return;
        }
    }
    checker.bodies[body].locals[local].binding = kind;
}

/// Returns whether `ty` supports in-place contents mutation
#[must_use]
pub fn is_contents_type(checker: &Checker, ty: &Type) -> bool {
    match ty {
        Type::TStruct(index) => !checker.structs[*index].tuple,
        Type::TArray(_)
        | Type::TFixedArray(_)
        | Type::TMap(_)
        | Type::TBox(_)
        | Type::TStringBuilder
        | Type::TGenerator(_) => true,
        _ => false,
    }
}

/// Reports an error if a `mutable` annotation is applied to a non-mutable-contents type
pub fn check_mutable_type(checker: &mut Checker, pos: Pos, ty: &Type, self_parameter: i32) {
    if is_contents_type(checker, ty) || *ty == Type::TVoid {
        return;
    }
    let mut found = type_string(checker, ty);
    if let Type::TParam(index) = ty {
        if *index == self_parameter {
            return;
        }
        found = format!("type parameter {found}");
    }
    report_error(
        checker,
        pos,
        "E0948",
        &format!(
            "a mutable parameter needs a type whose contents change in place (a struct, Array, Map, Box, StringBuilder or Generator), found {found}; return the new value instead"
        ),
    );
}

/// Returns whether `ty` is a `TConst` value or a constant generic `TParam`
#[must_use]
pub fn is_constant_parameter(checker: &Checker, ty: &Type) -> bool {
    match ty {
        Type::TConst(_) => true,
        Type::TParam(index) => checker.parameters[*index].is_constant,
        _ => false,
    }
}

/// Returns whether `name` is already bound as a local or generic parameter in scope
#[must_use]
pub fn is_name_taken(checker: &Checker, name: &str) -> bool {
    if find_local(checker, name) >= 0 {
        return true;
    }
    checker
        .environment
        .get(name)
        .is_some_and(|bound| is_constant_parameter(checker, bound))
}

/// Allocates and binds a new local variable or parameter in the active body
pub fn declare_local(
    checker: &mut Checker,
    node_id: NodeId,
    pos: Pos,
    name: &str,
    local_type: Type,
    is_mutable: bool,
    param: bool,
) -> i32 {
    if name != "_" && is_name_taken(checker, name) {
        report_error(
            checker,
            pos,
            "E0103",
            &format!("\"{name}\" is already declared in this function; shadowing is not allowed"),
        );
    }
    checker.local_count += 1;

    let body = checker.body;
    let facts = &checker.scopes[checker.current].facts;
    let name_pos = facts.name_positions.get(&node_id).copied().unwrap_or(pos);
    let shorthand = facts.shorthand_ids.contains(&node_id);
    let number = checker.local_count;
    let index = checker.bodies[body].locals.push(LocalInfo {
        name: SmolStr::new(name),
        local_type,
        is_mutable,
        param,
        pos,
        no_escape: false,
        used: false,
        name_pos,
        shorthand,
        writes: Vec::new(),
        let_line: 0,
        let_column: 0,
        assigned: false,
        binding: BindingKind::Plain,
        loop_source: String::new(),
        loop_contents: false,
        number,
        depth: checker.scope_depth - 1,
    });
    let slot = find_slot(checker, node_id);
    if slot >= 0 {
        checker.bodies[body].declared[slot] = index;
    }
    bind_name(checker, name, i64::from(index));
    index
}

/// Inserts `name -> value` into `local_names` and pushes an undo record for scope exit
pub fn bind_name(checker: &mut Checker, name: &str, value: i64) {
    let previous = checker.local_names.get(name).copied().unwrap_or(-1);
    let name_key = SmolStr::new(name);
    let binding = ScopeBinding {
        name: name_key.clone(),
        previous,
    };
    if checker.scope_undo_count < checker.scope_undo.len() {
        checker.scope_undo[checker.scope_undo_count] = binding;
    } else {
        checker.scope_undo.push(binding);
    }
    checker.scope_undo_count += 1;
    checker.local_names.insert(name_key, value);
}

/// Opens a new lexical block scope on the undo stack
pub fn push_scope(checker: &mut Checker) {
    if checker.scope_depth < checker.scope_starts.len() {
        checker.scope_starts[checker.scope_depth] = checker.scope_undo_count;
    } else {
        checker.scope_starts.push(checker.scope_undo_count);
    }
    checker.scope_depth += 1;
}

/// Reverts all `local_names` bindings introduced since the matching [`push_scope`]
pub fn pop_scope(checker: &mut Checker) {
    let start = checker.scope_starts[checker.scope_depth - 1];
    while checker.scope_undo_count > start {
        checker.scope_undo_count -= 1;
        let binding = &checker.scope_undo[checker.scope_undo_count];
        checker
            .local_names
            .insert(binding.name.clone(), binding.previous);
    }
    checker.scope_depth -= 1;
}

/// Reports `E0213` for an unsupported construct and returns [`Type::TVoid`]
pub fn unsupported(checker: &mut Checker, pos: Pos, what: &str) -> Type {
    report_error(checker, pos, "E0213", &format!("unsupported: {what}"));
    Type::TVoid
}

/// Returns whether any argument in `arguments` uses named-argument syntax
#[must_use]
pub fn has_named_argument(arguments: &[Arg]) -> bool {
    arguments.iter().any(|argument| argument.name.is_some())
}

/// Returns `arguments` ordered by callee parameter position
#[must_use]
pub fn order_arguments<'a>(
    checker: &Checker,
    node_id: NodeId,
    arguments: &'a [Arg],
) -> Vec<&'a Arg> {
    checker.argument_orders.get(&node_id).map_or_else(
        || arguments.iter().collect(),
        |order| order.iter().map(|&written| &arguments[written]).collect(),
    )
}

/// Maps each written argument index to its target parameter index
#[must_use]
pub fn find_parameter_indexes(checker: &Checker, node_id: NodeId, count: usize) -> Vec<usize> {
    let mut indexes: Vec<usize> = (0..count).collect();
    if let Some(order) = checker.argument_orders.get(&node_id) {
        for (parameter, &written) in order.iter().enumerate() {
            indexes[written] = parameter;
        }
    }
    indexes
}

/// Returns the AST node ID of expression `expr_id`
#[must_use]
pub fn get_expression_id(arena: &AstArena, expr_id: ExprId) -> NodeId {
    arena[expr_id].id()
}

/// Returns whether `expr_id` is a conditional block expression whose block starts after the expression keyword
#[must_use]
pub fn is_conditional(arena: &AstArena, expr_id: ExprId) -> bool {
    if let Expr::BlockExpr { pos, block, .. } = &arena[expr_id] {
        block.pos.line != pos.line || block.pos.column != pos.column
    } else {
        false
    }
}

/// Returns the source position of expression `expr_id`
#[must_use]
pub fn get_expression_pos(arena: &AstArena, expr_id: ExprId) -> Pos {
    arena[expr_id].pos()
}

/// Returns whether `value_type` is an integer or floating-point scalar type
#[must_use]
pub const fn is_numeric(value_type: &Type) -> bool {
    is_integer(value_type) || matches!(value_type, Type::TF64 | Type::TF32)
}

/// Returns the body index registered under `key`, or `-1`
#[must_use]
pub fn find_body(checker: &Checker, key: &str) -> i32 {
    checker.body_keys.get(key).copied().unwrap_or(-1)
}

/// Marks `std/internal/async` as required by the checked program
pub fn note_async_use(checker: &mut Checker) {
    if !checker.used.iter().any(|used| used == "std/internal/async") {
        checker.used.push(SmolStr::new_static("std/internal/async"));
    }
}

/// Returns the closure node ID inside an `async` expression, or `-1`
#[must_use]
pub fn find_task_closure_id(arena: &AstArena, expr_id: ExprId) -> NodeId {
    if let Expr::AsyncExpr { id, body, .. } = &arena[expr_id] {
        if let Expr::ArrowExpr { id: arrow_id, .. } = &arena[*body] {
            return *arrow_id;
        }
        return *id;
    }
    -1
}

/// Records a concrete composite type in `Checker.composites` keyed by [`plain_type_key`]
pub fn intern_composite(checker: &mut Checker, ty: Type) -> Type {
    let key = plain_type_key(&ty);
    if !checker.composites.contains_key(&key) && !contains_type_parameter(checker, &ty) {
        checker.composites.insert(key, ty.clone());
    }
    ty
}

/// Builds the body key identifying a generic struct field default expression
#[must_use]
pub fn instance_default_key(ty: &Type, field: &str) -> String {
    format!("default|{}|{field}", plain_type_key(ty))
}

/// Associates `key` with the currently active body index
pub fn key_body(checker: &mut Checker, key: &str) {
    checker.body_keys.insert(key.to_owned(), checker.body);
}

/// Returns whether generator `got` performs any effect disallowed by `want`
#[must_use]
pub fn generator_use_fails(checker: &Checker, want: &Type, got: &Type) -> bool {
    let allowed = generator_effect_list(checker, want);
    for name in generator_effect_list(checker, got) {
        if !allowed.iter().any(|other| other == &name) {
            return true;
        }
    }
    false
}

/// Formats `described` for mismatch diagnostics, qualifying it when it matches `other`
#[must_use]
pub fn describe_type(checker: &Checker, described: &Type, other: &Type) -> String {
    let text = describe_unaliased(checker, described, other);
    let is_named = matches!(
        described,
        Type::TStruct(_) | Type::TEnum(_) | Type::TDistinct(_)
    );
    if !is_named {
        return text;
    }
    if let Some(alias_name) = checker.alias_names.get(&type_key(described))
        && alias_name.as_str() != text
    {
        return format!("{alias_name} ({text})");
    }
    text
}

fn describe_unaliased(checker: &Checker, described: &Type, other: &Type) -> String {
    let text = type_string(checker, described);
    if text != type_string(checker, other) {
        return text;
    }
    let module = match described {
        Type::TStruct(index) => checker.structs[*index].module.as_str(),
        Type::TEnum(index) => checker.enums[*index].module.as_str(),
        _ => "",
    };
    if module.is_empty() {
        text
    } else {
        format!("{module}.{text}")
    }
}

/// Appends all local indices declared by `pat_id` into `locals`
pub fn collect_pattern_locals(
    checker: &Checker,
    arena: &AstArena,
    pat_id: PatId,
    locals: &mut Vec<i32>,
) {
    match &arena[pat_id] {
        Pattern::PatName { id, .. } => {
            let body = &checker.bodies[checker.body];
            let slot = find_body_slot(body, *id);
            if slot >= 0 && body.declared[slot] >= 0 {
                locals.push(body.declared[slot]);
            }
        }
        Pattern::PatCtor { data, .. } => {
            for &argument in &data.arguments {
                collect_pattern_locals(checker, arena, argument, locals);
            }
        }
        Pattern::PatTuple { arguments, .. } => {
            for &argument in arguments {
                collect_pattern_locals(checker, arena, argument, locals);
            }
        }
        Pattern::PatStruct { fields, .. } => {
            for field in fields {
                collect_pattern_locals(checker, arena, field.pattern, locals);
            }
        }
        Pattern::PatArray { elements, rest, .. } => {
            for &element in elements {
                collect_pattern_locals(checker, arena, element, locals);
            }
            if let Some(rest_pattern) = rest {
                collect_pattern_locals(checker, arena, *rest_pattern, locals);
            }
        }
        // Every alternative binds the same locals; the first one stands for all
        Pattern::PatOr { alternatives, .. } => {
            if let Some(&first) = alternatives.first() {
                collect_pattern_locals(checker, arena, first, locals);
            }
        }
        Pattern::PatWildcard { .. } | Pattern::PatLit { .. } | Pattern::PatCompare { .. } => {}
    }
}

/// Returns whether `parts_type` is the `Raw` distinct type from `std/template`
#[must_use]
pub fn is_raw_parts(checker: &Checker, parts_type: &Type) -> bool {
    if let Type::TDistinct(index) = parts_type {
        checker.distincts[*index].module == "std/template"
            && checker.distincts[*index].name == "Raw"
    } else {
        false
    }
}

/// Returns whether `expr_id` is composed solely of literals, constructors, and `from` wrappers
#[must_use]
pub fn is_constant_value(checker: &Checker, arena: &AstArena, expr_id: ExprId) -> bool {
    match &arena[expr_id] {
        Expr::IntLit { .. }
        | Expr::FloatLit { .. }
        | Expr::StringLit { .. }
        | Expr::CharLit { .. }
        | Expr::BoolLit { .. } => true,
        Expr::UnaryExpr { operand, .. } => is_constant_value(checker, arena, *operand),
        Expr::ArrayLit { elements, .. } => elements
            .iter()
            .all(|&element| is_constant_value(checker, arena, element)),
        Expr::Ident { id, .. } | Expr::FieldExpr { id, .. } => {
            matches!(get_ref(checker, *id), BodyRef::Constructor(_, _))
        }
        Expr::CallExpr { id, data, .. } => {
            is_constant_callee(checker, arena, *id, data.callee)
                && data
                    .arguments
                    .iter()
                    .all(|argument| is_constant_value(checker, arena, argument.value))
        }
        _ => false,
    }
}

fn is_constant_callee(
    checker: &Checker,
    arena: &AstArena,
    node_id: NodeId,
    callee: ExprId,
) -> bool {
    if matches!(get_ref(checker, node_id), BodyRef::Distinct(_)) {
        return matches!(&arena[callee], Expr::FieldExpr { name, .. } if name == "from");
    }
    matches!(get_ref(checker, node_id), BodyRef::Constructor(_, _))
}

/// Returns the source position of pattern `pat_id`
#[must_use]
pub fn get_pattern_pos(arena: &AstArena, pat_id: PatId) -> Pos {
    arena[pat_id].pos()
}

/// Returns the source position of the first nested array pattern within `pat_id`, if any
#[must_use]
pub fn find_array_pattern(arena: &AstArena, pat_id: PatId) -> Option<Pos> {
    match &arena[pat_id] {
        Pattern::PatArray { pos, .. } => Some(*pos),
        Pattern::PatCtor { data, .. } => data
            .arguments
            .iter()
            .find_map(|&argument| find_array_pattern(arena, argument)),
        Pattern::PatTuple { arguments, .. }
        | Pattern::PatOr {
            alternatives: arguments,
            ..
        } => arguments
            .iter()
            .find_map(|&argument| find_array_pattern(arena, argument)),
        Pattern::PatStruct { fields, .. } => fields
            .iter()
            .find_map(|field| find_array_pattern(arena, field.pattern)),
        _ => None,
    }
}

/// Finds the `Checker.functions` index matching `func_decl` in `module_scope`, or `-1`
#[must_use]
pub fn find_module_function(checker: &Checker, module_scope: i32, func_decl: &FuncDecl) -> i32 {
    if let Some(&index) = checker.scopes[module_scope].functions.get(&func_decl.name)
        && checker.functions[index].scope == module_scope
        && checker.functions[index].declaration.pos == func_decl.pos
    {
        return index;
    }
    for (index, info) in checker.functions.iter().enumerate() {
        if info.scope == module_scope && info.declaration.pos == func_decl.pos {
            return i32::try_from(index).unwrap_or(-1);
        }
    }
    -1
}

/// Returns whether `name` begins with an ASCII uppercase letter
#[must_use]
pub fn starts_upper(name: &str) -> bool {
    name.bytes()
        .next()
        .is_some_and(|byte| byte.is_ascii_uppercase())
}

/// Binds pattern-declared local indices in the enclosing lexical scope
pub fn bind_pattern_locals(checker: &mut Checker, locals: &[i32]) {
    let depth = checker.scope_depth.saturating_sub(1);
    for &index in locals {
        let name = get_local(checker, index).name.clone();
        bind_name(checker, &name, i64::from(index));
        let body = checker.body;
        checker.bodies[body].locals[index].depth = depth;
    }
}

/// Returns the internal `local_names` key tracking enum narrowing for `local`
#[must_use]
pub fn narrow_key(local: i32) -> String {
    format!("narrow|{local}")
}

/// Returns the narrowed enum variant index active for `local`, or `-1`
#[must_use]
pub fn find_narrowed(checker: &Checker, local: i32) -> i32 {
    checker
        .local_names
        .get(narrow_key(local).as_str())
        .copied()
        .and_then(|value| i32::try_from(value).ok())
        .unwrap_or(-1)
}

/// Records `local` as narrowed to `variant_index` in the active lexical scope
pub fn set_narrowed(checker: &mut Checker, local: i32, variant_index: i32) {
    let key = narrow_key(local);
    bind_name(checker, &key, i64::from(variant_index));
}

/// Clears narrowing, range facts, and relational facts for mutable `local` after a write
pub fn end_narrowing(checker: &mut Checker, local: i32) {
    if local < 0 || !get_local(checker, local).is_mutable {
        return;
    }
    end_key(checker, &narrow_key(local));
    end_key(checker, &fact_key(local));
    let count = find_relation_count(checker, local);
    for index in 0..count {
        if let Some(&partner) = checker
            .local_names
            .get(relation_partner_key(local, index).as_str())
            && let Ok(partner_id) = i32::try_from(partner)
        {
            end_key(checker, &relation_key(local, partner_id));
        }
    }
}

/// Returns the internal `local_names` key tracking integer range facts for `local`
#[must_use]
pub fn fact_key(local: i32) -> String {
    format!("fact|{local}")
}

/// Returns the canonical symmetric `local_names` key for a relation between two locals
#[must_use]
pub fn relation_key(first: i32, second: i32) -> String {
    if first < second {
        format!("relation|{first}|{second}")
    } else {
        format!("relation|{second}|{first}")
    }
}

/// Returns the internal `local_names` key storing the `index`-th relation partner of `local`
#[must_use]
pub fn relation_partner_key(local: i32, index: i32) -> String {
    format!("relations|{local}|{index}")
}

/// Returns the internal `local_names` key storing how many relations involve `local`
#[must_use]
pub fn relation_count_key(local: i32) -> String {
    format!("relations|{local}")
}

/// Returns the number of active relational facts referencing `local`
#[must_use]
pub fn find_relation_count(checker: &Checker, local: i32) -> i32 {
    checker
        .local_names
        .get(relation_count_key(local).as_str())
        .copied()
        .and_then(|count| i32::try_from(count).ok())
        .filter(|&count| count > 0)
        .unwrap_or(0)
}

/// Clears internal narrowing/fact `key` across active scope undo entries
pub fn end_key(checker: &mut Checker, key: &str) {
    if let Some(&current) = checker.local_names.get(key) {
        if current == -1 {
            return;
        }
        checker.local_names.insert(SmolStr::new(key), -1);
        for index in 0..checker.scope_undo_count {
            if checker.scope_undo[index].name == key {
                checker.scope_undo[index].previous = -1;
            }
        }
    }
}

/// Returns the local index if `expr_id` is a narrowable local identifier, or `-1`
#[must_use]
pub fn find_narrowable(checker: &Checker, arena: &AstArena, expr_id: ExprId) -> i32 {
    if let Expr::Ident { id, .. } = &arena[expr_id]
        && let BodyRef::Local(index) = get_ref(checker, *id)
    {
        return *index;
    }
    -1
}

/// Returns whether `local` was declared at or deeper than `stop_depth`
#[must_use]
pub fn is_declared_below(checker: &Checker, stop_depth: i32, local: i32) -> bool {
    checker.bodies[checker.body].locals[local].depth >= stop_depth
}

/// Returns whether mutable local `index` is captured by an enclosing arrow closure
#[must_use]
pub fn is_captured_by_arrow(checker: &Checker, index: i32) -> bool {
    let body = checker.body;
    let depth = checker.bodies[body].arrow_depth;
    let local = &checker.bodies[body].locals[index];
    if !local.is_mutable || depth == 0 {
        return false;
    }
    !is_declared_below(
        checker,
        checker.bodies[body].arrows[depth - 1].outer_depth,
        index,
    )
}

//! The type model of the checker (upstream check/types.nra)
//!
//! A `Type` is a value: primitives are variants, and a struct, enum, distinct type or
//! type parameter is an index into a declaration table of the checker. Every generic
//! instance and tuple type gets its own table entry, so two types are the same exactly
//! when they are `==`. Composite types hold their child types and compare structurally

use std::fmt::Write as _;
use std::sync::Arc;

use nox_syntax::arena::{AstArena, ExprId};
use nox_syntax::ast::{FieldDecl, FuncDecl, ImplDecl, Pos, TraitDecl, TypeExpr, VariantDecl};
use smol_str::SmolStr;

use crate::collections::{Map, Set};

/// Signature payload stored inside [`Type::TFunc`]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FuncType {
    /// Parameter types in declaration order
    pub parameters: Box<[Type]>,
    /// Return type
    pub result: Type,
    /// Declared or inferred effect names
    pub effects: Box<[SmolStr]>,
    /// Index of the binder owning effect polymorphism, or `-1`
    pub binder: i32,
    /// Shared-effect group identifier, or `-1`
    pub shared: i32,
}

/// Payload stored inside [`Type::TGenerator`]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct GeneratorType {
    /// Type of each yielded element
    pub element: Type,
    /// Effect names carried by the generator
    pub effects: Box<[SmolStr]>,
    /// Index of the binder owning effect polymorphism, or `-1`
    pub binder: i32,
    /// Origin body or function index for effect propagation, or `-1`
    pub origin: i32,
    /// Type accepted by resumed `send` steps (`void` when none)
    pub input: Type,
}

/// Payload stored inside [`Type::TAsyncGenerator`]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AsyncGeneratorType {
    /// Type of each asynchronously yielded element
    pub element: Type,
    /// Effect names carried by the stream
    pub effects: Box<[SmolStr]>,
    /// Index of the binder owning effect polymorphism, or `-1`
    pub binder: i32,
    /// Origin body or function index for effect propagation, or `-1`
    pub origin: i32,
}

/// Interned-by-index type representation used throughout type checking
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Type {
    /// Signed 64-bit integer (`int`)
    TInt,
    /// Signed 8-bit integer (`i8`)
    TI8,
    /// Signed 16-bit integer (`i16`)
    TI16,
    /// Signed 32-bit integer (`i32`)
    TI32,
    /// Unsigned 8-bit integer (`u8`)
    TU8,
    /// Unsigned 16-bit integer (`u16`)
    TU16,
    /// Unsigned 32-bit integer (`u32`)
    TU32,
    /// Unsigned 64-bit integer (`u64`)
    TU64,
    /// 64-bit IEEE floating-point number (`f64`)
    TF64,
    /// 32-bit IEEE floating-point number (`f32`); a float literal chooses it when expected
    TF32,
    /// Boolean (`bool`)
    TBool,
    /// Unicode scalar value (`char`)
    TChar,
    /// UTF-8 string (`string`)
    TStr,
    /// Raw byte sequence (`bytes`) without a UTF-8 guarantee
    TBytes,
    /// Absence of a value (`void`)
    TVoid,
    /// Builder type from `std/string`, visible only in modules that import `std/string`
    TStringBuilder,
    /// Socket handle from `std/internal/asyncio`, visible only in modules that import it
    THandle,
    /// Synchronization lock from `std/internal/thread`, visible only in modules that import it
    TSync,
    /// Struct or tuple indexed into `Checker.structs`
    TStruct(i32),
    /// Enum indexed into `Checker.enums`
    TEnum(i32),
    /// Distinct type indexed into `Checker.distincts`
    TDistinct(i32),
    /// Type parameter indexed into `Checker.parameters`
    TParam(i32),
    /// Growable `Array<T>`
    TArray(Arc<Self>),
    /// Heap-allocated `Box<T>`
    TBox(Arc<Self>),
    /// Raw pointer `Ptr<T>` from `std/ptr` with no reference count
    TPtr(Arc<Self>),
    /// Ordered `Map<K, V>`
    TMap(Arc<(Self, Self)>),
    /// Function type boxed so `Option<Type>` stays 16 bytes
    TFunc(Arc<FuncType>),
    /// Subject of a `for` loop over a range (body checker only)
    TRange,
    /// Synchronous generator (`element`, `effects`, `binder`, `origin`, `input`)
    TGenerator(Arc<GeneratorType>),
    /// Task handle `Async<T>`
    TAsync(Arc<Self>),
    /// Asynchronous generator stream `AsyncGenerator<T>`
    TAsyncGenerator(Arc<AsyncGeneratorType>),
    /// Namespace import such as `Int` used as a value (body checker only)
    TModule(Box<SmolStr>),
    /// Value of a constant type parameter in an instance (such as `3` in `Vector<3>`)
    TConst(i64),
    /// Fixed-length array `(element, length)` where `length` is `TConst` or a constant `TParam`
    TFixedArray(Arc<(Self, Self)>),
    /// Dynamic trait object for `Checker.traits[index]`
    TDynamic(i32),
    /// SIMD vector from `std/simd` holding `count` lanes of the scalar number type
    TVector(Arc<Self>, i32),
}

const _: () = assert!(size_of::<Type>() == 16, "Type must stay 16 bytes");
const _: () = assert!(
    size_of::<Option<Type>>() == 16,
    "Option<Type> must stay 16 bytes"
);

/// A struct field or variant field. `pos` is the zero position for tuple fields
#[derive(Clone, Debug)]
pub struct Field {
    /// Field name (or `"0"`, `"1"`, ... for tuple fields)
    pub name: SmolStr,
    /// Resolved field type
    pub ty: Type,
    /// Optional default initializer expression and its owning arena
    pub default: Option<(Arc<AstArena>, ExprId)>,
    /// Declaration position, or zero for tuple fields
    pub pos: Pos,
}

/// One variant of a declared or instantiated enum
#[derive(Clone, Debug)]
pub struct Variant {
    /// Variant name
    pub name: SmolStr,
    /// Zero-based discriminant index within the owning enum
    pub index: i32,
    /// Payload fields in declaration order
    pub fields: Vec<Field>,
}

/// A declared struct, a generic instance (arguments set, generic >= 0), or a tuple (tuple
/// set, name "Tuple", module "", fields "0", "1", ...)
#[derive(Clone, Debug)]
pub struct StructInfo {
    /// Declared struct name, or `"Tuple"` for tuple types
    pub name: SmolStr,
    /// Owning module path, or empty for tuples
    pub module: SmolStr,
    /// Declaring scope index into `Checker.scopes`
    pub scope: i32,
    /// Source position of the struct declaration
    pub pos: Pos,
    /// Whether fields are hidden outside the declaring module
    pub opaque: bool,
    /// Whether this entry represents a structural tuple type
    pub tuple: bool,
    /// Concrete type arguments for a generic instance
    pub arguments: Vec<Type>,
    /// Index into `Checker.generics` for an instance, or `-1`
    pub generic: i32,
    /// Resolved struct or tuple fields
    pub fields: Vec<Field>,
}

/// A declared enum or instantiated generic enum
#[derive(Clone, Debug)]
pub struct EnumInfo {
    /// Declared enum name
    pub name: SmolStr,
    /// Owning module path
    pub module: SmolStr,
    /// Declaring scope index into `Checker.scopes`
    pub scope: i32,
    /// Source position of the enum declaration
    pub pos: Pos,
    /// Concrete type arguments for a generic instance
    pub arguments: Vec<Type>,
    /// Index into `Checker.generics` for an instance, or `-1`
    pub generic: i32,
    /// Declared enum variants
    pub variants: Vec<Variant>,
}

/// `distinct type Name = Base`. base is None until resolveDistinct runs
#[derive(Clone, Debug, Default)]
pub struct DistinctInfo {
    /// Declared distinct type name
    pub name: SmolStr,
    /// Owning module path
    pub module: SmolStr,
    /// Whether the underlying base type is hidden outside the declaring module
    pub opaque: bool,
    /// Underlying base type once resolved
    pub base: Option<Type>,
    /// Whether all `requires` refinement clauses fit supported shapes
    pub refined: bool,
    /// Disjunction-of-conjunction refinement predicates from `requires`
    pub tests: Vec<Vec<RefinementTest>>,
    /// Human-readable descriptions of each `requires` clause
    pub described: Vec<String>,
    /// Sound integer interval hull implied by `tests`, when representable
    pub hull: Option<RefinementHull>,
}

/// An integer comparison with bound, or for a string base the text the value equals
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefinementTest {
    /// Comparison operator (such as `">="`, `"<"`, or `"=="`)
    pub operator: SmolStr,
    /// Integer literal bound for integer refinements
    pub bound: i64,
    /// Expected literal text for string refinements
    pub text: String,
}

/// The bounds of an unwrapped refined integer
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RefinementHull {
    /// Inclusive lower bound
    pub low: i64,
    /// Inclusive upper bound
    pub high: i64,
    /// Whether zero is excluded from the refined domain
    pub nonzero: bool,
}

/// `type Name<T> = Body`. state is 0 before the first resolution, 1 while it runs, 2 when
/// resolved and 3 when it failed
#[derive(Clone, Debug)]
pub struct AliasInfo {
    /// Declared alias name
    pub name: SmolStr,
    /// Owning module path
    pub module: SmolStr,
    /// Declaring scope index into `Checker.scopes`
    pub scope: i32,
    /// Source position of the alias declaration
    pub pos: Pos,
    /// Declared type parameter names
    pub type_parameters: Vec<SmolStr>,
    /// Unresolved alias body syntax
    pub body: TypeExpr,
    /// Resolution state (`0` unstarted, `1` active, `2` resolved, `3` failed)
    pub state: i32,
    /// Resolved target type when `state == 2`
    pub r#type: Type,
}

/// A type parameter. Each declaration gets fresh ones (makeParameters)
#[derive(Clone, Debug)]
pub struct ParamInfo {
    /// Written parameter name
    pub name: SmolStr,
    /// Whether this parameter is a constant parameter (`const N: int`)
    pub is_constant: bool,
}

/// Build lifecycle of a generic struct or enum declaration
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum GenericState {
    /// Fields and variants have not been resolved yet
    #[default]
    Unbuilt,
    /// Currently resolving fields or variants (used for cycle checks)
    Building,
    /// Fields and variants have been resolved successfully
    Built,
}

/// A generic struct or enum declaration. `fields` and `variants` stay empty until
/// `build_generic` runs, and are emptied again when `check_poly_recursion` fails
#[derive(Clone, Debug)]
pub struct GenericInfo {
    /// Declared generic type name
    pub name: SmolStr,
    /// Owning module path
    pub module: SmolStr,
    /// Declaring scope index into `Checker.scopes`
    pub scope: i32,
    /// Source position of the declaration
    pub pos: Pos,
    /// Indices into `Checker.parameters` for each type or const parameter
    pub parameters: Vec<i32>,
    /// Whether the declaration is a struct (`true`) or enum (`false`)
    pub is_struct: bool,
    /// Whether representation details are hidden outside the declaring module
    pub opaque: bool,
    /// Raw AST field declarations for structs
    pub field_declarations: Arc<[FieldDecl]>,
    /// Raw AST variant declarations for enums
    pub variant_declarations: Arc<[VariantDecl]>,
    /// Current build state of the generic declaration
    pub state: GenericState,
    /// Pending self-referential types queued during resolution
    pub pending: Vec<Type>,
    /// Resolved struct fields once built
    pub fields: Vec<Field>,
    /// Resolved enum variants once built
    pub variants: Vec<Variant>,
}

/// Returns whether `r#type` is `int` or any fixed-width signed or unsigned integer
#[must_use]
pub const fn is_integer(r#type: &Type) -> bool {
    matches!(r#type, Type::TInt) || is_sized_integer(r#type)
}

/// Returns whether `r#type` is a fixed-width integer (`i8`–`i32`, `u8`–`u64`)
#[must_use]
pub const fn is_sized_integer(r#type: &Type) -> bool {
    matches!(
        r#type,
        Type::TI8 | Type::TI16 | Type::TI32 | Type::TU8 | Type::TU16 | Type::TU32 | Type::TU64
    )
}

/// Returns whether `r#type` is an unsigned integer (`u8`–`u64`)
#[must_use]
pub const fn is_unsigned_integer(r#type: &Type) -> bool {
    matches!(r#type, Type::TU8 | Type::TU16 | Type::TU32 | Type::TU64)
}

/// The length of a `FixedArray` whose length is known, or -1 while it is an open parameter
#[must_use]
pub fn find_fixed_length(r#type: &Type) -> i64 {
    if let Type::TFixedArray(pair) = r#type
        && let Type::TConst(value) = pair.1
    {
        return value;
    }
    -1
}

/// The length a proven index is checked against: a `FixedArray`'s, or a vector's lane count
#[must_use]
pub fn find_indexed_length(r#type: &Type) -> i64 {
    if let Type::TVector(_, count) = r#type {
        return i64::from(*count);
    }
    find_fixed_length(r#type)
}

/// The bytes of one lane of a vector type
#[must_use]
pub const fn find_lane_size(lane: &Type) -> i32 {
    match lane {
        Type::TI8 | Type::TU8 => 1,
        Type::TI16 | Type::TU16 => 2,
        Type::TI32 | Type::TU32 | Type::TF32 => 4,
        _ => 8,
    }
}

/// F32x4, I64x2, U8x16: the lane kind, its bits and the lane count
#[must_use]
pub fn format_vector_name(lane: &Type, count: i32) -> String {
    let kind = match lane {
        Type::TF32 | Type::TF64 => "F",
        Type::TU8 | Type::TU16 | Type::TU32 | Type::TU64 => "U",
        _ => "I",
    };
    format!("{kind}{}x{count}", find_lane_size(lane) * 8)
}

/// Unique because struct, enum, distinct and parameter types are indexes
#[must_use]
pub fn type_key(r#type: &Type) -> String {
    let mut out = String::new();
    build_key(&mut out, r#type, false);
    out
}

/// Two types with the same plain key have one C name
#[must_use]
pub fn plain_type_key(r#type: &Type) -> String {
    let mut out = String::new();
    build_key(&mut out, r#type, true);
    out
}

// Each variant has a head no other variant uses, so the keys of two variants never meet
fn build_key(out: &mut String, r#type: &Type, plain: bool) {
    stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
        build_key_inner(out, r#type, plain);
    });
}

fn build_key_inner(out: &mut String, r#type: &Type, plain: bool) {
    match r#type {
        Type::TInt => out.push_str("int"),
        Type::TI8 => out.push_str("i8"),
        Type::TI16 => out.push_str("i16"),
        Type::TI32 => out.push_str("i32"),
        Type::TU8 => out.push_str("u8"),
        Type::TU16 => out.push_str("u16"),
        Type::TU32 => out.push_str("u32"),
        Type::TU64 => out.push_str("u64"),
        Type::TF64 => out.push_str("f64"),
        Type::TF32 => out.push_str("f32"),
        Type::TBool => out.push_str("bool"),
        Type::TChar => out.push_str("char"),
        Type::TStr => out.push_str("string"),
        Type::TBytes => out.push_str("bytes"),
        Type::TVoid => out.push_str("void"),
        Type::TStringBuilder => out.push_str("StringBuilder"),
        Type::THandle => out.push_str("Handle"),
        Type::TSync => out.push_str("Sync"),
        Type::TStruct(index) => write_index(out, 'S', *index),
        Type::TEnum(index) => write_index(out, 'E', *index),
        Type::TDistinct(index) => write_index(out, 'D', *index),
        Type::TParam(index) => write_index(out, 'P', *index),
        Type::TArray(element) => wrap_key(out, "A(", element, plain),
        Type::TBox(element) => wrap_key(out, "B(", element, plain),
        Type::TPtr(element) => wrap_key(out, "R(", element, plain),
        Type::TMap(pair) => {
            out.push_str("M(");
            build_key(out, &pair.0, plain);
            out.push(',');
            build_key(out, &pair.1, plain);
            out.push(')');
        }
        Type::TFunc(func) => {
            out.push_str("F(");
            join_keys(out, &func.parameters, plain);
            out.push(';');
            build_key(out, &func.result, plain);
            if !plain {
                let _ = write!(
                    out,
                    ";{};{};{}",
                    func.effects.join(","),
                    func.binder,
                    func.shared
                );
            }
            out.push(')');
        }
        Type::TRange => out.push_str("Range"),
        Type::TGenerator(gen_ty) => {
            out.push_str("G(");
            build_key(out, &gen_ty.element, plain);
            let _ = write!(
                out,
                ";{};{};{};",
                gen_ty.effects.join(","),
                gen_ty.binder,
                gen_ty.origin
            );
            build_key(out, &gen_ty.input, plain);
            out.push(')');
        }
        Type::TAsync(value) => wrap_key(out, "Y(", value, plain),
        Type::TAsyncGenerator(gen_ty) => {
            out.push_str("W(");
            build_key(out, &gen_ty.element, plain);
            let _ = write!(
                out,
                ";{};{};{})",
                gen_ty.effects.join(","),
                gen_ty.binder,
                gen_ty.origin
            );
        }
        Type::TModule(path) => {
            out.push_str("module ");
            out.push_str(path);
        }
        Type::TConst(value) => {
            let _ = write!(out, "K{value}");
        }
        Type::TFixedArray(pair) => {
            out.push_str("X(");
            build_key(out, &pair.0, plain);
            out.push(',');
            build_key(out, &pair.1, plain);
            out.push(')');
        }
        Type::TDynamic(index) => write_index(out, 'Q', *index),
        Type::TVector(lane, count) => {
            out.push_str("V(");
            build_key(out, lane, plain);
            let _ = write!(out, ",{count})");
        }
    }
}

fn write_index(out: &mut String, head: char, index: i32) {
    out.push(head);
    let _ = write!(out, "{index}");
}

fn wrap_key(out: &mut String, head: &str, element: &Type, plain: bool) {
    out.push_str(head);
    build_key(out, element, plain);
    out.push(')');
}

fn join_keys(out: &mut String, types: &[Type], plain: bool) {
    for (index, r#type) in types.iter().enumerate() {
        if index > 0 {
            out.push(',');
        }
        build_key(out, r#type, plain);
    }
}

/// Joins the canonical [`type_key`] of each element in `types` with commas
#[must_use]
pub fn type_keys(types: &[Type]) -> String {
    let mut out = String::new();
    join_keys(&mut out, types, false);
    out
}

/// An enum with no fields stays an inline tag
#[must_use]
pub fn is_boxed_enum(info: &EnumInfo) -> bool {
    info.variants
        .iter()
        .any(|variant| !variant.fields.is_empty())
}

/// A trait function: the signature with `Self` as the trait's parameter. The parameter
/// types are in the side table `Checker.param_types` by `Param.id`
#[derive(Clone, Debug)]
pub struct TraitFunc {
    /// Method name
    pub name: SmolStr,
    /// Raw AST declaration of the trait method
    pub declaration: Arc<FuncDecl>,
    /// Parameter types with `Self` represented by the trait's `self_parameter`
    pub parameters: Vec<Type>,
    /// Return type
    pub result: Type,
}

/// A declared trait. `self_parameter` is the `Checker.parameters` index of `Self`. The
/// standard traits (`Equatable`, `Hashable`, `Ordered`, `Show`) are declared in the
/// prelude and have `std` set
#[derive(Clone, Debug)]
pub struct TraitInfo {
    /// Declared trait name
    pub name: SmolStr,
    /// Owning module path
    pub module: SmolStr,
    /// Whether this trait is a prelude standard trait
    pub std: bool,
    /// Raw AST trait declaration
    pub declaration: Arc<TraitDecl>,
    /// Index into `Checker.parameters` representing `Self`
    pub self_parameter: i32,
    /// Methods required by the trait
    pub functions: Vec<TraitFunc>,
}

/// What a struct or enum declaration says about traits, found through
/// `Checker.type_trait_index` by `"<module>|<name>"`. All maps are keyed by the
/// `Checker.traits` index
#[derive(Clone, Debug)]
pub struct TypeTraits {
    /// Declared type name
    pub name: SmolStr,
    /// Owning module path
    pub module: SmolStr,
    /// Source position of the type declaration
    pub pos: Pos,
    /// Whether the type declaration is generic
    pub generic: bool,
    /// Trait expressions listed under `implements`
    pub implementation_expressions: Vec<TypeExpr>,
    /// Trait expressions listed under `derives`
    pub derived_expressions: Vec<TypeExpr>,
    /// Resolved trait indices listed under `implements`
    pub listed: Set<i32>,
    /// Resolved trait indices listed under `derives`
    pub derived: Set<i32>,
    /// Maps each trait index to its `Checker.implementations` index
    pub blocks: Map<i32, i32>,
}

/// One function of an implement block. The parameter types are in `param_types`
#[derive(Clone, Debug)]
pub struct ImplFunc {
    /// Method name
    pub name: SmolStr,
    /// Raw AST function declaration
    pub declaration: Arc<FuncDecl>,
    /// Resolved return type
    pub result: Type,
}

/// A checked `implement Trait for Type` block. Only blocks that passed their checks are
/// recorded
#[derive(Clone, Debug)]
pub struct ImplInfo {
    /// Raw AST `implement` block declaration
    pub declaration: Arc<ImplDecl>,
    /// Scope index containing the `implement` block
    pub scope: i32,
    /// Index into `Checker.traits`
    pub trait_index: i32,
    /// Target type implementing the trait
    pub for_type: Type,
    /// Checked method implementations in declaration order
    pub functions: Vec<ImplFunc>,
}

/// `Checker.implementations[block].functions[index]`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ImplRef {
    /// Index into `Checker.implementations`
    pub block: i32,
    /// Index into `ImplInfo.functions`
    pub index: i32,
}

/// The element type of a written `Ptr<T>`, waiting for `flush_pointer_elements`
#[derive(Clone, Debug)]
pub struct PointerCheck {
    /// Source position where `Ptr<T>` was written
    pub pos: Pos,
    /// Element type `T` to validate
    pub element: Type,
    /// Source file containing the written type
    pub file: SmolStr,
}

/// A Map key type waiting for flushMapKeys
#[derive(Clone, Debug)]
pub struct MapKeyCheck {
    /// Source position where `Map<K, V>` was written
    pub pos: Pos,
    /// Key type `K` to validate
    pub key: Type,
    /// Source file containing the written type
    pub file: SmolStr,
}

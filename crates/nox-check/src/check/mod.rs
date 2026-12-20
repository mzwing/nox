//! Narra semantic checker passes matching `selfhost/src/check`

pub mod analysis;
pub mod body;
pub mod buildconditions;
#[expect(
    clippy::module_inception,
    reason = "faithful 1:1 port of upstream check/check.nra"
)]
pub mod check;
pub(crate) mod constgenerics;
pub(crate) mod contracts;
pub mod declare;
pub mod declsdump;
pub(crate) mod dynamic;
pub mod genericimpl;
pub(crate) mod generics;
pub(crate) mod operands;
pub(crate) mod paramdefaults;
pub(crate) mod pathends;
pub(crate) mod refinements;
pub(crate) mod resolve;
pub mod scopes;
pub(crate) mod simdtypes;
pub(crate) mod slotstores;
pub(crate) mod threadcheck;
pub(crate) mod traits;
pub(crate) mod typebounds;
pub mod typesdump;
pub mod typeuses;
pub(crate) mod unsafecode;

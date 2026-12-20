//! Call checks for standard library modules (`std/*.nra` dispatch)

pub(crate) mod stdarray;
pub(crate) mod stdasync;
pub(crate) mod stdbox;
pub(crate) mod stdcalls;
pub(crate) mod stdf32;
pub(crate) mod stdinternal;
pub(crate) mod stdmap;
pub(crate) mod stdptr;
pub(crate) mod stdrange;
pub(crate) mod stdresult;
pub(crate) mod stdsimd;
pub(crate) mod stdsized;
pub(crate) mod stdtest;
pub(crate) mod stdthread;

pub(crate) use self::stdcalls::check_std_call;

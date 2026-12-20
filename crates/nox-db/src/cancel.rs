use std::panic::{self, UnwindSafe};

/// The answer of a snapshot that a newer edit superseded
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Cancelled;

/// Result alias returned by cancellable snapshot queries
pub type Cancellable<T> = Result<T, Cancelled>;

impl Cancelled {
    /// Unwinds to the nearest [`Cancelled::catch`] without running the panic hook
    pub(crate) fn throw() -> ! {
        panic::resume_unwind(Box::new(Self))
    }

    pub(crate) fn catch<T>(compute: impl FnOnce() -> T + UnwindSafe) -> Cancellable<T> {
        panic::catch_unwind(compute).or_else(|payload| match payload.downcast::<Self>() {
            Ok(_) => Err(Self),
            Err(payload) => panic::resume_unwind(payload),
        })
    }
}

impl std::fmt::Display for Cancelled {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("the content was modified")
    }
}

impl std::error::Error for Cancelled {}

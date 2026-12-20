//! The registry rows of `std/test`

use super::builtins::StdFuncRow;

const TEST_BLOCK_NOTE: &str = "only inside a test block";

pub(crate) const TEST_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "Test.eq",
        module: "std/test",
        key: "eq",
        effects: &["alloc"],
        check: "checkTestCompare",
        signature: "<T: Equatable & Show>(actual: T, expected: T)",
        note: TEST_BLOCK_NOTE,
        doc: "Fails the test unless `actual` equals `expected`, and shows both values in the message. The test stops at the first failure.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Test.golden",
        module: "std/test",
        key: "golden",
        effects: &["io"],
        check: "checkTestGolden",
        signature: "(name: string, actual: string)",
        note: TEST_BLOCK_NOTE,
        doc: "Fails the test unless `actual` equals the file `<name>.golden`, beside the source file or in the package's `testdata` folder. Run with `NARRA_UPDATE_GOLDEN=1` to write the file instead.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Test.ne",
        module: "std/test",
        key: "ne",
        effects: &["alloc"],
        check: "checkTestCompare",
        signature: "<T: Equatable & Show>(actual: T, other: T)",
        note: TEST_BLOCK_NOTE,
        doc: "Fails the test when `actual` equals `other`, and shows the value in the message.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Test.panics",
        module: "std/test",
        key: "panics",
        effects: &["io"],
        check: "checkTestPanics",
        signature: "(body: () => void)",
        note: TEST_BLOCK_NOTE,
        doc: "Fails the test unless `body` panics. The body runs in a child process, so what it changes is not seen afterwards.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Test.panicsWith",
        module: "std/test",
        key: "panicsWith",
        effects: &["io"],
        check: "checkTestPanics",
        signature: "(body: () => void, message: string)",
        note: TEST_BLOCK_NOTE,
        doc: "Fails the test unless `body` panics with a message that contains `message`. The body runs in a child process, so what it changes is not seen afterwards.",
        ..StdFuncRow::DEFAULT
    },
];

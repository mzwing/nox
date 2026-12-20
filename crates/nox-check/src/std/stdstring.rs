//! The registry rows of `std/string`

use smol_str::SmolStr;

use super::builtins::{StdFuncRow, StdType};

pub(crate) const STRING_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "Str.append",
        module: "std/string",
        key: "append",
        parameters: &["StringBuilder", "string"],
        parameter_names: &["builder", "text"],
        mutables: &[true, false],
        result: "void",
        effects: &["alloc"],
        doc: "Adds the text to the end of the builder. A builder that another value shares is copied first, so the other copy does not change.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Str.appendChar",
        module: "std/string",
        key: "appendChar",
        parameters: &["StringBuilder", "char"],
        parameter_names: &["builder", "character"],
        mutables: &[true, false],
        result: "void",
        effects: &["alloc"],
        doc: "Adds one character, encoded as UTF-8, to the end of the builder.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Str.build",
        module: "std/string",
        key: "build",
        parameters: &["StringBuilder"],
        parameter_names: &["builder"],
        result: "string",
        effects: &["alloc"],
        doc: "Returns the text the builder holds as a new string. The builder stays usable.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Str.builder",
        module: "std/string",
        key: "builder",
        result: "StringBuilder",
        effects: &["alloc"],
        doc: "Creates an empty `StringBuilder`, for building a string from many pieces.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Str.byteAt",
        module: "std/string",
        key: "byteAt",
        parameters: &["string", "int"],
        parameter_names: &["text", "index"],
        result: "int",
        doc: "Returns the byte at a byte offset, from 0 to 255. Panics when the offset is outside the text.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Str.charAt",
        module: "std/string",
        key: "charAt",
        parameters: &["string", "int"],
        parameter_names: &["text", "index"],
        result: "char",
        doc: "Returns the character that starts at a byte offset. Panics when the offset is outside the text, at its end, or inside a character.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Str.charCount",
        module: "std/string",
        key: "charCount",
        parameters: &["string"],
        parameter_names: &["text"],
        result: "int",
        doc: "Returns the number of characters (code points) in the text, which can be less than its `length` in bytes.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Str.chars",
        module: "std/string",
        key: "chars",
        parameters: &["string"],
        parameter_names: &["text"],
        result: "Array<char>",
        effects: &["alloc"],
        check: "fixed",
        doc: "Returns the characters of the text in order, one for each code point.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Str.concat",
        module: "std/string",
        key: "concat",
        parameters: &["string", "string"],
        parameter_names: &["first", "second"],
        result: "string",
        effects: &["alloc"],
        doc: "Returns `first` followed by `second` as one string.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Str.contains",
        module: "std/string",
        key: "contains",
        parameters: &["string", "string"],
        parameter_names: &["text", "needle"],
        result: "bool",
        doc: "Tells whether `needle` occurs in the text. An empty `needle` is always found.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Str.endsWith",
        module: "std/string",
        key: "endsWith",
        parameters: &["string", "string"],
        parameter_names: &["text", "suffix"],
        result: "bool",
        doc: "Tells whether the text ends with `suffix`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Str.fromChar",
        module: "std/string",
        key: "fromChar",
        parameters: &["char"],
        parameter_names: &["character"],
        result: "string",
        effects: &["alloc"],
        doc: "Returns a string that holds the one character.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Str.indexOf",
        module: "std/string",
        key: "indexOf",
        parameters: &["string", "string"],
        parameter_names: &["text", "needle"],
        result: "Option<int>",
        effects: &["alloc"],
        check: "fixed",
        doc: "Returns the byte offset of the first `needle` in the text, or `None` when it does not occur. An empty `needle` gives `Some(0)`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Str.join",
        module: "std/string",
        key: "join",
        parameters: &["Array<string>", "string"],
        parameter_names: &["parts", "separator"],
        result: "string",
        effects: &["alloc"],
        check: "fixed",
        doc: "Returns the parts as one string, with `separator` between each pair.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Str.length",
        module: "std/string",
        key: "length",
        parameters: &["string"],
        parameter_names: &["text"],
        result: "int",
        doc: "Returns the length of the text in bytes, not in characters.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Str.nextChar",
        module: "std/string",
        key: "nextChar",
        parameters: &["string", "int"],
        parameter_names: &["text", "index"],
        result: "int",
        doc: "Returns the byte offset after the character that starts at `index`. Panics when `index` is not the start of a character.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Str.repeat",
        module: "std/string",
        key: "repeat",
        parameters: &["string", "int"],
        parameter_names: &["text", "count"],
        result: "Option<string>",
        effects: &["alloc"],
        doc: "Returns the text written `count` times in a row, or `None` when `count` is negative or the length would overflow.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Str.replace",
        module: "std/string",
        key: "replace",
        parameters: &["string", "string", "string"],
        parameter_names: &["text", "search", "replacement"],
        result: "string",
        effects: &["alloc"],
        doc: "Replaces every occurrence of `search`, left to right and without overlaps. An empty `search` gives the text back unchanged.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Str.slice",
        module: "std/string",
        key: "slice",
        parameters: &["string", "int", "int"],
        parameter_names: &["text", "start", "end"],
        result: "Option<string>",
        effects: &["alloc"],
        doc: "Returns the text from byte offset `start` up to but not including `end`. Gives `None` when an offset is outside the text or inside a character, or `start` is after `end`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Str.sliceFrom",
        module: "std/string",
        key: "sliceFrom",
        parameters: &["string", "int"],
        parameter_names: &["text", "start"],
        result: "string",
        effects: &["alloc"],
        doc: "Returns the text from byte offset `start` to the end. Panics when `start` is outside the text or inside a character.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Str.split",
        module: "std/string",
        key: "split",
        parameters: &["string", "string"],
        parameter_names: &["text", "separator"],
        result: "Option<Array<string>>",
        effects: &["alloc"],
        check: "fixed",
        doc: "Splits the text at every `separator` and returns the pieces, empty ones included. An empty `separator` gives `None`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Str.startsWith",
        module: "std/string",
        key: "startsWith",
        parameters: &["string", "string"],
        parameter_names: &["text", "prefix"],
        result: "bool",
        doc: "Tells whether the text starts with `prefix`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Str.trim",
        module: "std/string",
        key: "trim",
        parameters: &["string"],
        parameter_names: &["text"],
        result: "string",
        effects: &["alloc"],
        doc: "Removes ASCII white space (space, tab, line feed, vertical tab, form feed, carriage return) from both ends of the text.",
        ..StdFuncRow::DEFAULT
    },
];

pub(crate) fn list_string_types() -> Vec<StdType> {
    let functions = STRING_FUNCS
        .iter()
        .filter(|builtin| {
            builtin.result == "StringBuilder" || builtin.parameters.contains(&"StringBuilder")
        })
        .map(|builtin| SmolStr::new(builtin.key))
        .collect();
    vec![StdType {
        module: SmolStr::new_static("std/string"),
        name: SmolStr::new_static("StringBuilder"),
        type_parameters: SmolStr::default(),
        functions,
        doc:
            "A growing buffer of text, filled with `append` and `appendChar` and read with `build`."
                .to_owned(),
    }]
}

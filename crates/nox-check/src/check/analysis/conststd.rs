//! Standard library functions evaluated at compile time inside `@const` (`check/conststd.nra`)

use std::fmt::Write as _;
use std::sync::Arc;

use crate::check::check::ConstValue;
use crate::types::Type;

const MAX_EXACT_FLOAT: i64 = 9_007_199_254_740_992;

/// Outcome of evaluating a std function during `@const` evaluation
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum StdOutcome {
    Unsupported,
    Value(ConstValue),
    Some(ConstValue),
    None,
    Ok(ConstValue),
    Err(ConstValue),
}

/// Wraps an integer to the bit-width and signedness of `ty`
#[must_use]
pub(crate) const fn wrap_integer(ty: &Type, value: i64) -> i64 {
    match ty {
        Type::TI8 => ((value & 0xff) ^ 0x80) - 0x80,
        Type::TI16 => ((value & 0xffff) ^ 0x8000) - 0x8000,
        Type::TI32 => ((value & 0xffff_ffff) ^ 0x8000_0000) - 0x8000_0000,
        Type::TU8 => value & 0xff,
        Type::TU16 => value & 0xffff,
        Type::TU32 => value & 0xffff_ffff,
        _ => value,
    }
}

#[must_use]
pub(crate) fn call_std_function(
    name: &str,
    values: &[ConstValue],
    argument_types: &[Type],
) -> StdOutcome {
    let Some((prefix, member)) = name.split_once('.') else {
        return StdOutcome::Unsupported;
    };
    if let Some((sized_type, bits, signed)) = find_sized_spec(prefix) {
        return call_sized_function(&sized_type, bits, signed, member, values, argument_types);
    }
    match prefix {
        "Bytes" => call_bytes_function(member, values),
        "F32" => call_f32_function(member, values, argument_types),
        "Libm" => call_libm_function(member, values),
        _ => StdOutcome::Unsupported,
    }
}

fn find_sized_spec(prefix: &str) -> Option<(Type, u32, bool)> {
    match prefix {
        "I8" => Some((Type::TI8, 8, true)),
        "I16" => Some((Type::TI16, 16, true)),
        "I32" => Some((Type::TI32, 32, true)),
        "U8" => Some((Type::TU8, 8, false)),
        "U16" => Some((Type::TU16, 16, false)),
        "U32" => Some((Type::TU32, 32, false)),
        "U64" => Some((Type::TU64, 64, false)),
        _ => None,
    }
}

const fn read_number(value: &ConstValue) -> i64 {
    match value {
        ConstValue::Integer(number) => *number,
        _ => 0,
    }
}

const fn read_real(value: &ConstValue) -> f64 {
    match value {
        ConstValue::Float(number) => *number,
        _ => 0.0,
    }
}

fn read_words(value: &ConstValue) -> &str {
    match value {
        ConstValue::Text(text) => text,
        _ => "",
    }
}

const fn fits_type(target: &Type, is_source_wide: bool, number: i64) -> bool {
    if matches!(target, Type::TU64) {
        return is_source_wide || number >= 0;
    }
    if is_source_wide && number < 0 {
        return false;
    }
    wrap_integer(target, number) == number
}

fn call_sized_function(
    ty: &Type,
    bits: u32,
    signed: bool,
    member: &str,
    values: &[ConstValue],
    argument_types: &[Type],
) -> StdOutcome {
    match member {
        "toString" => {
            let number = read_number(&values[0]);
            if *ty == Type::TU64 {
                StdOutcome::Value(ConstValue::Text(
                    u64::from_ne_bytes(number.to_ne_bytes()).to_string(),
                ))
            } else {
                StdOutcome::Value(ConstValue::Text(number.to_string()))
            }
        }
        "parse" => match parse_int_bits(
            read_words(&values[0]),
            read_number(&values[1]),
            bits,
            signed,
            true,
        ) {
            Ok(raw) => {
                let wrapped = wrap_integer(ty, i64::from_ne_bytes(raw.to_ne_bytes()));
                StdOutcome::Ok(ConstValue::Integer(wrapped))
            }
            Err(message) => StdOutcome::Err(ConstValue::Text(message)),
        },
        "from" | "wrap" => StdOutcome::Value(ConstValue::Integer(wrap_integer(
            ty,
            read_number(&values[0]),
        ))),
        "tryFrom" => {
            let number = read_number(&values[0]);
            if fits_type(ty, argument_types[0] == Type::TU64, number) {
                StdOutcome::Some(ConstValue::Integer(number))
            } else {
                StdOutcome::None
            }
        }
        "addChecked" | "subChecked" | "mulChecked" => {
            compute_checked(ty, member, read_number(&values[0]), read_number(&values[1]))
                .map_or(StdOutcome::None, StdOutcome::Some)
        }
        _ => StdOutcome::Unsupported,
    }
}

fn compute_checked(ty: &Type, member: &str, left: i64, right: i64) -> Option<ConstValue> {
    if *ty == Type::TU64 {
        let lhs = u64::from_ne_bytes(left.to_ne_bytes());
        let rhs = u64::from_ne_bytes(right.to_ne_bytes());
        let exact = match member {
            "addChecked" => lhs.checked_add(rhs)?,
            "subChecked" => lhs.checked_sub(rhs)?,
            _ => lhs.checked_mul(rhs)?,
        };
        return Some(ConstValue::Integer(i64::from_ne_bytes(exact.to_ne_bytes())));
    }
    let exact = match member {
        "addChecked" => left.checked_add(right)?,
        "subChecked" => left.checked_sub(right)?,
        _ => left.checked_mul(right)?,
    };
    (wrap_integer(ty, exact) == exact).then_some(ConstValue::Integer(exact))
}

/// Parses `text` in `base` into raw two's-complement bits for `bits`/`is_signed`
pub(crate) fn parse_int_bits(
    text: &str,
    base: i64,
    bits: u32,
    is_signed: bool,
    show_bounds: bool,
) -> Result<u64, String> {
    if !(2..=36).contains(&base) {
        return Err("base must be between 2 and 36".to_owned());
    }
    let base_u64 = u64::try_from(base).unwrap_or(10);
    let bytes = text.as_bytes();
    let neg = bytes.first() == Some(&b'-');
    let start = usize::from(neg);
    if start >= bytes.len() {
        return Err(if bytes.is_empty() {
            "empty string"
        } else {
            "no digits after '-'"
        }
        .to_owned());
    }
    let all_ones = if bits == 64 {
        u64::MAX
    } else {
        (1_u64 << bits) - 1
    };
    let limit = if is_signed {
        if neg {
            1_u64 << (bits - 1)
        } else {
            (1_u64 << (bits - 1)) - 1
        }
    } else if neg {
        0
    } else {
        all_ones
    };
    let mut acc: u64 = 0;
    let mut overflow = false;
    for &ch in &bytes[start..] {
        let digit = match ch {
            b'0'..=b'9' => ch - b'0',
            b'a'..=b'z' => ch - b'a' + 10,
            b'A'..=b'Z' => ch - b'A' + 10,
            _ => 99,
        };
        let digit_u64 = u64::from(digit);
        if digit_u64 >= base_u64 {
            return Err("invalid digit for the base".to_owned());
        }
        if !overflow {
            if digit_u64 > limit || acc > (limit - digit_u64) / base_u64 {
                if !show_bounds {
                    return Err(format!("number does not fit in {bits} bits"));
                }
                overflow = true;
            } else {
                acc = acc * base_u64 + digit_u64;
            }
        }
    }
    if overflow {
        if is_signed {
            let half = 1_u64 << (bits - 1);
            return Err(format!(
                "number does not fit in {bits} bits (-{half} to {})",
                half - 1
            ));
        }
        return Err(format!(
            "number does not fit in {bits} bits (0 to {all_ones})"
        ));
    }
    Ok(if neg { acc.wrapping_neg() } else { acc })
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "Narra F32 runtime truncates f64 values and integer inputs to f32"
)]
#[expect(
    clippy::cast_precision_loss,
    reason = "MAX_EXACT_FLOAT guard rejects integers above 2^53 before casting to f32"
)]
fn call_f32_function(member: &str, values: &[ConstValue], argument_types: &[Type]) -> StdOutcome {
    match member {
        "from" => {
            if let ConstValue::Float(number) = values[0] {
                return StdOutcome::Value(ConstValue::Float(f64::from(number as f32)));
            }
            let whole = read_number(&values[0]);
            let is_wide = argument_types[0] == Type::TU64;
            if (is_wide && whole < 0) || !(-MAX_EXACT_FLOAT..=MAX_EXACT_FLOAT).contains(&whole) {
                return StdOutcome::Unsupported;
            }
            StdOutcome::Value(ConstValue::Float(f64::from(whole as f32)))
        }
        "truncate" => float_truncate(read_real(&values[0])).map_or(StdOutcome::None, |whole| {
            StdOutcome::Some(ConstValue::Integer(whole))
        }),
        "toString" => {
            let text = f32_to_string(read_real(&values[0]) as f32);
            StdOutcome::Value(ConstValue::Text(text))
        }
        _ => StdOutcome::Unsupported,
    }
}

/// Converts a finite float within `i64` range by truncating toward zero
#[must_use]
#[expect(
    clippy::cast_possible_truncation,
    reason = "range check against i64 bounds guarantees value fits before truncating"
)]
#[expect(
    clippy::cast_precision_loss,
    reason = "i64::MIN (-2^63) is exact in IEEE 754 f64"
)]
pub(crate) fn float_truncate(value: f64) -> Option<i64> {
    let min_i64 = i64::MIN as f64;
    let max_i64_upper = -min_i64;
    (min_i64..max_i64_upper)
        .contains(&value)
        .then_some(value as i64)
}

fn f32_to_string(value: f32) -> String {
    format_float_string(
        value.is_nan(),
        value.is_infinite(),
        value.is_sign_positive(),
        8,
        |prec| {
            let candidate = format!("{value:.prec$e}");
            let exact = candidate.parse::<f32>().ok() == Some(value);
            (candidate, exact)
        },
    )
}

/// Formats `f64` matching C runtime `lstr_from_f64`
#[must_use]
pub(crate) fn f64_to_string(value: f64) -> String {
    format_float_string(
        value.is_nan(),
        value.is_infinite(),
        value.is_sign_positive(),
        16,
        |prec| {
            let candidate = format!("{value:.prec$e}");
            let exact = candidate.parse::<f64>().ok() == Some(value);
            (candidate, exact)
        },
    )
}

fn format_float_string(
    is_nan: bool,
    is_infinite: bool,
    is_sign_positive: bool,
    max_prec: usize,
    mut step: impl FnMut(usize) -> (String, bool),
) -> String {
    if is_nan {
        return "nan".to_owned();
    }
    if is_infinite {
        return if is_sign_positive { "inf" } else { "-inf" }.to_owned();
    }
    let mut best = String::new();
    for prec in 0..=max_prec {
        let (candidate, exact) = step(prec);
        best = candidate;
        if exact {
            break;
        }
    }
    from_scientific(&best)
}

fn from_scientific(sci: &str) -> String {
    let mut out = String::new();
    let (negative, mantissa_and_exp) = sci
        .strip_prefix('-')
        .map_or((false, sci), |rest| (true, rest));
    if negative {
        out.push('-');
    }
    let (mantissa, exp_str) = mantissa_and_exp.split_once('e').unwrap_or(("0", "0"));
    let mut digits: Vec<u8> = mantissa.bytes().filter(|&byte| byte != b'.').collect();
    let exponent: i32 = exp_str.parse().unwrap_or(0);
    while digits.len() > 1 && digits.last() == Some(&b'0') {
        digits.pop();
    }
    let point = exponent + 1;
    if digits == *b"0" {
        out.push_str("0.0");
    } else if (1..=21).contains(&point) {
        let point_usize = usize::try_from(point).unwrap_or(0);
        for index in 0..point_usize {
            let digit = digits.get(index).copied().unwrap_or(b'0');
            out.push(char::from(digit));
        }
        out.push('.');
        if digits.len() > point_usize {
            for &digit in &digits[point_usize..] {
                out.push(char::from(digit));
            }
        } else {
            out.push('0');
        }
    } else if (-5..=0).contains(&point) {
        out.push_str("0.");
        for _ in point..0 {
            out.push('0');
        }
        for &digit in &digits {
            out.push(char::from(digit));
        }
    } else {
        out.push(char::from(digits[0]));
        if digits.len() > 1 {
            out.push('.');
            for &digit in &digits[1..] {
                out.push(char::from(digit));
            }
        }
        let sign = if exponent < 0 { '-' } else { '+' };
        let _ = write!(out, "e{sign}{}", exponent.unsigned_abs());
    }
    out
}

fn call_libm_function(member: &str, values: &[ConstValue]) -> StdOutcome {
    // Only the functions IEEE 754 rounds exactly; sin, cos, tan, atan2, exp, log and pow stay out
    let number = read_real(&values[0]);
    let result = match member {
        "floor" => number.floor(),
        "ceil" => number.ceil(),
        "round" => number.round(),
        "trunc" => number.trunc(),
        _ => return StdOutcome::Unsupported,
    };
    StdOutcome::Value(ConstValue::Float(result))
}

fn read_bytes(value: &ConstValue) -> Vec<i64> {
    let ConstValue::Items(elements) = value else {
        return Vec::new();
    };
    elements.iter().map(read_number).collect()
}

fn make_bytes(numbers: &[i64]) -> ConstValue {
    ConstValue::Items(Arc::new(
        numbers
            .iter()
            .map(|&number| ConstValue::Integer(number))
            .collect(),
    ))
}

fn call_bytes_function(member: &str, values: &[ConstValue]) -> StdOutcome {
    if member == "fromString" {
        let items: Vec<ConstValue> = read_words(&values[0])
            .as_bytes()
            .iter()
            .map(|&byte| ConstValue::Integer(i64::from(byte)))
            .collect();
        return StdOutcome::Value(ConstValue::Items(Arc::new(items)));
    }
    let numbers = read_bytes(&values[0]);
    match member {
        "length" => StdOutcome::Value(ConstValue::Integer(
            i64::try_from(numbers.len()).unwrap_or(i64::MAX),
        )),
        "toArray" | "fromArray" => StdOutcome::Value(make_bytes(&numbers)),
        "at" => {
            let index = read_number(&values[1]);
            usize::try_from(index)
                .ok()
                .and_then(|slot| numbers.get(slot))
                .map_or(StdOutcome::None, |&byte| {
                    StdOutcome::Some(ConstValue::Integer(byte))
                })
        }
        "concat" => {
            let mut joined = numbers;
            joined.extend(read_bytes(&values[1]));
            StdOutcome::Value(make_bytes(&joined))
        }
        "slice" => {
            let start = read_number(&values[1]);
            let finish = read_number(&values[2]);
            if start < 0 || finish < start {
                return StdOutcome::None;
            }
            let Ok(start_u) = usize::try_from(start) else {
                return StdOutcome::None;
            };
            let Ok(finish_u) = usize::try_from(finish) else {
                return StdOutcome::None;
            };
            if finish_u > numbers.len() {
                return StdOutcome::None;
            }
            StdOutcome::Some(make_bytes(&numbers[start_u..finish_u]))
        }
        "toString" => {
            let raw: Vec<u8> = numbers
                .iter()
                .map(|&number| u8::try_from(number & 0xff).unwrap_or(0))
                .collect();
            match std::str::from_utf8(&raw) {
                Ok(text) => StdOutcome::Ok(ConstValue::Text(text.to_owned())),
                Err(error) => StdOutcome::Err(ConstValue::Text(format!(
                    "invalid UTF-8 at byte {}",
                    error.valid_up_to()
                ))),
            }
        }
        _ => StdOutcome::Unsupported,
    }
}

const fn ordering_tag(left: i64, right: i64) -> i64 {
    (left > right) as i64 - (left < right) as i64 + 1
}

/// Returns the `Ordering` tag (`0` Less, `1` Equal, `2` Greater) or `-1` when unsupported
#[must_use]
pub(crate) fn compare_scalars(ty: &Type, left: &ConstValue, right: &ConstValue) -> i64 {
    match left {
        ConstValue::Float(first) => {
            // The total order of the run time: a NaN is above every number and equal to NaN
            let second = read_real(right);
            if first.is_nan() {
                return if second.is_nan() { 1 } else { 2 };
            }
            if second.is_nan() {
                return 0;
            }
            i64::from(*first > second) - i64::from(*first < second) + 1
        }
        ConstValue::Integer(first) => {
            let second = read_number(right);
            if *ty == Type::TU64 {
                let lhs = u64::from_ne_bytes(first.to_ne_bytes());
                let rhs = u64::from_ne_bytes(second.to_ne_bytes());
                i64::from(lhs > rhs) - i64::from(lhs < rhs) + 1
            } else {
                ordering_tag(*first, second)
            }
        }
        ConstValue::Character(first) => {
            if let ConstValue::Character(second) = right {
                ordering_tag(i64::from(u32::from(*first)), i64::from(u32::from(*second)))
            } else {
                -1
            }
        }
        ConstValue::Boolean(first) => {
            if let ConstValue::Boolean(second) = right {
                ordering_tag(i64::from(*first), i64::from(*second))
            } else {
                -1
            }
        }
        ConstValue::Text(first) => match first.as_str().cmp(read_words(right)) {
            std::cmp::Ordering::Less => 0,
            std::cmp::Ordering::Equal => 1,
            std::cmp::Ordering::Greater => 2,
        },
        _ if *ty == Type::TBytes => compare_bytes(&read_bytes(left), &read_bytes(right)),
        _ => -1,
    }
}

fn compare_bytes(left: &[i64], right: &[i64]) -> i64 {
    for (&lhs, &rhs) in left.iter().zip(right.iter()) {
        if lhs != rhs {
            return ordering_tag(lhs, rhs);
        }
    }
    ordering_tag(
        i64::try_from(left.len()).unwrap_or(i64::MAX),
        i64::try_from(right.len()).unwrap_or(i64::MAX),
    )
}

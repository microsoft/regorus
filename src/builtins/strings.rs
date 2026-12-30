// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

#![allow(
    clippy::unseparated_literal_suffix,
    clippy::as_conversions,
    clippy::pattern_type_mismatch
)]

use crate::ast::{Expr, Ref};
use crate::builtins;
use crate::builtins::utils::{
    enforce_limit, ensure_args_count, ensure_array, ensure_numeric, ensure_object, ensure_string,
    ensure_string_collection,
};
use crate::lexer::Span;
use crate::number::Number;
use crate::value::Value;
use crate::*;

use aho_corasick::{AhoCorasick, MatchKind};
use anyhow::{bail, Result};

#[cfg(all(feature = "allocator-memory-limits", not(miri)))]
mod bigint_decimal;
mod go_is_print;
mod sprintf_format;

// Keep formatting directives bounded even when allocator memory limits are
// disabled. This caps both parsed width/precision values and the padding helper
// that materializes width.
const MAX_SPRINTF_WIDTH_OR_PRECISION: usize = 1_000_000;

pub fn register(m: &mut builtins::BuiltinsMap<&'static str, builtins::BuiltinFcn>) {
    m.insert("concat", (concat, 2));
    m.insert("contains", (contains, 2));
    m.insert("endswith", (endswith, 2));
    m.insert("format_int", (format_int, 2));
    m.insert("indexof", (indexof, 2));
    m.insert("indexof_n", (indexof_n, 2));
    m.insert("lower", (lower, 1));
    m.insert("replace", (replace, 3));
    m.insert("split", (split, 2));
    m.insert("sprintf", (sprintf, 2));
    m.insert("startswith", (startswith, 2));
    m.insert("strings.any_prefix_match", (any_prefix_match, 2));
    m.insert("strings.any_suffix_match", (any_suffix_match, 2));
    m.insert("strings.count", (strings_count, 2));
    m.insert("strings.replace_n", (replace_n, 2));
    m.insert("strings.reverse", (reverse, 1));
    m.insert("substring", (substring, 3));
    m.insert("trim", (trim, 2));
    m.insert("trim_left", (trim_left, 2));
    m.insert("trim_prefix", (trim_prefix, 2));
    m.insert("trim_right", (trim_right, 2));
    m.insert("trim_space", (trim_space, 1));
    m.insert("trim_suffix", (trim_suffix, 2));
    m.insert("upper", (upper, 1));
}

fn concat(span: &Span, params: &[Ref<Expr>], args: &[Value], _strict: bool) -> Result<Value> {
    let name = "concat";
    ensure_args_count(span, name, params, args, 2)?;
    let delimiter = ensure_string(name, &params[0], &args[0])?;
    let collection = ensure_string_collection(name, &params[1], &args[1])?;
    Ok(Value::String(collection.join(&delimiter).into()))
}

fn contains(span: &Span, params: &[Ref<Expr>], args: &[Value], _strict: bool) -> Result<Value> {
    let name = "contains";
    ensure_args_count(span, name, params, args, 2)?;
    let s1 = ensure_string(name, &params[0], &args[0])?;
    let s2 = ensure_string(name, &params[1], &args[1])?;
    Ok(Value::Bool(s1.contains(s2.as_ref())))
}

fn endswith(span: &Span, params: &[Ref<Expr>], args: &[Value], _strict: bool) -> Result<Value> {
    let name = "endswith";
    ensure_args_count(span, name, params, args, 2)?;
    let s1 = ensure_string(name, &params[0], &args[0])?;
    let s2 = ensure_string(name, &params[1], &args[1])?;
    Ok(Value::Bool(s1.ends_with(s2.as_ref())))
}

fn format_int(span: &Span, params: &[Ref<Expr>], args: &[Value], strict: bool) -> Result<Value> {
    let name = "format_int";
    ensure_args_count(span, name, params, args, 2)?;
    let mut n = ensure_numeric(name, &params[0], &args[0])?;
    let mut sign = "";
    if n < Number::from(0u64) {
        n = n.abs();
        sign = "-";
    }
    let n = n.floor();

    let base = ensure_numeric(name, &params[1], &args[1])?;

    let num = match base.as_u64() {
        Some(2) => n.format_bin(),
        Some(8) => n.format_octal(),
        Some(10) => n.format_decimal(),
        Some(16) => n.format_hex(),
        _ => {
            if strict {
                let span = params[1].span();
                bail!(span.error(&format!("`{name}` expects base to be one of 2, 8, 10, 16")));
            }

            return Ok(Value::Undefined);
        }
    };

    Ok(Value::String((sign.to_owned() + &num).into()))
}

fn indexof(span: &Span, params: &[Ref<Expr>], args: &[Value], _strict: bool) -> Result<Value> {
    let name = "indexof";
    ensure_args_count(span, name, params, args, 2)?;
    let s1 = ensure_string(name, &params[0], &args[0])?;
    let s2 = ensure_string(name, &params[1], &args[1])?;
    for (pos, (idx, _)) in s1.char_indices().enumerate() {
        if s1[idx..].starts_with(s2.as_ref()) {
            return Ok(Value::from(Number::from(pos)));
        }
    }
    Ok(Value::from(Number::from(-1i64)))
}

fn indexof_n(span: &Span, params: &[Ref<Expr>], args: &[Value], _strict: bool) -> Result<Value> {
    let name = "indexof_n";
    ensure_args_count(span, name, params, args, 2)?;
    let s1 = ensure_string(name, &params[0], &args[0])?;
    let s2 = ensure_string(name, &params[1], &args[1])?;

    let mut positions = vec![];
    for (pos, (idx, _)) in s1.char_indices().enumerate() {
        if s1[idx..].starts_with(s2.as_ref()) {
            positions.push(Value::from(Number::from(pos)));
            // Guard position vector growth while tracking matches.
            enforce_limit()?;
        }
    }
    Ok(Value::from_array(positions))
}

fn lower(span: &Span, params: &[Ref<Expr>], args: &[Value], _strict: bool) -> Result<Value> {
    let name = "lower";
    ensure_args_count(span, name, params, args, 1)?;
    let s = ensure_string(name, &params[0], &args[0])?;
    Ok(Value::String(s.to_lowercase().into()))
}

fn replace(span: &Span, params: &[Ref<Expr>], args: &[Value], _strict: bool) -> Result<Value> {
    let name = "replace";
    ensure_args_count(span, name, params, args, 3)?;
    let s = ensure_string(name, &params[0], &args[0])?;
    let old = ensure_string(name, &params[1], &args[1])?;
    let new = ensure_string(name, &params[2], &args[2])?;
    Ok(Value::String(s.replace(old.as_ref(), new.as_ref()).into()))
}

fn split(span: &Span, params: &[Ref<Expr>], args: &[Value], _strict: bool) -> Result<Value> {
    let name = "replace";
    ensure_args_count(span, name, params, args, 2)?;
    let s = ensure_string(name, &params[0], &args[0])?;
    let delimiter = ensure_string(name, &params[1], &args[1])?;

    // Handle https://github.com/microsoft/regorus/issues/291
    let parts: Vec<Value> = if delimiter.as_ref() == "" {
        // If delimiter is "", str::split returns a leading and trailing "" whereas Golang's split doesn't.
        // Therefore avoid str::split and instead return each char as a Value::String.
        s.chars()
            .map(|c| {
                let value = Value::from(c.to_string());
                // Guard part accumulation when splitting into characters.
                enforce_limit()?;
                Ok(value)
            })
            .collect::<Result<Vec<Value>>>()?
    } else {
        s.split(delimiter.as_ref())
            .map(|s| {
                let value = Value::String(s.into());
                // Guard part accumulation when splitting by delimiter.
                enforce_limit()?;
                Ok(value)
            })
            .collect::<Result<Vec<Value>>>()?
    };

    Ok(Value::from(parts))
}

fn to_string(v: &Value, unescape: bool) -> Result<String> {
    let mut output = String::new();
    append_formatted_value(&mut output, v, unescape, 0, false)?;
    Ok(output)
}

#[derive(Clone, Copy)]
enum Width {
    None,
    LeadingZeros(usize),
    Cell(usize),
    Decimals(usize),
}

#[derive(Clone, Copy, Default)]
struct FormatFlags {
    alternate: bool,
    zero: bool,
    plus: bool,
    minus: bool,
    space: bool,
}

#[derive(Clone, Copy, Default)]
struct FormatSpec {
    flags: FormatFlags,
    width: Option<usize>,
    precision: Option<usize>,
    bad_precision: bool,
    bad_width: bool,
    bad_index: bool,
}

impl FormatSpec {
    fn legacy_width(self) -> Width {
        match (self.width, self.precision) {
            (_, Some(precision)) => Width::Decimals(precision),
            (Some(width), None) if self.flags.zero && !self.flags.minus => {
                Width::LeadingZeros(width)
            }
            (Some(width), None) => Width::Cell(width),
            (None, None) => Width::None,
        }
    }
}

fn apply_width(w: Width, s: String) -> String {
    match w {
        Width::LeadingZeros(n) if n > s.len() => "0".repeat(n - s.len()) + &s,
        Width::Cell(n) if n > s.len() => " ".repeat(n - s.len()) + &s,
        _ => s,
    }
}

const LOWER_HEX: &[u8; 16] = b"0123456789abcdef";
const UPPER_HEX: &[u8; 16] = b"0123456789ABCDEF";

fn reserve_sprintf(out: &mut String, additional: usize) -> Result<()> {
    #[cfg(all(feature = "allocator-memory-limits", not(miri)))]
    crate::utils::limits::reserve_string(out, additional)?;
    #[cfg(any(not(feature = "allocator-memory-limits"), miri))]
    let _ = (out, additional);
    Ok(())
}

fn append_sprintf(out: &mut String, text: &str) -> Result<()> {
    reserve_sprintf(out, text.len())?;
    out.push_str(text);
    enforce_limit()
}

fn append_decimal(out: &mut String, number: &Number) -> Result<()> {
    #[cfg(all(feature = "allocator-memory-limits", not(miri)))]
    if crate::utils::limits::global_memory_limit().is_some() {
        if let Number::BigInt(value) = number {
            return bigint_decimal::append(out, value);
        }
    }
    append_sprintf(out, &number.format_decimal())
}

// Append a string quoted like Go's fmt `%q`. Precision truncates the input by
// Unicode scalar values before quoting, while width pads the quoted result by
// Unicode scalar values. `%+q` forces ASCII escapes and `%#q` uses a raw string
// whenever strconv.CanBackquote permits it.
fn append_go_quoted(out: &mut String, input: &str, spec: FormatSpec) -> Result<()> {
    let input = spec
        .precision
        .map_or(input, |precision| truncate_chars(input, precision));
    let raw = spec.flags.alternate && can_backquote(input);
    let content_len = if raw {
        input.chars().count().saturating_add(2)
    } else {
        go_quoted_len(input, spec.flags.plus, '"')
    };
    let padding = spec.width.unwrap_or_default().saturating_sub(content_len);
    let padding_char = if spec.flags.zero && !spec.flags.minus {
        '0'
    } else {
        ' '
    };

    if !spec.flags.minus {
        append_padding(out, padding, padding_char)?;
    }

    if raw {
        reserve_sprintf(
            out,
            input
                .len()
                .checked_add(2)
                .ok_or_else(|| anyhow::anyhow!("sprintf output size overflow"))?,
        )?;
        out.push('`');
        for c in input.chars() {
            out.push(c);
            enforce_limit()?;
        }
        out.push('`');
        enforce_limit()?;
    } else {
        append_go_quoted_body(out, input, spec.flags.plus, '"')?;
    }

    if spec.flags.minus {
        append_padding(out, padding, ' ')?;
    }
    Ok(())
}

fn append_go_quoted_body(
    out: &mut String,
    input: &str,
    ascii_only: bool,
    quote: char,
) -> Result<()> {
    // Reserve the complete UTF-8/escaped representation before copying. This
    // also protects the second quoting pass over a rendered BigInt collection.
    #[cfg(all(feature = "allocator-memory-limits", not(miri)))]
    if crate::utils::limits::global_memory_limit().is_some() {
        let bytes = input
            .chars()
            .try_fold(2usize, |len, c| {
                let escaped = go_quoted_len(c.encode_utf8(&mut [0; 4]), ascii_only, quote) - 2;
                len.checked_add(if escaped == 1 { c.len_utf8() } else { escaped })
            })
            .ok_or_else(|| anyhow::anyhow!("sprintf output size overflow"))?;
        reserve_sprintf(out, bytes)?;
    }
    out.push(quote);
    for c in input.chars() {
        match c {
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            '\\' => out.push_str("\\\\"),
            '\u{0007}' => out.push_str("\\a"),
            '\u{0008}' => out.push_str("\\b"),
            '\u{000C}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{000B}' => out.push_str("\\v"),
            c if go_is_print::is_print(c) && (!ascii_only || c.is_ascii()) => out.push(c),
            c if (c as u32) <= 0x7f => append_hex_escape(out, 'x', c as u32, 2),
            c if (c as u32) <= 0xffff => append_hex_escape(out, 'u', c as u32, 4),
            c => append_hex_escape(out, 'U', c as u32, 8),
        }
        enforce_limit()?;
    }
    out.push(quote);
    enforce_limit()
}

// Append a string like Go's fmt `%s`. Precision and width both count Unicode
// scalar values.
fn append_go_string(out: &mut String, input: &str, spec: FormatSpec) -> Result<()> {
    let input = spec
        .precision
        .map_or(input, |precision| truncate_chars(input, precision));
    append_left_padding(out, input.chars().count(), spec)?;
    append_sprintf(out, input)
}

// Append the UTF-8 bytes of a string like Go's fmt `%x` and `%X`. Precision
// counts input bytes, while width counts output characters.
fn append_go_hex(out: &mut String, input: &str, digits: &[u8; 16], spec: FormatSpec) -> Result<()> {
    let bytes = input.as_bytes();
    let bytes = spec
        .precision
        .and_then(|precision| bytes.get(..precision))
        .unwrap_or(bytes);
    let hex_len = bytes
        .len()
        .checked_mul(2)
        .ok_or_else(|| anyhow::anyhow!("sprintf output size overflow"))?;
    append_left_padding(out, hex_len, spec)?;
    reserve_sprintf(out, hex_len)?;
    for byte in bytes {
        out.push(digits[usize::from(byte >> 4)] as char);
        out.push(digits[usize::from(byte & 0x0f)] as char);
        enforce_limit()?;
    }
    Ok(())
}

fn append_left_padding(out: &mut String, content_len: usize, spec: FormatSpec) -> Result<()> {
    let padding = spec.width.unwrap_or_default().saturating_sub(content_len);
    append_padding(out, padding, if spec.flags.zero { '0' } else { ' ' })
}

fn append_padding(out: &mut String, count: usize, padding_char: char) -> Result<()> {
    if count > MAX_SPRINTF_WIDTH_OR_PRECISION {
        bail!("sprintf padding is outside the supported range");
    }
    reserve_sprintf(
        out,
        count
            .checked_mul(padding_char.len_utf8())
            .ok_or_else(|| anyhow::anyhow!("sprintf output size overflow"))?,
    )?;
    for _ in 0..count {
        out.push(padding_char);
        enforce_limit()?;
    }
    Ok(())
}

fn can_backquote(s: &str) -> bool {
    s.chars()
        .all(|c| c != '`' && c != '\u{FEFF}' && c != '\u{007F}' && (c >= ' ' || c == '\t'))
}

fn truncate_chars(s: &str, count: usize) -> &str {
    s.char_indices()
        .nth(count)
        .map_or(s, |(byte_index, _)| &s[..byte_index])
}

fn go_quoted_len(s: &str, ascii_only: bool, quote: char) -> usize {
    s.chars().fold(2usize, |len, c| {
        let escaped_len = match c {
            c if c == quote => 2,
            '\\' | '\u{0007}' | '\u{0008}' | '\u{000C}' | '\n' | '\r' | '\t' | '\u{000B}' => 2,
            c if go_is_print::is_print(c) && (!ascii_only || c.is_ascii()) => 1,
            c if (c as u32) <= 0x7f => 4,
            c if (c as u32) <= 0xffff => 6,
            _ => 10,
        };
        len.saturating_add(escaped_len)
    })
}

fn append_go_quoted_rune(out: &mut String, value: i64, spec: FormatSpec) -> Result<()> {
    let rune = u32::try_from(value)
        .ok()
        .and_then(char::from_u32)
        .unwrap_or('\u{FFFD}');
    let mut encoded = [0u8; 4];
    let rune = rune.encode_utf8(&mut encoded);
    let content_len = go_quoted_len(rune, spec.flags.plus, '\'');
    let padding = spec.width.unwrap_or_default().saturating_sub(content_len);
    let padding_char = if spec.flags.zero && !spec.flags.minus {
        '0'
    } else {
        ' '
    };

    if !spec.flags.minus {
        append_padding(out, padding, padding_char)?;
    }
    append_go_quoted_body(out, rune, spec.flags.plus, '\'')?;
    if spec.flags.minus {
        append_padding(out, padding, ' ')?;
    }
    Ok(())
}

fn append_go_quoted_value(out: &mut String, value: &Value, spec: FormatSpec) -> Result<()> {
    match value {
        Value::String(value) => append_go_quoted(out, value.as_ref(), spec),
        Value::Number(Number::Int(value)) => append_go_quoted_rune(out, *value, spec),
        Value::Number(Number::UInt(value)) if *value <= i64::MAX as u64 => {
            append_go_quoted_rune(out, *value as i64, spec)
        }
        Value::Number(number @ (Number::UInt(_) | Number::BigInt(_))) => {
            append_sprintf(out, "%!q(big.Int=")?;
            append_decimal(out, number)?;
            append_sprintf(out, ")")
        }
        Value::Number(Number::Float(value)) => {
            append_sprintf(out, "%!q(float64=")?;
            append_go_float_value(out, value, spec)?;
            append_sprintf(out, ")")
        }
        value => {
            let mut rendered = String::new();
            append_value_string(&mut rendered, value, false, 0)?;
            append_go_quoted(out, &rendered, spec)
        }
    }
}

// Go renders an invalid %q float operand using the supplied flags, width, and
// precision as a nested %v conversion.
fn append_go_float_value(out: &mut String, value: &f64, spec: FormatSpec) -> Result<()> {
    let value = format_go_float_v(*value, spec.precision, spec.flags.alternate)?;
    let (sign, value) = if let Some(rest) = value.strip_prefix('-') {
        ("-", rest)
    } else if spec.flags.plus {
        ("+", value.as_str())
    } else if spec.flags.space {
        (" ", value.as_str())
    } else {
        ("", value.as_str())
    };
    let padding = spec
        .width
        .unwrap_or_default()
        .saturating_sub(value.len() + sign.len());
    let padding_char = if spec.flags.zero && !spec.flags.minus {
        '0'
    } else {
        ' '
    };
    if !spec.flags.minus && padding_char == ' ' {
        append_padding(out, padding, ' ')?;
    }
    append_sprintf(out, sign)?;
    if !spec.flags.minus && padding_char == '0' {
        append_padding(out, padding, '0')?;
    }
    append_float_checked(out, value)?;
    if spec.flags.minus {
        append_padding(out, padding, ' ')?;
    }
    Ok(())
}

// The formatter can emit long runs of zeroes in a single write. Split those
// writes so the allocator limit is observed before the entire output exists.
fn append_float_checked(out: &mut String, text: &str) -> Result<()> {
    const CHUNK: usize = 256;
    let mut start = 0;
    while start < text.len() {
        let mut end = core::cmp::min(start + CHUNK, text.len());
        while !text.is_char_boundary(end) {
            end -= 1;
        }
        append_sprintf(out, &text[start..end])?;
        start = end;
    }
    Ok(())
}

fn format_float_checked(args: core::fmt::Arguments<'_>) -> Result<String> {
    struct CheckedWriter {
        output: String,
        error: Option<anyhow::Error>,
    }
    impl core::fmt::Write for CheckedWriter {
        fn write_str(&mut self, s: &str) -> core::fmt::Result {
            match append_float_checked(&mut self.output, s) {
                Ok(()) => Ok(()),
                Err(error) => {
                    self.error = Some(error);
                    Err(core::fmt::Error)
                }
            }
        }
    }
    let mut writer = CheckedWriter {
        output: String::new(),
        error: None,
    };
    if core::fmt::write(&mut writer, args).is_err() {
        return Err(writer
            .error
            .unwrap_or_else(|| anyhow::anyhow!("float formatting failed")));
    }
    Ok(writer.output)
}

// Go's %v precision for floats is the number of significant digits, using the
// same general-format threshold as %g. The alternate form retains trailing
// zeroes up to that precision.
fn format_go_float_v(value: f64, precision: Option<usize>, alternate: bool) -> Result<String> {
    if !value.is_finite() {
        return Ok(value.to_string());
    }
    // Rust's formatter stores its precision in u16. Fixed notation can need
    // three more fractional places than the requested significant digits.
    if precision.unwrap_or(0) > u16::MAX as usize - 3 {
        bail!("sprintf float precision is outside the supported range");
    }
    let requested = precision
        .unwrap_or_else(|| {
            if alternate && value != 0.0 {
                let shortest = format!("{value:e}");
                shortest
                    .split('e')
                    .next()
                    .unwrap_or("")
                    .chars()
                    .filter(|c| c.is_ascii_digit())
                    .count()
                    .max(6)
            } else {
                6
            }
        })
        .max(1);
    let p = if !alternate {
        requested.min(1100)
    } else {
        requested
    };
    if precision.is_none() && !alternate {
        let exponent = if value == 0.0 {
            0
        } else {
            decimal_exponent(value)
        };
        if (-4..6).contains(&exponent) {
            return Ok(value.to_string());
        }
        let rendered = format!("{value:e}");
        let (mantissa, exponent) = rendered.split_once('e').expect("scientific exponent");
        return Ok(format!("{mantissa}e{:+03}", exponent.parse::<i32>()?));
    }
    // Determine the exponent after rounding to significant digits.
    let rounded = format_float_checked(format_args!("{value:.digits$e}", digits = p - 1))?;
    let (mantissa, exp) = rounded.split_once('e').expect("scientific exponent");
    let exponent: i32 = exp.parse()?;
    let scientific = exponent >= if precision.is_none() { 6 } else { p as i32 } || exponent < -4;
    let rendered = if scientific {
        let mantissa = if alternate {
            mantissa
        } else {
            trim_fraction_zeros(mantissa)
        };
        let dot = if alternate && !mantissa.contains('.') {
            "."
        } else {
            ""
        };
        format_float_checked(format_args!("{mantissa}{dot}e{exponent:+03}"))?
    } else {
        let fraction_digits = (p as i32 - exponent - 1).max(0) as usize;
        let mut fixed = format_float_checked(format_args!("{value:.fraction_digits$}"))?;
        if alternate && !fixed.contains('.') {
            fixed.push('.');
        }
        if !alternate {
            fixed = trim_fraction_zeros(&fixed).to_owned();
        }
        fixed
    };
    Ok(rendered)
}

// `f64::log10` requires libm in genuine no_std builds. Rust's core formatter
// already computes the normalized scientific representation we need, so parse
// its small decimal exponent instead of introducing a platform math symbol.
fn decimal_exponent(value: f64) -> i32 {
    format!("{value:e}")
        .rsplit_once('e')
        .and_then(|(_, exponent)| exponent.parse().ok())
        .unwrap_or_default()
}

fn trim_fraction_zeros(value: &str) -> &str {
    if value.contains('.') {
        value.trim_end_matches('0').trim_end_matches('.')
    } else {
        value
    }
}

fn append_value_string(
    out: &mut String,
    value: &Value,
    unescape: bool,
    depth: usize,
) -> Result<()> {
    append_formatted_value(out, value, unescape, depth, true)
}

fn append_formatted_value(
    out: &mut String,
    value: &Value,
    unescape: bool,
    depth: usize,
    quoted: bool,
) -> Result<()> {
    enum Frame<'a> {
        Value(&'a Value, bool, usize),
        Sequence(
            Box<dyn Iterator<Item = &'a Value> + 'a>,
            bool,
            usize,
            &'static str,
        ),
        Object(crate::value::Iter<'a>, bool, usize),
        Text(&'static str),
    }
    let mut pending = vec![Frame::Value(value, unescape, depth)];
    while let Some(frame) = pending.pop() {
        enforce_limit()?;
        let (value, unescape, depth) = match frame {
            Frame::Value(value, unescape, depth) => (value, unescape, depth),
            Frame::Text(text) => {
                append_sprintf(out, text)?;
                continue;
            }
            Frame::Sequence(mut values, first, depth, close) => {
                if let Some(value) = values.next() {
                    if !first {
                        append_sprintf(out, ", ")?;
                    }
                    pending.push(Frame::Sequence(values, false, depth, close));
                    pending.push(Frame::Value(value, true, depth));
                } else {
                    append_sprintf(out, close)?;
                }
                continue;
            }
            Frame::Object(mut values, first, depth) => {
                if let Some((key, value)) = values.next() {
                    if !first {
                        append_sprintf(out, ", ")?;
                    }
                    pending.push(Frame::Object(values, false, depth));
                    pending.push(Frame::Value(value, true, depth));
                    pending.push(Frame::Text(": "));
                    pending.push(Frame::Value(key, true, depth));
                } else {
                    append_sprintf(out, "}")?;
                }
                continue;
            }
        };
        if quoted && depth > 128 {
            return Err(anyhow::Error::new(crate::utils::depth::DepthExceeded(128))
                .context("sprintf value nesting limit exceeded"));
        }
        match value {
            Value::Null => append_sprintf(out, "null")?,
            Value::Bool(value) => append_sprintf(out, if *value { "true" } else { "false" })?,
            Value::String(value) if unescape && quoted => {
                append_go_quoted_body(out, value.as_ref(), false, '"')?
            }
            Value::String(value) if unescape => {
                append_sprintf(out, &serde_json::to_string(value.as_ref())?)?
            }
            Value::String(value) => append_sprintf(out, value.as_ref())?,
            Value::Number(value) => append_decimal(out, value)?,
            Value::Array(values) => {
                append_sprintf(out, "[")?;
                pending.push(Frame::Sequence(
                    Box::new(values.iter()),
                    true,
                    depth.saturating_add(1),
                    "]",
                ));
            }
            Value::Set(values) => {
                if values.is_empty() && quoted {
                    append_sprintf(out, "set()")?;
                    continue;
                }
                append_sprintf(out, "{")?;
                pending.push(Frame::Sequence(
                    Box::new(values.iter()),
                    true,
                    depth.saturating_add(1),
                    "}",
                ));
            }
            Value::Object(values) => {
                append_sprintf(out, "{")?;
                pending.push(Frame::Object(
                    values.iter_sorted(),
                    true,
                    depth.saturating_add(1),
                ));
            }
            Value::Undefined => append_sprintf(out, "#undefined")?,
        }
    }
    enforce_limit()
}

fn append_hex_escape(out: &mut String, prefix: char, value: u32, digits: usize) {
    out.push('\\');
    out.push(prefix);
    for digit in (0..digits).rev() {
        let nibble = ((value >> (digit * 4)) & 0x0f) as usize;
        out.push(LOWER_HEX[nibble] as char);
    }
}

fn sprintf(span: &Span, params: &[Ref<Expr>], args: &[Value], _strict: bool) -> Result<Value> {
    let name = "sprintf";
    ensure_args_count(span, name, params, args, 2)?;
    let fmt = ensure_string(name, &params[0], &args[0])?;
    let args = ensure_array(name, &params[1], args[1].clone())?;

    let mut s = String::default();
    let mut args_idx = 0usize;
    let mut cursor = 0usize;
    let mut reordered = false;
    let args_span = params[1].span();
    let format_span = params[0].span();
    loop {
        let Some(percent_offset) = fmt[cursor..].find('%') else {
            append_sprintf(&mut s, &fmt[cursor..])?;
            break;
        };
        let percent = cursor + percent_offset;
        append_sprintf(&mut s, &fmt[cursor..percent])?;

        let (spec, verb, next_cursor) = sprintf_format::parse(
            fmt.as_ref(),
            percent + 1,
            args.as_ref(),
            &mut args_idx,
            &mut reordered,
            args_span,
            format_span,
        )?;
        cursor = next_cursor;

        if verb == '%' {
            append_sprintf(&mut s, "%")?;
            continue;
        }

        if spec.bad_width {
            append_sprintf(&mut s, "%!(BADWIDTH)")?;
        }
        if spec.bad_precision {
            append_sprintf(&mut s, "%!(BADPREC)")?;
        }
        if spec.bad_index {
            append_sprintf(&mut s, "%!")?;
            append_sprintf(&mut s, verb.encode_utf8(&mut [0; 4]))?;
            append_sprintf(&mut s, "(BADINDEX)")?;
            continue;
        }

        if verb != 'q'
            && (spec.flags.alternate || spec.flags.plus || spec.flags.minus || spec.flags.space)
        {
            bail!(format_span.error(
                "sprintf flags '#', '+', '-' and space are currently supported only for %q"
            ));
        }

        if args_idx >= args.len() {
            bail!(args_span
                .error(format!("no argument specified for format verb {args_idx}").as_str()));
        }
        let arg = &args[args_idx];
        args_idx += 1;

        let combines_width_and_precision =
            verb == 'q' || matches!((verb, arg), ('s' | 'x' | 'X', Value::String(_)));
        if !combines_width_and_precision && spec.width.is_some() && spec.precision.is_some() {
            bail!(format_span.error(
                "sprintf combined width and precision are currently supported only for %q and for strings with %s, %x and %X"
            ));
        }
        let width = spec.legacy_width();

        // Handle Golang flags.
        let emit_sign = false;
        let leave_space_for_elided_sign = false;

        let get_sign_value = |f: &Number| match (emit_sign, f) {
            (_, v) if v < &Number::from(0.0) => ("-", v.clone()),
            (true, v) => ("+", v.clone()),
            (false, v) if leave_space_for_elided_sign => (" ", v.clone()),
            (false, v) => ("", v.clone()),
        };

        // Handle Golang printing verbs.
        // https://pkg.go.dev/fmt
        match (verb, arg) {
            ('s', Value::String(sv)) => append_go_string(&mut s, sv.as_ref(), spec)?,
            ('s', v) => s += &to_string(v, false)?,

            ('v', _) => s += &to_string(arg, false)?,
            ('t', Value::Bool(value)) => s += if *value { "true" } else { "false" },
            ('b', Value::Number(f)) if f.is_integer() => {
                let (sign, v) = get_sign_value(f);
                s += sign;
                s += v.format_bin().as_str()
            }
            ('c', Value::Number(f)) if f.is_integer() => {
                // TODO: range error
                let ch_opt = f.as_u64().map(|ival| char::from_u32(ival as u32));
                match ch_opt {
                    Some(Some(c)) => s.push(c),
                    _ => {
                        bail!(args_span.error(
                            format!("invalid value {} for format verb c.", f.format_decimal())
                                .as_str()
                        ))
                    }
                }
            }
            ('d', Value::Number(f)) if f.is_integer() => {
                let (sign, v) = get_sign_value(f);
                s += sign;
                s += apply_width(width, v.format_decimal()).as_str()
            }
            ('o', Value::Number(f)) if f.is_integer() => {
                let (sign, v) = get_sign_value(f);
                s += sign;
                s += apply_width(width, "0O".to_owned() + &v.format_octal()).as_str()
            }
            ('O', Value::Number(f)) if f.is_integer() => {
                let (sign, v) = get_sign_value(f);
                s += sign;
                s += apply_width(width, "0o".to_owned() + &v.format_octal()).as_str()
            }
            ('x', Value::String(sv)) => append_go_hex(&mut s, sv.as_ref(), LOWER_HEX, spec)?,
            ('X', Value::String(sv)) => append_go_hex(&mut s, sv.as_ref(), UPPER_HEX, spec)?,
            ('x', Value::Number(f)) if f.is_integer() => {
                let (sign, v) = get_sign_value(f);
                s += sign;
                s += apply_width(width, v.format_hex()).as_str()
            }
            ('X', Value::Number(f)) if f.is_integer() => {
                let (sign, v) = get_sign_value(f);
                s += sign;
                s += apply_width(width, v.format_big_hex()).as_str()
            }
            ('e', Value::Number(f)) => s += &f.format_scientific(),
            ('E', Value::Number(f)) => s += &f.format_scientific().replace('e', "E"),
            ('f' | 'F', Value::Number(f)) => {
                s += &match width {
                    Width::Decimals(d) => f.format_decimal_with_width(d as u32),
                    _ => apply_width(width, f.format_decimal()),
                }
            }
            ('g', Value::Number(f)) => {
                let (sign, v) = get_sign_value(f);
                let v = match v.as_f64() {
                    Some(v) => v,
                    _ => bail!(span.error("cannot print large float using g format specified")),
                };
                s += sign;
                let bits = v.to_bits();
                let exponent = (bits >> 52) & 0x7ff;
                // TODO: what is large exponent?
                if exponent > 32 {
                    s += format!("{v:e}").as_str()
                } else {
                    s += format!("{v}").as_str()
                }
            }
            ('G', Value::Number(f)) => {
                let (sign, v) = get_sign_value(f);
                let v = match v.as_f64() {
                    Some(v) => v,
                    _ => bail!("cannot print large float using g format specified"),
                };
                s += sign;
                let bits = v.to_bits();
                let exponent = (bits >> 52) & 0x7ff;
                // TODO: what is large exponent?
                if exponent > 32 {
                    s += format!("{v:E}").as_str()
                } else {
                    s += format!("{v}").as_str()
                }
            }
            ('q', value) => append_go_quoted_value(&mut s, value, spec)?,

            (_, Value::Number(_)) => {
                bail!(args_span.error(&format!("number specified for format verb {verb}.")));
            }

            ('T', _) | ('p', _) => {
                bail!(args_span.error("Go-syntax format verbs %#v, %p and %T are not supported."));
            }
            _ => {}
        }
    }

    if !reordered && args_idx < args.len() {
        bail!(args_span.error(
            format!(
                "extra arguments ({}) specified for {args_idx} format verbs.",
                args.len()
            )
            .as_str()
        ));
    }

    // Rc<str>/Arc<str> conversion copies the payload into a new allocation.
    // Include its two-word header and alignment while the String is still live.
    #[cfg(all(feature = "allocator-memory-limits", not(miri)))]
    crate::utils::limits::check_memory_allocation(
        s.len()
            .checked_add(3 * core::mem::size_of::<usize>() - 1)
            .ok_or_else(|| anyhow::anyhow!("sprintf output size overflow"))?,
    )?;
    let value = Value::String(s.into());
    #[cfg(all(feature = "allocator-memory-limits", not(miri)))]
    crate::utils::limits::check_global_memory_limit()?;
    Ok(value)
}

fn any_prefix_match(
    span: &Span,
    params: &[Ref<Expr>],
    args: &[Value],
    strict: bool,
) -> Result<Value> {
    let name = "strings.any_prefix_match";
    ensure_args_count(span, name, params, args, 2)?;

    let search = match &args[0] {
        Value::String(s) => vec![s.as_ref()],
        Value::Array(_) | Value::Set(_) => {
            match ensure_string_collection(name, &params[0], &args[0]) {
                Ok(c) => c,
                Err(e) if strict => return Err(e),
                _ => return Ok(Value::Undefined),
            }
        }
        _ if strict => {
            let span = params[0].span();
            bail!(span.error(
                format!("`{name}` expects string/array[string]/set[string] argument.").as_str()
            ));
        }
        _ => return Ok(Value::Undefined),
    };

    let base = match &args[1] {
        Value::String(s) => vec![s.as_ref()],
        Value::Array(_) | Value::Set(_) => {
            match ensure_string_collection(name, &params[1], &args[1]) {
                Ok(c) => c,
                Err(e) if strict => return Err(e),
                _ => return Ok(Value::Undefined),
            }
        }
        _ if strict => {
            let span = params[0].span();
            bail!(span.error(
                format!("`{name}` expects string/array[string]/set[string] argument.").as_str()
            ));
        }
        _ => return Ok(Value::Undefined),
    };

    Ok(Value::Bool(
        search.iter().any(|s| base.iter().any(|b| s.starts_with(b))),
    ))
}

fn any_suffix_match(
    span: &Span,
    params: &[Ref<Expr>],
    args: &[Value],
    strict: bool,
) -> Result<Value> {
    let name = "strings.any_suffix_match";
    ensure_args_count(span, name, params, args, 2)?;

    let search = match &args[0] {
        Value::String(s) => vec![s.as_ref()],
        Value::Array(_) | Value::Set(_) => {
            match ensure_string_collection(name, &params[0], &args[0]) {
                Ok(c) => c,
                Err(e) if strict => return Err(e),
                _ => return Ok(Value::Undefined),
            }
        }
        _ if strict => {
            let span = params[0].span();
            bail!(span.error(
                format!("`{name}` expects string/array[string]/set[string] argument.").as_str()
            ));
        }
        _ => return Ok(Value::Undefined),
    };

    let base = match &args[1] {
        Value::String(s) => vec![s.as_ref()],
        Value::Array(_) | Value::Set(_) => {
            match ensure_string_collection(name, &params[1], &args[1]) {
                Ok(c) => c,
                Err(e) if strict => return Err(e),
                _ => return Ok(Value::Undefined),
            }
        }
        _ if strict => {
            let span = params[0].span();
            bail!(span.error(
                format!("`{name}` expects string/array[string]/set[string] argument.").as_str()
            ));
        }
        _ => return Ok(Value::Undefined),
    };

    Ok(Value::Bool(
        search.iter().any(|s| base.iter().any(|b| s.ends_with(b))),
    ))
}

fn strings_count(
    span: &Span,
    params: &[Ref<Expr>],
    args: &[Value],
    _strict: bool,
) -> Result<Value> {
    let name = "strings.count";
    ensure_args_count(span, name, params, args, 2)?;

    let search = ensure_string(name, &params[0], &args[0])?;
    let substring = ensure_string(name, &params[1], &args[1])?;

    if substring.is_empty() {
        // An empty needle matches between every character (and at both ends),
        // consistent with Go's strings.Count and OPA semantics.
        return Ok(Value::from(search.chars().count().saturating_add(1)));
    }

    Ok(Value::from(search.matches(substring.as_ref()).count()))
}

fn startswith(span: &Span, params: &[Ref<Expr>], args: &[Value], _strict: bool) -> Result<Value> {
    let name = "startswith";
    ensure_args_count(span, name, params, args, 2)?;
    let s1 = ensure_string(name, &params[0], &args[0])?;
    let s2 = ensure_string(name, &params[1], &args[1])?;
    Ok(Value::Bool(s1.starts_with(s2.as_ref())))
}

fn replace_n(span: &Span, params: &[Ref<Expr>], args: &[Value], _strict: bool) -> Result<Value> {
    let name = "strings.replace_n";
    ensure_args_count(span, name, params, args, 2)?;
    let obj = ensure_object(name, &params[0], args[0].clone())?;
    let s = ensure_string(name, &params[1], &args[1])?;

    // OPA builds a Go `strings.NewReplacer` from the patterns in sorted key order.
    // It scans the input once, left to right, and never re-scans replaced text,
    // so `{"a": "b", "b": "a"}` turns "abba" into "baab". When several patterns
    // match at the same position, the one whose key sorts first wins.
    let span = params[0].span();
    let mut empty_replacement: Option<Rc<str>> = None;
    let mut patterns: Vec<(Rc<str>, Rc<str>)> = Vec::new();
    for item in obj.as_ref().iter_sorted() {
        match item {
            (Value::String(k), Value::String(v)) => {
                if k.is_empty() {
                    empty_replacement = Some(v.clone());
                } else {
                    patterns.push((k.clone(), v.clone()));
                }
            }
            _ => {
                bail!(span.error(
                    format!("`{name}` expects string keys and values in pattern object.").as_str()
                ))
            }
        }
    }

    if patterns.is_empty() && empty_replacement.is_none() {
        return Ok(Value::String(s));
    }
    // The pattern list is memory too, so it is checked before the search starts.
    enforce_limit()?;

    // Leftmost-first matching gives the same result as trying each key at each position
    // in sorted order: the leftmost match wins, and among keys matching there the one first
    // in `patterns` wins. Searching is linear in the input, unlike comparing every key
    // with every position.
    let automaton = if patterns.is_empty() {
        None
    } else {
        let keys = patterns.iter().map(|(k, _)| k.as_bytes());
        match AhoCorasick::builder()
            .match_kind(MatchKind::LeftmostFirst)
            .build(keys)
        {
            Ok(automaton) => Some(automaton),
            Err(e) => {
                bail!(span.error(format!("`{name}` could not build its patterns: {e}").as_str()))
            }
        }
    };
    enforce_limit()?;

    let text: &str = s.as_ref();
    let mut matches = automaton.as_ref().map(|a| a.find_iter(text));
    let mut next_match = matches.as_mut().and_then(|m| m.next());
    // Output is built from the input one character at a time, or one matched key at a time.
    // Starting with no capacity means a deletion does not reserve the whole input first.
    let mut output = String::new();
    let mut i = 0;
    loop {
        // An empty key matches before every character and at the end of the input, ahead
        // of any other pattern at that position (it sorts first).
        if let Some(v) = &empty_replacement {
            output.push_str(v);
            enforce_limit()?;
        }

        if let Some(m) = next_match {
            if m.start() == i {
                output.push_str(&patterns[m.pattern().as_usize()].1);
                enforce_limit()?;
                i = m.end();
                next_match = matches.as_mut().and_then(|it| it.next());
                continue;
            }
        }

        match text[i..].chars().next() {
            Some(c) => {
                output.push(c);
                i += c.len_utf8();
            }
            None => break,
        }
    }
    enforce_limit()?;

    Ok(Value::String(output.into()))
}

fn reverse(span: &Span, params: &[Ref<Expr>], args: &[Value], _strict: bool) -> Result<Value> {
    let name = "reverse";
    ensure_args_count(span, name, params, args, 1)?;
    let s = ensure_string(name, &params[0], &args[0])?;
    Ok(Value::String(s.chars().rev().collect::<String>().into()))
}

fn substring(span: &Span, params: &[Ref<Expr>], args: &[Value], strict: bool) -> Result<Value> {
    let name = "substring";
    ensure_args_count(span, name, params, args, 3)?;
    let s = ensure_string(name, &params[0], &args[0])?;
    let offset = ensure_numeric(name, &params[1], &args[1])?;
    let length = ensure_numeric(name, &params[2], &args[2])?;

    match (offset.as_i64(), length.as_i64()) {
        (Some(offset), _) if offset < 0 && strict => {
            bail!(params[1].span().error("negative offset"))
        }
        (Some(offset), _) if offset < 0 => Ok(Value::Undefined),
        (Some(offset), Some(length)) => {
            let start = s.chars().skip(offset as usize);
            let length = if length < 0 { s.len() } else { length as usize };
            Ok(Value::String(start.take(length).collect::<String>().into()))
        }
        _ => Ok(Value::String("".into())),
    }
}

fn trim(span: &Span, params: &[Ref<Expr>], args: &[Value], _strict: bool) -> Result<Value> {
    let name = "trim";
    ensure_args_count(span, name, params, args, 2)?;
    let s1 = ensure_string(name, &params[0], &args[0])?;
    let s2 = ensure_string(name, &params[1], &args[1])?;
    Ok(Value::String(s1.trim_matches(|c| s2.contains(c)).into()))
}

fn trim_left(span: &Span, params: &[Ref<Expr>], args: &[Value], _strict: bool) -> Result<Value> {
    let name = "trim_left";
    ensure_args_count(span, name, params, args, 2)?;
    let s1 = ensure_string(name, &params[0], &args[0])?;
    let s2 = ensure_string(name, &params[1], &args[1])?;
    Ok(Value::String(
        s1.trim_start_matches(|c| s2.contains(c)).into(),
    ))
}

fn trim_prefix(span: &Span, params: &[Ref<Expr>], args: &[Value], _strict: bool) -> Result<Value> {
    let name = "trim_prefix";
    ensure_args_count(span, name, params, args, 2)?;
    let s1 = ensure_string(name, &params[0], &args[0])?;
    let s2 = ensure_string(name, &params[1], &args[1])?;
    Ok(Value::String(match s1.strip_prefix(s2.as_ref()) {
        Some(s) => s.into(),
        _ => s1,
    }))
}

fn trim_right(span: &Span, params: &[Ref<Expr>], args: &[Value], _strict: bool) -> Result<Value> {
    let name = "trim_right";
    ensure_args_count(span, name, params, args, 2)?;
    let s1 = ensure_string(name, &params[0], &args[0])?;
    let s2 = ensure_string(name, &params[1], &args[1])?;
    Ok(Value::String(
        s1.trim_end_matches(|c| s2.contains(c)).into(),
    ))
}

fn trim_space(span: &Span, params: &[Ref<Expr>], args: &[Value], _strict: bool) -> Result<Value> {
    let name = "trim_space";
    ensure_args_count(span, name, params, args, 1)?;
    let s = ensure_string(name, &params[0], &args[0])?;
    Ok(Value::String(s.trim().into()))
}

fn trim_suffix(span: &Span, params: &[Ref<Expr>], args: &[Value], _strict: bool) -> Result<Value> {
    let name = "trim_suffix";
    ensure_args_count(span, name, params, args, 2)?;
    let s1 = ensure_string(name, &params[0], &args[0])?;
    let s2 = ensure_string(name, &params[1], &args[1])?;
    Ok(Value::String(match s1.strip_suffix(s2.as_ref()) {
        Some(s) => s.into(),
        _ => s1,
    }))
}

fn upper(span: &Span, params: &[Ref<Expr>], args: &[Value], _strict: bool) -> Result<Value> {
    let name = "upper";
    ensure_args_count(span, name, params, args, 1)?;
    let s = ensure_string(name, &params[0], &args[0])?;
    Ok(Value::String(s.to_uppercase().into()))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn go_quote_string(s: &str) -> String {
        let mut out = String::new();
        append_go_quoted(&mut out, s, FormatSpec::default()).expect("quoting must succeed");
        out
    }

    // Reference values below were captured from `sprintf("%q", [...])`
    // evaluated with OPA (github.com/open-policy-agent/opa), which in turn
    // delegates to Go's `strconv.Quote`.
    #[test]
    fn quote_string_matches_go_strconv_quote() {
        assert_eq!(go_quote_string("foo"), "\"foo\"");
        assert_eq!(go_quote_string(""), "\"\"");
        assert_eq!(go_quote_string("a\"b"), "\"a\\\"b\"");
        assert_eq!(go_quote_string("back\\slash"), "\"back\\\\slash\"");
        assert_eq!(go_quote_string("tab\there"), "\"tab\\there\"");
        assert_eq!(go_quote_string("nl\nhere"), "\"nl\\nhere\"");
        assert_eq!(go_quote_string("cr\rhere"), "\"cr\\rhere\"");
        assert_eq!(go_quote_string("emoji\u{1F642}"), "\"emoji\u{1F642}\"");
        assert_eq!(
            go_quote_string("\u{044E}\u{043D}\u{0456}\u{043A}\u{043E}\u{0434}"),
            "\"\u{044E}\u{043D}\u{0456}\u{043A}\u{043E}\u{0434}\""
        );
        // %q does NOT HTML-escape < > & (unlike json.marshal).
        assert_eq!(go_quote_string("a<b>&c"), "\"a<b>&c\"");

        // Short escapes for the other named control characters.
        assert_eq!(go_quote_string("\u{0007}"), "\"\\a\"");
        assert_eq!(go_quote_string("\u{0008}"), "\"\\b\"");
        assert_eq!(go_quote_string("\u{000C}"), "\"\\f\"");
        assert_eq!(go_quote_string("\u{000B}"), "\"\\v\"");

        // Other C0 control characters fall back to \xNN.
        assert_eq!(go_quote_string("x\u{001F}y"), "\"x\\x1fy\"");
        // DEL (0x7f) is also escaped as \x7f.
        assert_eq!(go_quote_string("x\u{007F}y"), "\"x\\x7fy\"");
        // Non-breaking space is a non-ASCII-space separator: not printable,
        // and within the BMP so it uses \uNNNN.
        assert_eq!(go_quote_string("x\u{00A0}y"), "\"x\\u00a0y\"");
        // Format, private-use, noncharacter, and unassigned scalars are not
        // printable under Go's Unicode category definition.
        assert_eq!(go_quote_string("x\u{00AD}y"), "\"x\\u00ady\"");
        assert_eq!(go_quote_string("x\u{200B}y"), "\"x\\u200by\"");
        assert_eq!(go_quote_string("x\u{E000}y"), "\"x\\ue000y\"");
        assert_eq!(go_quote_string("x\u{FDD0}y"), "\"x\\ufdd0y\"");
        assert_eq!(go_quote_string("x\u{0378}y"), "\"x\\u0378y\"");
        // Astral-plane printable characters are left as-is.
        assert_eq!(go_quote_string("x\u{1F600}y"), "\"x\u{1F600}y\"");
    }

    #[test]
    fn quote_string_applies_supported_width_and_precision() {
        let quote = |input, spec| {
            let mut out = String::new();
            append_go_quoted(&mut out, input, spec).expect("quoting must succeed");
            out
        };

        assert_eq!(
            quote(
                "foo",
                FormatSpec {
                    width: Some(10),
                    ..FormatSpec::default()
                }
            ),
            "     \"foo\""
        );
        assert_eq!(
            quote(
                "a",
                FormatSpec {
                    flags: FormatFlags {
                        zero: true,
                        ..FormatFlags::default()
                    },
                    width: Some(5),
                    precision: None,
                    ..FormatSpec::default()
                }
            ),
            "00\"a\""
        );
        assert_eq!(
            quote(
                "abcdef",
                FormatSpec {
                    precision: Some(3),
                    ..FormatSpec::default()
                }
            ),
            "\"abc\""
        );
        assert_eq!(
            quote(
                "abc",
                FormatSpec {
                    precision: Some(0),
                    ..FormatSpec::default()
                }
            ),
            "\"\""
        );
        assert_eq!(
            quote(
                "\u{1F642}",
                FormatSpec {
                    width: Some(6),
                    ..FormatSpec::default()
                }
            ),
            "   \"\u{1F642}\""
        );
        assert_eq!(
            quote(
                "\u{1F642}x",
                FormatSpec {
                    precision: Some(1),
                    ..FormatSpec::default()
                }
            ),
            "\"\u{1F642}\""
        );
    }

    #[test]
    fn float_diagnostics_use_no_std_general_formatting() {
        assert_eq!(format_go_float_v(10.0, Some(6), false).unwrap(), "10");
        assert_eq!(format_go_float_v(100.0, Some(6), false).unwrap(), "100");
        assert_eq!(format_go_float_v(9.99, Some(2), false).unwrap(), "10");
        assert_eq!(format_go_float_v(0.0001, Some(2), false).unwrap(), "0.0001");
        assert_eq!(format_go_float_v(0.00001, Some(2), false).unwrap(), "1e-05");
        assert_eq!(format_go_float_v(1e20, Some(6), false).unwrap(), "1e+20");
        assert_eq!(decimal_exponent(f64::MIN_POSITIVE), -308);
        assert_eq!(decimal_exponent(f64::from_bits(1)), -324);
    }

    #[test]
    fn float_large_precision_preserves_output() {
        let ordinary = format_go_float_v(1.5, Some(60_000), false).unwrap();
        assert_eq!(ordinary, "1.5");
        let alternate = format_go_float_v(1.5, Some(60_000), true).unwrap();
        assert_eq!(alternate.len(), 60_001);
        assert!(alternate.starts_with("1.5"));
        assert!(alternate[3..].bytes().all(|b| b == b'0'));
    }

    #[test]
    fn deeply_nested_quote_returns_error() {
        let mut value = Value::Null;
        for _ in 0..140 {
            value = Value::from(alloc::vec![value]);
        }
        let err = append_go_quoted_value(&mut String::new(), &value, FormatSpec::default())
            .expect_err("deep values must return an error");
        assert!(err.to_string().contains("nesting limit"));
    }

    #[test]
    fn padding_has_a_hard_limit_without_allocator_limits() {
        let error = append_padding(
            &mut String::new(),
            MAX_SPRINTF_WIDTH_OR_PRECISION.saturating_add(1),
            ' ',
        )
        .expect_err("oversized padding must be rejected");
        assert!(error
            .to_string()
            .contains("sprintf padding is outside the supported range"));
    }
}

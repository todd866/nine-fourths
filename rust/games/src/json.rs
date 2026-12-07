//! Minimal zero-dependency, hardened RFC 8259 JSON parser and serializer.
//!
//! Adapted from `constraint`'s `json_mini.rs` pattern:
//! - Strict recursion depth limit (`MAX_JSON_DEPTH = 64`) prevents stack exhaustion.
//! - Rejects unknown escapes, unescaped control characters, and unpaired UTF-16 surrogates.
//! - Distinguishes exact integers (`Int` / `Uint`) from floating-point numbers (`Float`).
//! - Zero third-party dependencies and zero panics (`unwrap`/`expect`).

use std::collections::BTreeMap;

use crate::error::{EstimatorError, Result};

/// Maximum nested container depth (`[` / `{`) accepted by [`parse_json`].
pub const MAX_JSON_DEPTH: usize = 64;

/// Parsed JSON value tree.
#[derive(Debug, Clone, PartialEq)]
pub enum JsonValue {
    /// JSON `null`.
    Null,
    /// JSON boolean (`true` or `false`).
    Bool(bool),
    /// Signed 64-bit exact integer.
    Int(i64),
    /// Unsigned 64-bit exact integer.
    Uint(u64),
    /// Signed 128-bit exact integer (for exact integers outside `i64`/`u64` range).
    Int128(i128),
    /// Finite IEEE-754 double-precision floating-point number.
    Float(f64),
    /// Decoded UTF-8 string.
    String(String),
    /// Ordered JSON array.
    Array(Vec<JsonValue>),
    /// Deterministically key-ordered JSON object (`BTreeMap`).
    Object(BTreeMap<String, JsonValue>),
}

impl JsonValue {
    /// Extract a string slice if this value is [`JsonValue::String`].
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::String(s) => Some(s.as_str()),
            _ => None,
        }
    }

    /// Extract a boolean if this value is [`JsonValue::Bool`].
    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            _ => None,
        }
    }

    /// Extract an exact non-negative `u64` integer (rejects floats and negative integers).
    pub fn as_u64(&self) -> Option<u64> {
        match self {
            Self::Uint(n) => Some(*n),
            Self::Int(n) if *n >= 0 => Some(*n as u64),
            Self::Int128(n) => u64::try_from(*n).ok(),
            _ => None,
        }
    }

    /// Extract an exact signed `i64` integer (rejects floats and out-of-range unsigned integers).
    pub fn as_i64(&self) -> Option<i64> {
        match self {
            Self::Int(n) => Some(*n),
            Self::Uint(n) => i64::try_from(*n).ok(),
            Self::Int128(n) => i64::try_from(*n).ok(),
            _ => None,
        }
    }

    /// Extract an exact signed `i128` integer (rejects floats).
    pub fn as_i128(&self) -> Option<i128> {
        match self {
            Self::Int(n) => Some(i128::from(*n)),
            Self::Uint(n) => Some(i128::from(*n)),
            Self::Int128(n) => Some(*n),
            _ => None,
        }
    }

    /// Range-checked `usize` extraction.
    pub fn as_usize(&self) -> Option<usize> {
        self.as_u64().and_then(|n| usize::try_from(n).ok())
    }

    /// Extract a finite `f64` from any JSON numeric variant (`Int`, `Uint`, `Int128`, or `Float`).
    pub fn as_f64(&self) -> Option<f64> {
        match self {
            Self::Float(x) if x.is_finite() => Some(*x),
            Self::Int(n) => Some(*n as f64),
            Self::Uint(n) => Some(*n as f64),
            Self::Int128(n) => Some(*n as f64),
            _ => None,
        }
    }

    /// Extract a slice of array elements if this value is [`JsonValue::Array`].
    pub fn as_array(&self) -> Option<&[JsonValue]> {
        match self {
            Self::Array(arr) => Some(arr.as_slice()),
            _ => None,
        }
    }

    /// Extract the key-value map if this value is [`JsonValue::Object`].
    pub fn as_object(&self) -> Option<&BTreeMap<String, JsonValue>> {
        match self {
            Self::Object(obj) => Some(obj),
            _ => None,
        }
    }

    /// Serialize this JSON value into a compact deterministic RFC 8259 string.
    ///
    /// Non-finite floats serialize as `null` to remain valid RFC 8259 JSON.
    pub fn to_json_string(&self) -> String {
        let mut out = String::new();
        self.write_to(&mut out);
        out
    }

    /// Append the compact RFC 8259 representation of this value to `out`.
    pub fn write_to(&self, out: &mut String) {
        match self {
            Self::Null => out.push_str("null"),
            Self::Bool(true) => out.push_str("true"),
            Self::Bool(false) => out.push_str("false"),
            Self::Int(n) => out.push_str(&n.to_string()),
            Self::Uint(n) => out.push_str(&n.to_string()),
            Self::Int128(n) => out.push_str(&n.to_string()),
            Self::Float(x) => {
                if x.is_finite() {
                    // Normalize `-0.0` to `0.0`.
                    let v = if *x == 0.0 { 0.0 } else { *x };
                    out.push_str(&format!("{v}"));
                } else {
                    out.push_str("null");
                }
            }
            Self::String(s) => escape_json_string(s, out),
            Self::Array(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    item.write_to(out);
                }
                out.push(']');
            }
            Self::Object(map) => {
                out.push('{');
                for (i, (k, v)) in map.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    escape_json_string(k, out);
                    out.push(':');
                    v.write_to(out);
                }
                out.push('}');
            }
        }
    }
}

/// Append a JSON-escaped quoted string literal to `out`.
pub fn escape_json_string(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
}

impl<'a> Parser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            bytes: input.as_bytes(),
            pos: 0,
            depth: 0,
        }
    }

    fn skip_ws(&mut self) {
        while let Some(&b) = self.bytes.get(self.pos) {
            match b {
                b' ' | b'\t' | b'\n' | b'\r' => self.pos = self.pos.saturating_add(1),
                _ => break,
            }
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }

    fn parse_value(&mut self) -> Result<JsonValue> {
        let Some(b) = self.peek() else {
            return Err(EstimatorError::Json("unexpected end of JSON".to_string()));
        };
        match b {
            b'{' => self.parse_object(),
            b'[' => self.parse_array(),
            b'"' => self.parse_string().map(JsonValue::String),
            b't' => self.expect_literal(b"true", JsonValue::Bool(true)),
            b'f' => self.expect_literal(b"false", JsonValue::Bool(false)),
            b'n' => self.expect_literal(b"null", JsonValue::Null),
            b'-' | b'0'..=b'9' => self.parse_number(),
            other => Err(EstimatorError::Json(format!(
                "unexpected byte `0x{other:02x}` at {}",
                self.pos
            ))),
        }
    }

    fn expect_literal(&mut self, lit: &[u8], val: JsonValue) -> Result<JsonValue> {
        if self
            .bytes
            .get(self.pos..)
            .is_some_and(|rest| rest.starts_with(lit))
        {
            self.pos = self.pos.saturating_add(lit.len());
            Ok(val)
        } else {
            Err(EstimatorError::Json(format!(
                "invalid literal at {}",
                self.pos
            )))
        }
    }

    fn parse_number(&mut self) -> Result<JsonValue> {
        let start = self.pos;
        let negative = if self.bytes.get(self.pos) == Some(&b'-') {
            self.pos += 1;
            true
        } else {
            false
        };

        match self.bytes.get(self.pos) {
            Some(&b'0') => {
                self.pos += 1;
                if matches!(self.bytes.get(self.pos), Some(b'0'..=b'9')) {
                    return Err(EstimatorError::Json(format!(
                        "leading zero in JSON number at {start}"
                    )));
                }
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while matches!(self.bytes.get(self.pos), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => {
                return Err(EstimatorError::Json(format!(
                    "invalid JSON number at {start}"
                )));
            }
        }

        let mut is_float = false;

        if self.bytes.get(self.pos) == Some(&b'.') {
            is_float = true;
            self.pos += 1;
            if !matches!(self.bytes.get(self.pos), Some(b'0'..=b'9')) {
                return Err(EstimatorError::Json(format!(
                    "missing fractional digits at {}",
                    self.pos
                )));
            }
            while matches!(self.bytes.get(self.pos), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }

        if matches!(self.bytes.get(self.pos), Some(b'e' | b'E')) {
            is_float = true;
            self.pos += 1;
            if matches!(self.bytes.get(self.pos), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.bytes.get(self.pos), Some(b'0'..=b'9')) {
                return Err(EstimatorError::Json(format!(
                    "missing exponent digits at {}",
                    self.pos
                )));
            }
            while matches!(self.bytes.get(self.pos), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }

        let slice = self
            .bytes
            .get(start..self.pos)
            .ok_or_else(|| EstimatorError::Json(format!("invalid number slice at {start}")))?;
        let s = std::str::from_utf8(slice).map_err(|e| EstimatorError::Json(e.to_string()))?;
        if !is_float {
            if negative {
                if let Ok(n) = s.parse::<i64>() {
                    return Ok(JsonValue::Int(n));
                }
            } else if let Ok(n) = s.parse::<u64>() {
                return Ok(JsonValue::Uint(n));
            }
            if let Ok(n) = s.parse::<i128>() {
                return Ok(JsonValue::Int128(n));
            }
        }

        let f = s
            .parse::<f64>()
            .map_err(|e| EstimatorError::Json(format!("invalid JSON number `{s}`: {e}")))?;
        if !f.is_finite() {
            return Err(EstimatorError::Json(format!(
                "non-finite JSON number `{s}`"
            )));
        }
        Ok(JsonValue::Float(f))
    }

    fn parse_string(&mut self) -> Result<String> {
        if self.bytes.get(self.pos) != Some(&b'"') {
            return Err(EstimatorError::Json("expected '\"'".to_string()));
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b < 0x20 {
                return Err(EstimatorError::Json(format!(
                    "unescaped control character `0x{b:02x}` in JSON string at {}",
                    self.pos
                )));
            }
            if b == b'\\' {
                self.pos += 1;
                let Some(&esc) = self.bytes.get(self.pos) else {
                    return Err(EstimatorError::Json("unterminated escape".to_string()));
                };
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\x08'),
                    b'f' => out.push('\x0c'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code = self.parse_hex4()?;
                        if (0xD800..=0xDBFF).contains(&code) {
                            let next_two = self
                                .pos
                                .checked_add(2)
                                .and_then(|end| self.bytes.get(self.pos..end));
                            if next_two != Some(b"\\u") {
                                return Err(EstimatorError::Json(format!(
                                    "unpaired high surrogate `\\u{code:04x}` in JSON string"
                                )));
                            }
                            self.pos = self.pos.saturating_add(2);
                            let low = self.parse_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&low) {
                                return Err(EstimatorError::Json(format!(
                                    "invalid low surrogate `\\u{low:04x}` following `\\u{code:04x}`"
                                )));
                            }
                            let cp = 0x10000
                                + (((u32::from(code) - 0xD800) << 10) | (u32::from(low) - 0xDC00));
                            let ch = char::from_u32(cp).ok_or_else(|| {
                                EstimatorError::Json(format!(
                                    "invalid Unicode scalar from surrogate pair `0x{cp:x}`"
                                ))
                            })?;
                            out.push(ch);
                        } else if (0xDC00..=0xDFFF).contains(&code) {
                            return Err(EstimatorError::Json(format!(
                                "unpaired low surrogate `\\u{code:04x}` in JSON string"
                            )));
                        } else {
                            let ch = char::from_u32(u32::from(code)).ok_or_else(|| {
                                EstimatorError::Json(format!(
                                    "invalid Unicode scalar `\\u{code:04x}`"
                                ))
                            })?;
                            out.push(ch);
                        }
                    }
                    other => {
                        return Err(EstimatorError::Json(format!(
                            "unknown escape sequence `\\{}` at {}",
                            other as char,
                            self.pos.saturating_sub(1)
                        )));
                    }
                }
            } else if b < 0x80 {
                out.push(b as char);
                self.pos = self.pos.saturating_add(1);
            } else {
                let width = if (b & 0xE0) == 0xC0 {
                    2
                } else if (b & 0xF0) == 0xE0 {
                    3
                } else if (b & 0xF8) == 0xF0 {
                    4
                } else {
                    return Err(EstimatorError::Json(format!(
                        "invalid UTF-8 lead byte `0x{b:02x}` at {}",
                        self.pos
                    )));
                };
                let Some(end) = self.pos.checked_add(width) else {
                    return Err(EstimatorError::Json(format!(
                        "truncated UTF-8 sequence at {}",
                        self.pos
                    )));
                };
                let Some(slice) = self.bytes.get(self.pos..end) else {
                    return Err(EstimatorError::Json(format!(
                        "truncated UTF-8 sequence at {}",
                        self.pos
                    )));
                };
                let s =
                    std::str::from_utf8(slice).map_err(|e| EstimatorError::Json(e.to_string()))?;
                out.push_str(s);
                self.pos = end;
            }
        }
        Err(EstimatorError::Json("unterminated string".to_string()))
    }

    fn parse_hex4(&mut self) -> Result<u16> {
        let Some(end) = self.pos.checked_add(4) else {
            return Err(EstimatorError::Json("short \\u escape".to_string()));
        };
        let Some(slice) = self.bytes.get(self.pos..end) else {
            return Err(EstimatorError::Json("short \\u escape".to_string()));
        };
        let hex = std::str::from_utf8(slice).map_err(|e| EstimatorError::Json(e.to_string()))?;
        if !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(EstimatorError::Json(format!(
                "invalid hex in \\u escape `{hex}`"
            )));
        }
        self.pos = end;
        u16::from_str_radix(hex, 16).map_err(|e| EstimatorError::Json(e.to_string()))
    }

    fn parse_array(&mut self) -> Result<JsonValue> {
        self.depth += 1;
        if self.depth > MAX_JSON_DEPTH {
            return Err(EstimatorError::Json(format!(
                "JSON nesting depth limit ({MAX_JSON_DEPTH}) exceeded"
            )));
        }
        self.pos += 1;
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(JsonValue::Array(items));
        }
        loop {
            items.push(self.parse_value()?);
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return Ok(JsonValue::Array(items));
                }
                _ => {
                    return Err(EstimatorError::Json("expected ',' or ']'".to_string()));
                }
            }
        }
    }

    fn parse_object(&mut self) -> Result<JsonValue> {
        self.depth += 1;
        if self.depth > MAX_JSON_DEPTH {
            return Err(EstimatorError::Json(format!(
                "JSON nesting depth limit ({MAX_JSON_DEPTH}) exceeded"
            )));
        }
        self.pos += 1;
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(JsonValue::Object(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            if self.peek() != Some(b':') {
                return Err(EstimatorError::Json("expected ':'".to_string()));
            }
            self.pos += 1;
            let val = self.parse_value()?;
            map.insert(key, val);
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return Ok(JsonValue::Object(map));
                }
                _ => {
                    return Err(EstimatorError::Json("expected ',' or '}'".to_string()));
                }
            }
        }
    }
}

/// Parse an RFC 8259 JSON document into a [`JsonValue`].
pub fn parse_json(input: &str) -> Result<JsonValue> {
    let mut parser = Parser::new(input);
    let val = parser.parse_value()?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() {
        return Err(EstimatorError::Json(format!(
            "trailing bytes at {}",
            parser.pos
        )));
    }
    Ok(val)
}

// SPDX-License-Identifier: Apache-2.0
//! G10 Rust runner for up-wire-protobuf-core C2. Reads harness vectors
//! (`<case-id>\t<op>\t<arg>...`) on stdin and prints one observation per case,
//! field for field in the same format as `oracle/lean/Oracle.lean`.
use std::io::{self, BufRead, Write};
use up_wire_protobuf_core::skip::{skip_field, skip_group, GroupStackLimit};
use up_wire_protobuf_core::tag::{is_valid_field_key, read_tag, WireTag, WireType};
use up_wire_protobuf_core::varint::{
    read_length_delimited, read_uint32, read_varint, read_varint_at_most_five_bytes, write_varint,
    VarintError,
};

fn bytes(s: &str) -> Vec<u8> {
    if s == "-" {
        return Vec::new();
    }
    (0..s.len() / 2)
        .map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap_or(0))
        .collect()
}

fn hex(xs: &[u8]) -> String {
    if xs.is_empty() {
        return "-".into();
    }
    xs.iter().map(|b| format!("{b:02x}")).collect()
}

fn num(s: &str) -> u128 {
    s.parse().unwrap_or(0)
}

fn var_row(r: Option<(u64, usize)>) -> String {
    match r {
        Some((v, n)) => format!("value={v}\tsize={n}\tbranch=ok"),
        None => "value=none\tsize=none\tbranch=none".into(),
    }
}

fn key_row(k: Option<WireTag>) -> String {
    match k {
        Some(k) => format!(
            "field={}\twire={}\traw={}\tbranch=some",
            k.field_number(),
            k.wire_type(),
            k.raw_key()
        ),
        None => "field=none\twire=none\traw=none\tbranch=none".into(),
    }
}

fn scan(r: Result<usize, GroupStackLimit>) -> (String, &'static str) {
    match r {
        Ok(n) => (n.to_string(), "ok"),
        Err(GroupStackLimit::Malformed) => ("malformed".into(), "malformed"),
        Err(GroupStackLimit::GroupDepthExceeded) => ("depth".into(), "depth"),
    }
}

/// Constructed group bodies, shared with `Oracle.nest`.
fn nest(d: usize, v: u128, f: u8) -> Vec<u8> {
    let (start, end) = (f * 8 + 3, f * 8 + 4);
    let mut out = Vec::new();
    match v {
        0..=3 => {
            out.extend(std::iter::repeat_n(start, d));
            let ends = if v == 0 || v == 3 { d + 1 } else { d };
            out.extend(std::iter::repeat_n(end, ends));
            if v == 2 {
                out.push((f + 1) * 8 + 4);
            }
            if v == 3 {
                out.extend([8, 1]);
            }
        }
        _ => {
            for _ in 0..d {
                out.extend([start, f * 8, 1]);
            }
            out.extend([f * 8, 1]);
            out.extend(std::iter::repeat_n(end, d + 1));
        }
    }
    out
}

fn run(op: &str, a: &[&str]) -> String {
    match (op, a) {
        ("read_varint", [s]) => var_row(read_varint(&bytes(s))),
        ("read_varint5", [s]) => var_row(read_varint_at_most_five_bytes(&bytes(s))),
        ("read_uint32", [s]) => match read_uint32(&bytes(s)) {
            Ok((v, n)) => format!("value={v}\tsize={n}\tbranch=ok"),
            Err(VarintError::Malformed) => "value=none\tsize=none\tbranch=malformed".into(),
            Err(VarintError::OutOfRange) => "value=none\tsize=none\tbranch=out_of_range".into(),
        },
        ("write_varint", [n]) => {
            let (buf, len) = write_varint(num(n) as u64);
            let tail = if buf[len..].iter().all(|b| *b == 0) { "zero" } else { "nonzero" };
            let br = match len {
                1 => "len1",
                10 => "len10",
                _ => "multi",
            };
            format!("bytes={}\tlen={len}\ttail={tail}\tbranch={br}", hex(&buf[..len]))
        }
        ("read_length_delimited", [s]) => {
            let bs = bytes(s);
            match read_length_delimited(&bs) {
                Some((h, n)) => format!(
                    "header={h}\tbody={}\tsize={}\tbranch={}",
                    hex(&bs[h..h + n]),
                    h + n,
                    if n == 0 { "empty" } else { "ok" }
                ),
                None => "header=none\tbody=none\tsize=none\tbranch=none".into(),
            }
        }
        ("is_valid_field_key", [k]) => {
            if is_valid_field_key(num(k) as u64) {
                "valid=1\tbranch=valid".into()
            } else {
                "valid=0\tbranch=invalid".into()
            }
        }
        ("wiretag_new", [f, w]) => key_row(WireTag::new(num(f) as u32, num(w) as u8)),
        ("from_raw_key", [k]) => key_row(WireTag::from_raw_key(num(k) as u64)),
        ("read_tag", [s]) => match read_tag(&bytes(s)) {
            Some((k, n)) => format!(
                "field={}\twire={}\traw={}\tsize={n}\tbranch=some",
                k.field_number(),
                k.wire_type(),
                k.raw_key()
            ),
            None => "field=none\twire=none\traw=none\tsize=none\tbranch=none".into(),
        },
        ("wiretype_from_raw", [c]) => match WireType::from_raw(num(c) as u8) {
            Some(t) => format!("code={}\tbranch=some", t.as_raw()),
            None => "code=none\tbranch=none".into(),
        },
        ("skip_field", [f, w, s]) => {
            let (v, br) = scan(skip_field(num(f) as u32, num(w) as u8, &bytes(s)));
            format!("size={v}\tbranch={br}")
        }
        ("skip_group", [f, s]) => {
            let (v, br) = scan(skip_group(num(f) as u32, &bytes(s)));
            format!("size={v}\tbranch={br}")
        }
        ("skip_nest", [d, v, f]) => {
            let f = num(f) as u8;
            let bs = nest(num(d) as usize, num(v), f);
            let (g, br) = scan(skip_group(u32::from(f), &bs));
            let (sf, _) = scan(skip_field(u32::from(f), 3, &bs));
            format!("input={}\tgroup={g}\tfield={sf}\tbranch={br}", hex(&bs))
        }
        _ => "invalid=vector\tbranch=invalid".into(),
    }
}

fn main() {
    let stdin = io::stdin();
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in stdin.lock().lines().map_while(Result::ok) {
        let parts: Vec<&str> = line.trim_end().split('\t').collect();
        if let [cid, op, args @ ..] = parts.as_slice() {
            let _ = writeln!(out, "{cid}\t{op}\t{}", run(op, args));
        }
    }
    let _ = out.flush();
}

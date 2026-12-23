// SPDX-License-Identifier: Apache-2.0
//! G10 Rust runner for up-wire-protobuf-core C2 + C3. Reads harness vectors
//! (`<case-id>\t<op>\t<arg>...`) on stdin and prints one observation per case,
//! field for field in the same format as `oracle/lean/Oracle.lean`.
//!
//! For the encoders it also observes the refusals: the typed error, and that a
//! refused call leaves the whole output buffer unchanged.
use std::io::{self, BufRead, Write};
use up_core::{UStatus, UStatusCode, UUID};
use up_wire_protobuf_core::{
    decode_status, decode_uuid, encode_status, encode_uuid, is_valid_field_key,
    read_length_delimited, read_tag, read_uint32, read_varint, read_varint_at_most_five_bytes,
    skip_field, skip_group, write_varint, DecodeError, EncodeError, GroupStackLimit, VarintError,
    WireTag, WireType,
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

fn branch(e: DecodeError) -> &'static str {
    match e {
        DecodeError::Malformed => "malformed",
        DecodeError::OutOfRange => "out_of_range",
        DecodeError::GroupDepthExceeded => "depth",
    }
}

fn uuid_row(bs: &[u8]) -> String {
    match decode_uuid(bs) {
        Ok(u) => format!("msb={}\tlsb={}\tbranch=ok", u.msb(), u.lsb()),
        Err(e) => format!("msb=none\tlsb=none\tbranch={}", branch(e)),
    }
}

fn status_fields(bs: &[u8], i: usize) -> (String, &'static str) {
    match decode_status(bs) {
        Ok(view) => {
            let all: Vec<String> = view.details().map(hex).collect();
            (
                format!(
                    "code={}\tmsg={}\tcount={}\tsel={}\tdetails={}",
                    view.code().raw_code(),
                    view.message().map_or("absent".into(), |m| hex(m.as_bytes())),
                    view.detail_count(),
                    view.details().nth(i).map_or("absent".into(), hex),
                    if all.is_empty() { "none".into() } else { all.join("/") }
                ),
                "ok",
            )
        }
        Err(e) => (
            "code=none\tmsg=none\tcount=none\tsel=none\tdetails=none".into(),
            branch(e),
        ),
    }
}

/// `enc` and `short` observations of an encoder: the bytes or the refusal with a large buffer, then
/// the refusal with a buffer one byte too short. A refusal that touches the buffer is `mutated`.
fn encoded(encode: impl Fn(&mut [u8]) -> Result<usize, EncodeError>) -> (String, String) {
    let attempt = |size: usize| {
        let mut out = vec![0xA5; size];
        let r = encode(&mut out);
        let kept = out[r.unwrap_or(0)..].iter().all(|b| *b == 0xA5);
        match r {
            _ if !kept => "mutated".into(),
            Ok(n) => hex(&out[..n]),
            Err(EncodeError::OutputTooSmall) => "too_small".into(),
            Err(EncodeError::MessageTooLong) => "message_too_long".into(),
            Err(EncodeError::DetailTooLong { index }) => format!("detail_too_long/{index}"),
            Err(EncodeError::InvalidDetail { index, reason }) => {
                format!("invalid_detail/{index}/{}", branch(reason))
            }
        }
    };
    let enc: String = attempt(1024);
    let short = match encode(&mut [0; 1024]) {
        Ok(0) => "empty".into(),
        Ok(n) => attempt(n - 1),
        Err(_) => "none".into(),
    };
    (enc, short)
}

/// Constructed messages and `Any` details, shared with `Oracle.lean`.
fn message(v: u128) -> Option<Vec<u8>> {
    match v {
        0 => None,
        1 => Some(vec![]),
        2 => Some(vec![0x6f, 0x6b]),
        3 => Some(vec![0x68, 0xc3, 0xa9, 0x6c, 0x6c, 0x6f]),
        4 => Some(vec![0xff]),
        _ => Some(vec![0xed, 0xa0, 0x80]),
    }
}

fn any_deep(n: usize) -> Vec<u8> {
    let mut v = vec![0x2b; n];
    v.extend(std::iter::repeat_n(0x2c, n));
    v
}

fn details(v: u128) -> Vec<Vec<u8>> {
    let x = vec![0x0a, 0x01, 0x78, 0x12, 0x02, 0x01, 0x02];
    let empty = vec![0x0a, 0x00];
    let bad = vec![0x0a, 0x01, 0xff];
    match v {
        0 => vec![],
        1 => vec![x],
        2 => vec![x, empty],
        3 => vec![bad],
        4 => vec![any_deep(65)],
        5 => vec![vec![0x18, 0x05, 0x2b, 0x2c, 0x12, 0x00], any_deep(64)],
        _ => vec![empty, bad],
    }
}

fn varint(v: u64) -> Vec<u8> {
    let (buf, n) = write_varint(v);
    buf[..n].to_vec()
}

fn block(key: u8, body: &[u8]) -> Vec<u8> {
    let mut out = vec![key];
    out.extend(varint(body.len() as u64));
    out.extend_from_slice(body);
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
        ("uuid_decode", [s]) => uuid_row(&bytes(s)),
        ("uuid_encode", [m, l]) => {
            let id = UUID::from_words(num(m) as u64, num(l) as u64);
            let (enc, short) = encoded(|out| encode_uuid(&id, out));
            let wire = bytes(&enc);
            let back = match decode_uuid(&wire) {
                Ok(u) => format!("{}/{}", u.msb(), u.lsb()),
                Err(_) => "none".into(),
            };
            let br = match wire.len() {
                0 => "len0",
                9 => "len9",
                _ => "len18",
            };
            format!("bytes={enc}\tlen={}\tshort={short}\tdecoded={back}\tbranch={br}", wire.len())
        }
        ("uuid_nest", [d, v, f]) => {
            let f = num(f) as u8;
            let mut bs = vec![f * 8 + 3];
            bs.extend(nest(num(d) as usize, num(v), f));
            bs.extend([9, 1, 0, 0, 0, 0, 0, 0, 0]);
            format!("input={}\t{}", hex(&bs), uuid_row(&bs))
        }
        ("status_decode", [s, i]) => {
            // 0..2 select a detail. Boundary-only 3..5 supply a complete field 1.
            let (bs, index) = match (*s, *i) {
                (_, "0" | "1" | "2") => (bytes(s), num(i) as usize),
                ("-", "3") => (bytes("088080808008"), 0),
                ("-", "4") => (bytes("08ffffffff0f"), 0),
                ("-", "5") => (bytes("08fffffffff7ffffffff01"), 0),
                _ => return "invalid=selector\tbranch=invalid".into(),
            };
            let (fields, br) = status_fields(&bs, index);
            format!("input={}\t{fields}\tbranch={br}", hex(&bs))
        }
        ("status_build", [c, mv, dv, i]) => {
            let code: i32 = c.parse().unwrap_or(0);
            let m = message(num(mv));
            let ds = details(num(dv));
            let mut wire = Vec::new();
            if code != 0 {
                wire.push(0x08);
                wire.extend(varint(code as i64 as u64));
            }
            if let Some(mb) = &m {
                wire.extend(block(0x12, mb));
            }
            for d in &ds {
                wire.extend(block(0x1a, d));
            }
            // A Rust `UStatus` cannot hold a message that is not UTF-8.
            let text = m.as_deref().map(std::str::from_utf8).transpose();
            let refs: Vec<&[u8]> = ds.iter().map(Vec::as_slice).collect();
            let (enc, short) = match text {
                Ok(text) => {
                    let status = UStatus::with_details(UStatusCode::from_raw(code), text, &refs);
                    encoded(|out| encode_status(&status, out))
                }
                Err(_) => ("not_utf8".into(), "none".into()),
            };
            let (fields, br) = status_fields(&wire, num(i) as usize);
            format!("wire={}\t{fields}\tenc={enc}\tshort={short}\tbranch={br}", hex(&wire))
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

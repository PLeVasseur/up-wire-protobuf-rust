// SPDX-License-Identifier: Apache-2.0
//! Deterministic Rust-vs-Lean Differential Random Testing (DRT) harness for
//! `up-wire-protobuf-core`.
//!
//! Generates 700 deterministic randomized and adversarial boundary vectors across all seven
//! protobuf wire categories (`varint`, `uuid`, `status`, `uuri_current`, `uuri_packed_adapter`,
//! `uattributes`, and `umessage`), including `WireCodec` + `encode_framed`/`decode_framed`,
//! malformed/non-minimal varints, strict UTF-8 rejection, GD-1 nested unknown groups (depths
//! 1..=65), and `PackedAdapter` width/presence bounds, evaluates every vector through
//! `up-wire-protobuf-core`, and cross-checks 100% verdict-for-verdict agreement against the
//! compiled Lean 4 `up-wire-protobuf-drt` oracle (`UPProtocol.Spec.Wires.Protobuf` `v0.12.1`).

use std::fmt::Write as _;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use up_core::attributes::{EncodingId, UAttributes, UAttributesRef, UMessage, UMessageType};
use up_core::status::{UStatus, UStatusCode};
use up_core::uri::{AuthorityName, EntityId, MAX_AUTHORITY_LEN, UUri};
use up_core::uuid::UUID;
use up_core::wire::{NoEnvelope, WireCodec, WireEnvelope, decode_framed, encode_framed};
use up_wire_protobuf_core::{
    DecodeError, DecodedAttributes, EncodeError, GroupStackLimit, MAX_GROUP_DEPTH, MAX_UUID_LEN,
    MAX_UURI_LEN, OwnedMessage, OwnedStatus, PROTOBUF_WIRE_FORMAT_ID, ProtobufAttributesCodec,
    ProtobufMessageCodec, ProtobufStatusCodec, ProtobufUUriCodec, ProtobufUuidCodec, UriDescriptor,
    VarintError, decode_status, decode_uattributes, decode_umessage, decode_uprotocol_uuid,
    decode_uuid, decode_uuri, encode_status, encode_uattributes, encode_umessage, encode_uuid,
    encode_uuri, read_canonical_uint32, read_canonical_varint, read_length_delimited, read_tag,
    read_uint32, read_varint, read_varint_at_most_five_bytes, skip_field, write_varint,
};

/// Fixed seed (`"UPPROTOB"`) for reproducible deterministic DRT vector generation.
pub const DEFAULT_SEED: u64 = 0x5550_5052_4f54_4f42;

/// Total number of deterministic vectors enforced by the DRT harness (`>= 660`).
pub const TOTAL_VECTORS: usize = 700;

/// Number of perturbed-input live-oracle negative control probes (one per category).
pub const LIVE_NEGATIVE_CONTROLS: usize = 7;

const VARINT_VECTORS: usize = 100;
const UUID_VECTORS: usize = 100;
const STATUS_VECTORS: usize = 100;
const UURI_CURRENT_VECTORS: usize = 100;
const UURI_PACKED_VECTORS: usize = 100;
const UATTRIBUTES_VECTORS: usize = 100;
const UMESSAGE_VECTORS: usize = 100;

const STATUS_MSG_CAP: usize = 16;
const ATTR_TOKEN_CAP: usize = 16;
const ATTR_TRACE_CAP: usize = 64;
const MSG_PAYLOAD_CAP: usize = 32;

/// Single DRT vector paired with its wire input line and expected Rust verdict line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DrtCase {
    /// Stable vector identifier (e.g. `varint_000`).
    pub id: String,
    /// Input line sent to the Lean 4 oracle on stdin.
    pub input: String,
    /// Verdict line computed by `up-wire-protobuf-core`.
    pub rust_verdict: String,
}

/// One verdict mismatch between `up-wire-protobuf-core` and the Lean 4 oracle.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Divergence {
    /// Zero-based index in the corpus.
    pub index: usize,
    /// Vector identifier.
    pub id: String,
    /// Exact input vector sent to the oracle.
    pub input: String,
    /// Verdict produced by `up-wire-protobuf-core`.
    pub rust_verdict: String,
    /// Verdict produced by the Lean 4 oracle.
    pub lean_verdict: String,
}

/// Summary of a differential cross-check run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DrtReport {
    /// Total number of vectors evaluated.
    pub total: usize,
    /// Number of vectors with exact verdict-for-verdict agreement.
    pub matched: usize,
    /// All observed divergences (empty on pass).
    pub divergences: Vec<Divergence>,
}

/// Minimal outer `WireEnvelope` verifying zero-copy framing composition and tamper detection.
struct XorEnvelope;

impl WireEnvelope for XorEnvelope {
    fn header_len(&self) -> usize {
        2
    }

    fn trailer_len(&self) -> usize {
        1
    }

    fn seal(
        &self,
        header: &mut [u8],
        payload: &[u8],
        trailer: &mut [u8],
    ) -> Result<(), UStatusCode> {
        let [h0, h1] = header else {
            return Err(UStatusCode::INVALID_ARGUMENT);
        };
        let [t0] = trailer else {
            return Err(UStatusCode::INVALID_ARGUMENT);
        };
        *h0 = 0xE2;
        *h1 = 0xE1;
        let mut acc = 0x5Au8;
        for &b in payload {
            acc ^= b;
        }
        *t0 = acc;
        Ok(())
    }

    fn verify<'a>(&self, frame: &'a [u8]) -> Result<&'a [u8], UStatusCode> {
        let [0xE2, 0xE1, body @ .., checksum] = frame else {
            return Err(UStatusCode::DATA_LOSS);
        };
        let mut acc = 0x5Au8;
        for &b in body {
            acc ^= b;
        }
        if *checksum != acc {
            return Err(UStatusCode::DATA_LOSS);
        }
        Ok(body)
    }
}

/// Deterministic SplitMix64 PRNG (zero external dependencies).
#[derive(Debug, Clone)]
struct Rng {
    state: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn next_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }

    fn next_u8(&mut self) -> u8 {
        u8::try_from(self.next_u64() & 0xff).unwrap_or(0)
    }

    fn next_u16(&mut self) -> u16 {
        u16::try_from(self.next_u64() & 0xffff).unwrap_or(0)
    }

    fn next_u32(&mut self) -> u32 {
        u32::try_from(self.next_u64() & 0xffff_ffff).unwrap_or(0)
    }

    fn next_i32(&mut self) -> i32 {
        i32::from_le_bytes(self.next_u32().to_le_bytes())
    }

    fn range_u64(&mut self, bound: u64) -> u64 {
        if bound == 0 {
            return 0;
        }
        self.next_u64() % bound
    }

    fn range_usize(&mut self, bound: usize) -> usize {
        if bound == 0 {
            return 0;
        }
        usize::try_from(self.next_u64() % u64::try_from(bound).unwrap_or(1)).unwrap_or(0)
    }

    fn pick_bytes(&mut self, len: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            out.push(self.next_u8());
        }
        out
    }

    fn pick_v7_uuid(&mut self) -> UUID {
        let ts = self.next_u64() & 0x0000_ffff_ffff_ffff;
        let rand_a = self.next_u64() & 0x0fff;
        let rand_b = self.next_u64() & 0x3fff_ffff_ffff_ffff;
        let msb = (ts << 16) | 0x7000 | rand_a;
        let lsb = 0x8000_0000_0000_0000 | rand_b;
        UUID::from_words(msb, lsb)
    }

    fn pick_any_uuid(&mut self) -> UUID {
        match self.range_u64(4) {
            0 => UUID::NIL,
            1 | 2 => self.pick_v7_uuid(),
            _ => UUID::from_words(self.next_u64(), self.next_u64()),
        }
    }

    fn pick_utf8_string(&mut self, max_len: usize) -> String {
        let choices = [
            "",
            "a",
            "vcu-1",
            "ecu.zone-a",
            "café",
            "日本語",
            "ok-1234567890123",
            "over-sixteen-bytes-msg",
            "[2001:db8::1]",
            "*",
        ];
        if self.range_u64(3) != 0 {
            let s = choices
                .get(self.range_usize(choices.len()))
                .copied()
                .unwrap_or("vcu");
            if s.len() <= max_len {
                return s.to_owned();
            }
        }
        let target = self.range_usize(max_len.saturating_add(1));
        let mut out = String::with_capacity(target);
        for _ in 0..target {
            let ch = b'a'.wrapping_add(u8::try_from(self.range_u64(26)).unwrap_or(0));
            out.push(char::from(ch));
        }
        out
    }

    fn pick_uuri(&mut self, max_auth_len: usize) -> UUri {
        let auth_s = self.pick_utf8_string(max_auth_len.min(MAX_AUTHORITY_LEN));
        let auth = AuthorityName::from_utf8_bytes(auth_s.as_bytes())
            .unwrap_or_else(|_| AuthorityName::empty());
        let type_id = match self.range_u64(5) {
            0 => 0,
            1 => u16::MAX,
            _ => self.next_u16(),
        };
        let inst_id = match self.range_u64(5) {
            0 => 0,
            1 => u16::MAX,
            _ => self.next_u16(),
        };
        let major = match self.range_u64(5) {
            0 => 0,
            1 => u8::MAX,
            _ => self.next_u8(),
        };
        let res_id = match self.range_u64(5) {
            0 => 0,
            1 => u16::MAX,
            _ => self.next_u16(),
        };
        UUri::from_packed_fields(auth, EntityId::from_parts(type_id, inst_id), major, res_id)
    }

    fn pick_valid_any(&mut self) -> Vec<u8> {
        let mut out = Vec::new();
        if self.next_bool() {
            let url = match self.range_u64(4) {
                0 => "",
                1 => "type.googleapis.com/example.Detail",
                2 => "x",
                _ => "type.googleapis.com/café",
            };
            push_block(&mut out, 0x0A, url.as_bytes());
        }
        if self.next_bool() {
            let vlen = self.range_usize(8);
            let val = self.pick_bytes(vlen);
            push_block(&mut out, 0x12, &val);
        }
        if self.range_u64(4) == 0 {
            // Unknown varint field 5 inside Any
            out.push(0x28);
            push_varint(&mut out, self.range_u64(500));
        }
        out
    }

    fn pick_random_unknown_field(&mut self, field_num: u32) -> Vec<u8> {
        let mut out = Vec::new();
        match self.range_u64(5) {
            0 => {
                push_varint(&mut out, u64::from(field_num) << 3);
                push_varint(&mut out, self.next_u64());
            }
            1 => {
                push_varint(&mut out, (u64::from(field_num) << 3) | 1);
                out.extend_from_slice(&self.next_u64().to_le_bytes());
            }
            2 => {
                push_varint(&mut out, (u64::from(field_num) << 3) | 2);
                let len = self.range_usize(6);
                let body = self.pick_bytes(len);
                push_varint(&mut out, u64::try_from(body.len()).unwrap_or(0));
                out.extend_from_slice(&body);
            }
            3 => {
                push_varint(&mut out, (u64::from(field_num) << 3) | 3);
                // Inner field 20 varint
                push_varint(&mut out, 20u64 << 3);
                push_varint(&mut out, self.range_u64(300));
                push_varint(&mut out, (u64::from(field_num) << 3) | 4);
            }
            _ => {
                push_varint(&mut out, (u64::from(field_num) << 3) | 5);
                out.extend_from_slice(&self.next_u32().to_le_bytes());
            }
        }
        out
    }

    fn pick_attrs_spec(&mut self, allow_invalid_utf8: bool) -> AttrSpec {
        let id = if self.next_bool() {
            Some(self.pick_any_uuid())
        } else {
            None
        };
        let kind = i32::try_from(self.range_u64(5)).unwrap_or(0);
        let source = if self.next_bool() {
            Some(self.pick_uuri(24))
        } else {
            None
        };
        let sink = if self.next_bool() {
            Some(self.pick_uuri(24))
        } else {
            None
        };
        let priority = match self.range_u64(6) {
            0 => 0,
            1 => -1,
            2 => i32::MIN,
            3 => i32::MAX,
            4 => i32::try_from(self.range_u64(8)).unwrap_or(0),
            _ => self.next_i32(),
        };
        let ttl = match self.range_u64(4) {
            0 => 0,
            1 => u32::MAX,
            _ => self.next_u32(),
        };
        let permission_level = match self.range_u64(4) {
            0 => None,
            1 => Some(0),
            2 => Some(u32::MAX),
            _ => Some(self.next_u32()),
        };
        let commstatus = match self.range_u64(5) {
            0 => None,
            1 => Some(0),
            2 => Some(-1),
            3 => Some(i32::try_from(self.range_u64(17)).unwrap_or(0)),
            _ => Some(self.next_i32()),
        };
        let request_id = if self.next_bool() {
            Some(self.pick_any_uuid())
        } else {
            None
        };
        let token = match self.range_u64(5) {
            0 => None,
            1 => Some(Vec::new()),
            2 if allow_invalid_utf8 => Some(vec![0xFF, 0xFE]),
            3 => Some(self.pick_utf8_string(24).into_bytes()),
            _ => Some(self.pick_utf8_string(12).into_bytes()),
        };
        let traceparent = match self.range_u64(5) {
            0 => None,
            1 => Some(Vec::new()),
            2 if allow_invalid_utf8 => Some(vec![0xC0, 0x80]),
            3 => Some(b"00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01".to_vec()),
            _ => Some(self.pick_utf8_string(20).into_bytes()),
        };
        let encoding = match self.range_u64(4) {
            0 => None,
            1 => Some(0),
            2 => Some(u16::MAX),
            _ => Some(self.next_u16()),
        };
        AttrSpec {
            id,
            kind,
            source,
            sink,
            priority,
            ttl,
            permission_level,
            commstatus,
            request_id,
            token,
            traceparent,
            encoding,
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Wire-encoding & verdict formatting helpers                                 */
/* -------------------------------------------------------------------------- */

fn b_str(b: bool) -> &'static str {
    if b { "1" } else { "0" }
}

fn fmt_hex(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "-".to_owned();
    }
    let mut out = String::with_capacity(bytes.len().saturating_mul(2));
    for &b in bytes {
        let _ = write!(out, "{b:02x}");
    }
    out
}

fn fmt_opt_bytes(opt: Option<&[u8]>) -> String {
    match opt {
        None => "none".to_owned(),
        Some(bs) => format!("some:{}", fmt_hex(bs)),
    }
}

fn fmt_bytes_csv(slices: &[&[u8]]) -> String {
    if slices.is_empty() {
        return "-".to_owned();
    }
    let mut out = String::new();
    for (i, s) in slices.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&fmt_hex(s));
    }
    out
}

fn fmt_opt_uuid(opt: Option<UUID>) -> String {
    match opt {
        None => "none".to_owned(),
        Some(id) => format!("{},{}", id.msb(), id.lsb()),
    }
}

fn fmt_uuri(u: &UUri) -> String {
    format!(
        "{},{},{},{},{}",
        fmt_hex(u.authority_bytes()),
        u.uentity_type_id(),
        u.uentity_instance_id(),
        u.uentity_major_version(),
        u.resource_id()
    )
}

fn fmt_opt_uuri(opt: Option<&UUri>) -> String {
    match opt {
        None => "none".to_owned(),
        Some(u) => fmt_uuri(u),
    }
}

fn fmt_opt_u32(opt: Option<u32>) -> String {
    match opt {
        None => "none".to_owned(),
        Some(v) => v.to_string(),
    }
}

fn fmt_opt_i32(opt: Option<i32>) -> String {
    match opt {
        None => "none".to_owned(),
        Some(v) => v.to_string(),
    }
}

fn fmt_opt_u16(opt: Option<u16>) -> String {
    match opt {
        None => "none".to_owned(),
        Some(v) => v.to_string(),
    }
}

fn fmt_decoded_attrs(a: &DecodedAttributes<'_>) -> String {
    format!(
        "{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}",
        fmt_opt_uuid(a.id()),
        a.kind_raw(),
        fmt_opt_uuri(a.source()),
        fmt_opt_uuri(a.sink()),
        a.priority(),
        a.ttl(),
        fmt_opt_u32(a.permission_level()),
        fmt_opt_i32(a.commstatus().map(UStatusCode::raw_code)),
        fmt_opt_uuid(a.request_id()),
        fmt_opt_bytes(a.token_bytes()),
        fmt_opt_bytes(a.traceparent_bytes()),
        fmt_opt_u16(a.encoding().map(|e| e.0)),
    )
}

fn fmt_owned_attrs<const T: usize, const R: usize>(a: &UAttributes<T, R>) -> String {
    let view = a.as_attributes_ref();
    let kind_raw = match view.kind {
        Some(k) => k.to_i32(),
        None => 0,
    };
    format!(
        "{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}",
        fmt_opt_uuid(view.id),
        kind_raw,
        fmt_opt_uuri(view.source),
        fmt_opt_uuri(view.sink),
        view.priority,
        view.ttl,
        fmt_opt_u32(view.permission_level),
        fmt_opt_i32(view.commstatus.map(UStatusCode::raw_code)),
        fmt_opt_uuid(view.request_id),
        fmt_opt_bytes(view.token),
        fmt_opt_bytes(view.traceparent),
        fmt_opt_u16(view.encoding.map(|e| e.0)),
    )
}

fn decode_err_name(err: DecodeError) -> &'static str {
    match err {
        DecodeError::Malformed => "malformed",
        DecodeError::OutOfRange => "out_of_range",
        DecodeError::GroupDepthExceeded => "depth_exceeded",
        DecodeError::InvalidUuid => "invalid_uuid",
        DecodeError::AuthorityTooLong => "authority_too_long",
    }
}

fn push_varint(out: &mut Vec<u8>, value: u64) {
    let (buf, len) = write_varint(value);
    if let Some(slice) = buf.get(..len) {
        out.extend_from_slice(slice);
    }
}

fn push_block(out: &mut Vec<u8>, key: u8, body: &[u8]) {
    out.push(key);
    push_varint(out, u64::try_from(body.len()).unwrap_or(0));
    out.extend_from_slice(body);
}

fn push_i32_varint(out: &mut Vec<u8>, value: i32) {
    let [b0, b1, b2, b3] = value.to_le_bytes();
    let sign = if value < 0 { 0xff } else { 0x00 };
    let wide = u64::from_le_bytes([b0, b1, b2, b3, sign, sign, sign, sign]);
    push_varint(out, wide);
}

/// Build `depth` nested start-groups followed by `depth` matching end-groups for `field_num`.
fn nested_groups(field_num: u32, depth: usize) -> Vec<u8> {
    let start_key = (u64::from(field_num) << 3) | 3;
    let end_key = (u64::from(field_num) << 3) | 4;
    let mut out = Vec::new();
    for _ in 0..depth {
        push_varint(&mut out, start_key);
    }
    for _ in 0..depth {
        push_varint(&mut out, end_key);
    }
    out
}

/// Build a Stage-5 `PackedAdapter` `UUri` wire frame with all four required fields physically present.
fn encode_stage5_uuri(u: &UUri) -> Vec<u8> {
    let mut out = Vec::new();
    push_block(&mut out, 0x0A, u.authority_bytes());
    out.push(0x10);
    let packed = u32::from(u.uentity_type_id()) | (u32::from(u.uentity_instance_id()) << 16);
    push_varint(&mut out, u64::from(packed));
    out.push(0x18);
    push_varint(&mut out, u64::from(u.uentity_major_version()));
    out.push(0x20);
    push_varint(&mut out, u64::from(u.resource_id()));
    out
}

fn make_uuri(auth: &[u8], type_id: u16, inst_id: u16, major: u8, res_id: u16) -> UUri {
    let host = AuthorityName::from_utf8_bytes(auth).unwrap_or_else(|_| AuthorityName::empty());
    UUri::from_packed_fields(host, EntityId::from_parts(type_id, inst_id), major, res_id)
}

fn append_uuri_tokens(buf: &mut String, u: &UUri) {
    let _ = write!(
        buf,
        " {} {} {} {} {}",
        fmt_hex(u.authority_bytes()),
        u.uentity_type_id(),
        u.uentity_instance_id(),
        u.uentity_major_version(),
        u.resource_id()
    );
}

/* -------------------------------------------------------------------------- */
/* Category 1: `varint` (100 vectors)                                         */
/* -------------------------------------------------------------------------- */

#[derive(Debug, Clone)]
struct VarintParams {
    enc_val: u64,
    var_bytes: Vec<u8>,
    tag_bytes: Vec<u8>,
    skip_field: u32,
    skip_wt: u8,
    skip_bytes: Vec<u8>,
}

fn eval_varint_case(id: String, p: &VarintParams) -> Result<DrtCase, String> {
    let input = format!(
        "varint {id} {} {} {} {} {} {}",
        p.enc_val,
        fmt_hex(&p.var_bytes),
        fmt_hex(&p.tag_bytes),
        p.skip_field,
        p.skip_wt,
        fmt_hex(&p.skip_bytes)
    );

    let (enc_buf, enc_len) = write_varint(p.enc_val);
    let enc_slice = enc_buf
        .get(..enc_len)
        .ok_or_else(|| "write_varint length out of bounds".to_owned())?;
    if read_varint(enc_slice) != Some((p.enc_val, enc_len)) {
        return Err(format!(
            "varint {id}: write_varint/read_varint round-trip failed"
        ));
    }
    if read_canonical_varint(enc_slice) != Some((p.enc_val, enc_len)) {
        return Err(format!(
            "varint {id}: write_varint/read_canonical_varint round-trip failed"
        ));
    }
    let enc_str = format!("{enc_len}:{}", fmt_hex(enc_slice));

    let u64_str = match read_varint(&p.var_bytes) {
        None => "none".to_owned(),
        Some((v, n)) => format!("ok:{v}:{n}"),
    };
    let canon_u64_str = match read_canonical_varint(&p.var_bytes) {
        None => "none".to_owned(),
        Some((v, n)) => format!("ok:{v}:{n}"),
    };
    let var5_str = match read_varint_at_most_five_bytes(&p.var_bytes) {
        None => "none".to_owned(),
        Some((v, n)) => format!("ok:{v}:{n}"),
    };
    let u32_str = match read_uint32(&p.var_bytes) {
        Ok((v, n)) => format!("ok:{v}:{n}"),
        Err(VarintError::Malformed) => "err:malformed".to_owned(),
        Err(VarintError::OutOfRange) => "err:out_of_range".to_owned(),
    };
    let canon_u32_str = match read_canonical_uint32(&p.var_bytes) {
        Ok((v, n)) => format!("ok:{v}:{n}"),
        Err(VarintError::Malformed) => "err:malformed".to_owned(),
        Err(VarintError::OutOfRange) => "err:out_of_range".to_owned(),
    };
    let block_str = match read_length_delimited(&p.var_bytes) {
        None => "none".to_owned(),
        Some((hdr, body)) => format!("ok:{hdr}:{body}"),
    };
    let tag_str = match read_tag(&p.tag_bytes) {
        None => "none".to_owned(),
        Some((tag, n)) => format!(
            "ok:{}:{}:{}:{n}",
            tag.field_number(),
            tag.wire_type(),
            tag.raw_key()
        ),
    };
    let skip_str = match skip_field(p.skip_field, p.skip_wt, &p.skip_bytes) {
        Ok(n) => format!("ok:{n}"),
        Err(GroupStackLimit::Malformed) => "err:malformed".to_owned(),
        Err(GroupStackLimit::GroupDepthExceeded) => "err:depth_exceeded".to_owned(),
    };

    let rust_verdict = format!(
        "varint {id} {enc_str} {u64_str} {canon_u64_str} {var5_str} {u32_str} {canon_u32_str} {block_str} {tag_str} {skip_str}"
    );
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn build_varint_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    // 63 nested inner start-groups + 64 end-groups (depth 64 total, accepted)
    let mut g64_body = vec![0x2bu8; MAX_GROUP_DEPTH - 1];
    g64_body.extend(std::iter::repeat_n(0x2cu8, MAX_GROUP_DEPTH));
    // 64 nested inner start-groups + 65 end-groups (depth 65 total, GD-1 refused)
    let mut g65_body = vec![0x2bu8; MAX_GROUP_DEPTH];
    g65_body.extend(std::iter::repeat_n(0x2cu8, MAX_GROUP_DEPTH + 1));
    // 64 nested inner start-groups with truncated tail (GD-1 still triggers before EOF)
    let g65_unclosed = vec![0x2bu8; MAX_GROUP_DEPTH];

    let curated: Vec<VarintParams> = vec![
        // 0: zero, empty inputs, wt 0 simple
        VarintParams {
            enc_val: 0,
            var_bytes: vec![],
            tag_bytes: vec![],
            skip_field: 1,
            skip_wt: 0,
            skip_bytes: vec![0x00],
        },
        // 1: 127 boundary, single-byte varint, field 1 wt 0, wt 1 valid 8B
        VarintParams {
            enc_val: 127,
            var_bytes: vec![0x00],
            tag_bytes: vec![0x08],
            skip_field: 1,
            skip_wt: 1,
            skip_bytes: vec![1, 2, 3, 4, 5, 6, 7, 8, 9],
        },
        // 2: 128 boundary, non-minimal 2-byte zero [0x80, 0x00], field 0 invalid tag, wt 1 short 7B
        VarintParams {
            enc_val: 128,
            var_bytes: vec![0x80, 0x00],
            tag_bytes: vec![0x00],
            skip_field: 1,
            skip_wt: 1,
            skip_bytes: vec![1, 2, 3, 4, 5, 6, 7],
        },
        // 3: 150, non-minimal 2-byte 1 [0x81, 0x00], field 0 wt 2 invalid, wt 2 valid block
        VarintParams {
            enc_val: 150,
            var_bytes: vec![0x81, 0x00],
            tag_bytes: vec![0x02],
            skip_field: 2,
            skip_wt: 2,
            skip_bytes: vec![0x02, b'h', b'i', 0xff],
        },
        // 4: 300, non-minimal 5-byte zero, MAX_FIELD tag (0xFFFF_FFFF), wt 2 truncated
        VarintParams {
            enc_val: 300,
            var_bytes: vec![0x80, 0x80, 0x80, 0x80, 0x00],
            tag_bytes: vec![0xff, 0xff, 0xff, 0xff, 0x0f],
            skip_field: 2,
            skip_wt: 2,
            skip_bytes: vec![0x03, b'h', b'i'],
        },
        // 5: 16383, valid block [0x02, 'h', 'i', 0xFF], MAX_FIELD+1 invalid tag (2^32), wt 5 valid 4B
        VarintParams {
            enc_val: 16_383,
            var_bytes: vec![0x02, b'h', b'i', 0xff],
            tag_bytes: vec![0x80, 0x80, 0x80, 0x80, 0x10],
            skip_field: 3,
            skip_wt: 5,
            skip_bytes: vec![1, 2, 3, 4, 5],
        },
        // 6: 16384, u32::MAX 5-byte canonical, reserved wt 6 valid tag, wt 5 short 3B
        VarintParams {
            enc_val: 16_384,
            var_bytes: vec![0xff, 0xff, 0xff, 0xff, 0x0f],
            tag_bytes: vec![0x0e],
            skip_field: 3,
            skip_wt: 5,
            skip_bytes: vec![1, 2, 3],
        },
        // 7: u16::MAX, 2^32 5-byte (u32 OutOfRange, var5 ok, u64 ok), reserved wt 7 valid tag, wt 6 malformed
        VarintParams {
            enc_val: u64::from(u16::MAX),
            var_bytes: vec![0x80, 0x80, 0x80, 0x80, 0x10],
            tag_bytes: vec![0x0f],
            skip_field: 4,
            skip_wt: 6,
            skip_bytes: vec![0x00],
        },
        // 8: 2^31 - 1, 2^31 (block rejected >= 2^31, u32 ok), non-minimal valid tag [0x88, 0x00], wt 7 malformed
        VarintParams {
            enc_val: 0x7fff_ffff,
            var_bytes: vec![0x80, 0x80, 0x80, 0x80, 0x08],
            tag_bytes: vec![0x88, 0x00],
            skip_field: 4,
            skip_wt: 7,
            skip_bytes: vec![0x00],
        },
        // 9: 2^32 - 1, 6-byte varint (var5 none, u32 malformed, u64 ok), truncated tag, wt 4 standalone end-group
        VarintParams {
            enc_val: u64::from(u32::MAX),
            var_bytes: vec![0x80, 0x80, 0x80, 0x80, 0x80, 0x01],
            tag_bytes: vec![0x80],
            skip_field: 5,
            skip_wt: 4,
            skip_bytes: vec![],
        },
        // 10: 2^32, 10-byte u64::MAX, valid multi-byte tag, wt 3 simple group
        VarintParams {
            enc_val: 1u64 << 32,
            var_bytes: vec![0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01],
            tag_bytes: vec![0x90, 0x01],
            skip_field: 1,
            skip_wt: 3,
            skip_bytes: vec![0x10, 0x05, 0x0c, 0xff],
        },
        // 11: 2^35 - 1, 10-byte overflow (byte 9 = 0x02), 6-byte tag none, wt 3 mismatched end-group
        VarintParams {
            enc_val: (1u64 << 35) - 1,
            var_bytes: vec![0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02],
            tag_bytes: vec![0x88, 0x80, 0x80, 0x80, 0x80, 0x00],
            skip_field: 1,
            skip_wt: 3,
            skip_bytes: vec![0x14],
        },
        // 12: 2^63 - 1, 11-byte varint none, valid tag, wt 3 unclosed group
        VarintParams {
            enc_val: (1u64 << 63) - 1,
            var_bytes: vec![
                0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01,
            ],
            tag_bytes: vec![0x12],
            skip_field: 1,
            skip_wt: 3,
            skip_bytes: vec![0x10, 0x05],
        },
        // 13: 2^63, unterminated 1-byte [0x80], valid tag, wt 3 GD-1 exact depth 64 accepted
        VarintParams {
            enc_val: 1u64 << 63,
            var_bytes: vec![0x80],
            tag_bytes: vec![0x2b],
            skip_field: 5,
            skip_wt: 3,
            skip_bytes: g64_body,
        },
        // 14: u64::MAX, unterminated 5-byte, valid tag, wt 3 GD-1 depth 65 refused
        VarintParams {
            enc_val: u64::MAX,
            var_bytes: vec![0x80, 0x80, 0x80, 0x80, 0x80],
            tag_bytes: vec![0x2b],
            skip_field: 5,
            skip_wt: 3,
            skip_bytes: g65_body,
        },
        // 15: 1, non-minimal block len [0x82, 0x00, 0xaa, 0xbb], valid tag, wt 3 GD-1 depth 65 unclosed
        VarintParams {
            enc_val: 1,
            var_bytes: vec![0x82, 0x00, 0xaa, 0xbb],
            tag_bytes: vec![0x2c],
            skip_field: 5,
            skip_wt: 3,
            skip_bytes: g65_unclosed,
        },
        // 16: 0x0123_4567_89ab_cdef, 10-byte non-minimal zero, tag, wt 0 truncated
        VarintParams {
            enc_val: 0x0123_4567_89ab_cdef,
            var_bytes: vec![0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00],
            tag_bytes: vec![0x18],
            skip_field: 1,
            skip_wt: 0,
            skip_bytes: vec![0x80, 0x80],
        },
        // 17: 0xdead_beef, 5-byte max 2^35-1 [0xff, 0xff, 0xff, 0xff, 0x7f], tag, wt 3 nested different fields
        VarintParams {
            enc_val: 0xdead_beef,
            var_bytes: vec![0xff, 0xff, 0xff, 0xff, 0x7f],
            tag_bytes: vec![0x20],
            skip_field: 1,
            skip_wt: 3,
            skip_bytes: vec![
                0x13, 0x18, 0x96, 0x01, 0x25, 1, 2, 3, 4, 0x29, 1, 2, 3, 4, 5, 6, 7, 8, 0x32, 0x01,
                0xaa, 0x14, 0x0c,
            ],
        },
        // 18: 255, unterminated 10-byte, tag, wt 0 10-byte overflow
        VarintParams {
            enc_val: 255,
            var_bytes: vec![0x80; 10],
            tag_bytes: vec![0x28],
            skip_field: 1,
            skip_wt: 0,
            skip_bytes: vec![0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02],
        },
        // 19: 256, valid empty block [0x00, 0xff], tag, wt 2 empty block [0x00]
        VarintParams {
            enc_val: 256,
            var_bytes: vec![0x00, 0xff],
            tag_bytes: vec![0x30],
            skip_field: 1,
            skip_wt: 2,
            skip_bytes: vec![0x00],
        },
    ];

    let mut cases = Vec::with_capacity(VARINT_VECTORS);
    for (i, p) in curated.iter().enumerate() {
        cases.push(eval_varint_case(format!("varint_{i:03}"), p)?);
    }

    while cases.len() < VARINT_VECTORS {
        let idx = cases.len();
        let enc_val = match rng.range_u64(5) {
            0 => rng.range_u64(256),
            1 => rng.range_u64(1 << 21),
            2 => rng.range_u64(1 << 35),
            _ => rng.next_u64(),
        };
        let var_bytes = match rng.range_u64(6) {
            0 => {
                let (b, l) = write_varint(rng.next_u64());
                let mut v = b.get(..l).unwrap_or(&[]).to_vec();
                let extra = rng.range_usize(4);
                v.extend_from_slice(&rng.pick_bytes(extra));
                v
            }
            1 => {
                // Length-delimited block
                let blen = rng.range_usize(8);
                let mut v = Vec::new();
                push_varint(&mut v, u64::try_from(blen).unwrap_or(0));
                v.extend_from_slice(&rng.pick_bytes(blen));
                v
            }
            2 => {
                // Non-minimal 2..=5 byte varint
                let pad = rng.range_usize(4).saturating_add(1);
                let mut v = Vec::with_capacity(pad.saturating_add(1));
                v.push(0x80 | (rng.next_u8() & 0x7f));
                v.extend(std::iter::repeat_n(0x80u8, pad.saturating_sub(1)));
                v.push(0x00);
                v
            }
            3 => {
                // 5-byte value >= 2^32
                vec![
                    0x80 | rng.next_u8(),
                    0x80 | rng.next_u8(),
                    0x80 | rng.next_u8(),
                    0x80 | rng.next_u8(),
                    0x10 | (rng.next_u8() & 0x6f),
                ]
            }
            _ => {
                let len = rng.range_usize(12);
                rng.pick_bytes(len)
            }
        };
        let tag_bytes = match rng.range_u64(3) {
            0 => {
                let f = rng.range_u64(1000).saturating_add(1);
                let wt = rng.range_u64(8);
                let mut v = Vec::new();
                push_varint(&mut v, (f << 3) | wt);
                v
            }
            _ => {
                let len = rng.range_usize(7);
                rng.pick_bytes(len)
            }
        };
        let skip_field_num = u32::try_from(rng.range_u64(30).saturating_add(1)).unwrap_or(1);
        let skip_wt = u8::try_from(rng.range_u64(8)).unwrap_or(0);
        let skip_bytes = match (skip_wt, rng.range_u64(3)) {
            (0, 0) => {
                let mut v = Vec::new();
                push_varint(&mut v, rng.next_u64());
                v
            }
            (1, 0) => {
                let len = 8 + rng.range_usize(3);
                rng.pick_bytes(len)
            }
            (2, 0) => {
                let n = rng.range_usize(6);
                let mut v = Vec::new();
                push_varint(&mut v, u64::try_from(n).unwrap_or(0));
                v.extend_from_slice(&rng.pick_bytes(n));
                v
            }
            (3, 0) => {
                let depth = rng.range_usize(5);
                let mut v = nested_groups(skip_field_num + 1, depth);
                push_varint(&mut v, (u64::from(skip_field_num) << 3) | 4);
                v
            }
            (5, 0) => {
                let len = 4 + rng.range_usize(3);
                rng.pick_bytes(len)
            }
            _ => {
                let n = rng.range_usize(10);
                rng.pick_bytes(n)
            }
        };
        cases.push(eval_varint_case(
            format!("varint_{idx:03}"),
            &VarintParams {
                enc_val,
                var_bytes,
                tag_bytes,
                skip_field: skip_field_num,
                skip_wt,
                skip_bytes,
            },
        )?);
    }
    Ok(cases)
}

/* -------------------------------------------------------------------------- */
/* Category 2: `uuid` (100 vectors)                                           */
/* -------------------------------------------------------------------------- */

#[derive(Debug, Clone)]
struct UuidParams {
    msb: u64,
    lsb: u64,
    out_cap: usize,
    wire: Vec<u8>,
}

fn eval_uuid_case(id: String, p: &UuidParams) -> Result<DrtCase, String> {
    if ProtobufUuidCodec.wire_format() != PROTOBUF_WIRE_FORMAT_ID {
        return Err("ProtobufUuidCodec wire_format mismatch".to_owned());
    }
    let u = UUID::from_words(p.msb, p.lsb);
    let input = format!(
        "uuid {id} {} {} {} {}",
        p.msb,
        p.lsb,
        p.out_cap,
        fmt_hex(&p.wire)
    );

    let mut enc_buf = vec![0xA5u8; p.out_cap];
    let enc_str = match encode_uuid(&u, &mut enc_buf) {
        Ok(len) => {
            let written = enc_buf
                .get(..len)
                .ok_or_else(|| "encode_uuid length out of bounds".to_owned())?;
            if enc_buf
                .get(len..)
                .is_some_and(|t| t.iter().any(|&b| b != 0xA5))
            {
                return Err(format!("uuid {id}: encode_uuid modified trailing bytes"));
            }
            if decode_uuid(written) != Ok(u) {
                return Err(format!(
                    "uuid {id}: encode_uuid/decode_uuid round-trip failed"
                ));
            }
            format!("ok:{len}:{}", fmt_hex(written))
        }
        Err(EncodeError::OutputTooSmall) => {
            if enc_buf.iter().any(|&b| b != 0xA5) {
                return Err(format!("uuid {id}: encode_uuid mutated buffer on error"));
            }
            "err:output_too_small".to_owned()
        }
        Err(other) => return Err(format!("uuid {id}: unexpected encode_uuid error {other:?}")),
    };

    let dec_str = match decode_uuid(&p.wire) {
        Ok(d) => format!("ok:{}:{}:{}", d.msb(), d.lsb(), b_str(d.is_uprotocol())),
        Err(e) => format!("err:{}", decode_err_name(e)),
    };

    let dec_v7_str = match decode_uprotocol_uuid(&p.wire) {
        Ok(d) => format!("ok:{}:{}", d.msb(), d.lsb()),
        Err(e) => format!("err:{}", decode_err_name(e)),
    };

    let mut fbuf = vec![0xA5u8; p.out_cap];
    let codec_enc_str = match encode_framed(&ProtobufUuidCodec, &NoEnvelope, &u, &mut fbuf) {
        Ok(len) => {
            let written = fbuf
                .get(..len)
                .ok_or_else(|| "encode_framed uuid length out of bounds".to_owned())?;
            if fbuf.get(len..).is_some_and(|t| t.iter().any(|&b| b != 0)) {
                return Err(format!("uuid {id}: encode_framed left non-zero tail"));
            }
            // Verify outer WireEnvelope composition too.
            let mut e2e_buf = vec![0x5Au8; len.saturating_add(4)];
            let e2e_len = encode_framed(&ProtobufUuidCodec, &XorEnvelope, &u, &mut e2e_buf)
                .map_err(|e| format!("uuid {id}: XorEnvelope encode failed: {e:?}"))?;
            let mut e2e_out = UUID::NIL;
            let e2e_slice = e2e_buf
                .get(..e2e_len)
                .ok_or_else(|| "e2e_len out of bounds".to_owned())?;
            decode_framed(&ProtobufUuidCodec, &XorEnvelope, e2e_slice, &mut e2e_out)
                .map_err(|e| format!("uuid {id}: XorEnvelope decode failed: {e:?}"))?;
            if e2e_out != u {
                return Err(format!("uuid {id}: XorEnvelope round-trip mismatch"));
            }
            format!(
                "ok:{}:{len}:{}",
                PROTOBUF_WIRE_FORMAT_ID.0,
                fmt_hex(written)
            )
        }
        Err(code) => {
            if fbuf.iter().any(|&b| b != 0) {
                return Err(format!("uuid {id}: encode_framed failed to wipe buffer"));
            }
            format!("err:{}", code.raw_code())
        }
    };

    let sentinel = UUID::from_words(0x1111_2222_3333_7444, 0x9555_6666_7777_8888);
    let mut out = sentinel;
    let codec_dec_str = match decode_framed(&ProtobufUuidCodec, &NoEnvelope, &p.wire, &mut out) {
        Ok(()) => format!("ok:{}:{}", out.msb(), out.lsb()),
        Err(code) => {
            if out != sentinel {
                return Err(format!("uuid {id}: decode_framed mutated out on error"));
            }
            format!("err:{}", code.raw_code())
        }
    };

    let rust_verdict =
        format!("uuid {id} {enc_str} {dec_str} {dec_v7_str} {codec_enc_str} {codec_dec_str}");
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn build_uuid_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let v7 = UUID::from_words(0x0190_e4c3_1a2b_7c3d, 0x8e4f_5a6b_7c8d_9e0f);
    let mut v7_wire = [0u8; MAX_UUID_LEN];
    let v7_len = encode_uuid(&v7, &mut v7_wire)
        .map_err(|e| format!("failed encoding curated v7 uuid: {e:?}"))?;
    let v7_bytes = v7_wire.get(..v7_len).unwrap_or(&[]).to_vec();

    let mut g64_v7 = nested_groups(5, MAX_GROUP_DEPTH);
    g64_v7.extend_from_slice(&v7_bytes);

    let mut g65_v7 = nested_groups(5, MAX_GROUP_DEPTH + 1);
    g65_v7.extend_from_slice(&v7_bytes);

    // Reversed order (lsb then msb) + duplicate msb (last wins)
    let mut rev_dup = Vec::new();
    rev_dup.push(0x11);
    rev_dup.extend_from_slice(&v7.lsb().to_le_bytes());
    rev_dup.push(0x09);
    rev_dup.extend_from_slice(&0xdead_beef_u64.to_le_bytes());
    rev_dup.push(0x09);
    rev_dup.extend_from_slice(&v7.msb().to_le_bytes());

    let curated: Vec<UuidParams> = vec![
        // 0: NIL UUID, empty wire
        UuidParams {
            msb: 0,
            lsb: 0,
            out_cap: 0,
            wire: vec![],
        },
        // 1: Valid v7, exact cap 18, valid wire
        UuidParams {
            msb: v7.msb(),
            lsb: v7.lsb(),
            out_cap: MAX_UUID_LEN,
            wire: v7_bytes.clone(),
        },
        // 2: Valid v7, short cap 17 (OutputTooSmall / RESOURCE_EXHAUSTED)
        UuidParams {
            msb: v7.msb(),
            lsb: v7.lsb(),
            out_cap: MAX_UUID_LEN - 1,
            wire: v7_bytes.clone(),
        },
        // 3: msb-only non-v7, cap 9, lsb-only wire
        UuidParams {
            msb: 0x0000_0000_0000_7000,
            lsb: 0,
            out_cap: 9,
            wire: vec![0x11, 2, 0, 0, 0, 0, 0, 0, 0],
        },
        // 4: lsb-only non-v7, cap 8 (OutputTooSmall), msb-only wire
        UuidParams {
            msb: 0,
            lsb: 0x8000_0000_0000_0001,
            out_cap: 8,
            wire: vec![0x09, 1, 0, 0, 0, 0, 0, 0, 0],
        },
        // 5: v4 UUID (bad version), valid v4 wire
        UuidParams {
            msb: 0x0190_e4c3_1a2b_4c3d,
            lsb: 0x8e4f_5a6b_7c8d_9e0f,
            out_cap: 18,
            wire: {
                let mut b = [0u8; MAX_UUID_LEN];
                let _ = encode_uuid(
                    &UUID::from_words(0x0190_e4c3_1a2b_4c3d, 0x8e4f_5a6b_7c8d_9e0f),
                    &mut b,
                );
                b.to_vec()
            },
        },
        // 6: v7 version with bad variant 0b11
        UuidParams {
            msb: 0x0190_e4c3_1a2b_7c3d,
            lsb: 0xce4f_5a6b_7c8d_9e0f,
            out_cap: 18,
            wire: {
                let mut b = [0u8; MAX_UUID_LEN];
                let _ = encode_uuid(
                    &UUID::from_words(0x0190_e4c3_1a2b_7c3d, 0xce4f_5a6b_7c8d_9e0f),
                    &mut b,
                );
                b.to_vec()
            },
        },
        // 7: Reversed order + duplicate msb
        UuidParams {
            msb: v7.msb(),
            lsb: v7.lsb(),
            out_cap: 20,
            wire: rev_dup,
        },
        // 8: GD-1 exact depth 64 accepted
        UuidParams {
            msb: v7.msb(),
            lsb: v7.lsb(),
            out_cap: 18,
            wire: g64_v7,
        },
        // 9: GD-1 depth 65 refused (GroupDepthExceeded -> RESOURCE_EXHAUSTED=8)
        UuidParams {
            msb: v7.msb(),
            lsb: v7.lsb(),
            out_cap: 18,
            wire: g65_v7,
        },
        // 10: Wrong wire type on field 1 (varint 0x08)
        UuidParams {
            msb: 1,
            lsb: 2,
            out_cap: 18,
            wire: vec![0x08, 0x01],
        },
        // 11: Wrong wire type on field 2 (len-delim 0x12)
        UuidParams {
            msb: 1,
            lsb: 2,
            out_cap: 18,
            wire: vec![0x12, 0x00],
        },
        // 12: Truncated fixed64 (7 bytes)
        UuidParams {
            msb: 1,
            lsb: 2,
            out_cap: 18,
            wire: vec![0x09, 1, 2, 3, 4, 5, 6, 7],
        },
        // 13: Field 0 invalid tag
        UuidParams {
            msb: 1,
            lsb: 2,
            out_cap: 18,
            wire: vec![0x01, 0, 0, 0, 0, 0, 0, 0, 0],
        },
        // 14: Unknown fields (varint, block, fixed32, group) skipped around v7
        UuidParams {
            msb: v7.msb(),
            lsb: v7.lsb(),
            out_cap: 18,
            wire: {
                let mut w = vec![0x18, 0x96, 0x01, 0x22, 0x02, 0xaa, 0xbb, 0x2d, 1, 2, 3, 4];
                w.extend_from_slice(&v7_bytes);
                w.extend_from_slice(&[0x33, 0x3b, 0x3c, 0x34]);
                w
            },
        },
        // 15: Mismatched end-group inside unknown field
        UuidParams {
            msb: v7.msb(),
            lsb: v7.lsb(),
            out_cap: 18,
            wire: vec![0x33, 0x3c],
        },
    ];

    let mut cases = Vec::with_capacity(UUID_VECTORS);
    for (i, p) in curated.iter().enumerate() {
        cases.push(eval_uuid_case(format!("uuid_{i:03}"), p)?);
    }

    while cases.len() < UUID_VECTORS {
        let idx = cases.len();
        let u = rng.pick_any_uuid();
        let out_cap = match rng.range_u64(5) {
            0 => 0,
            1 => 8,
            2 => 9,
            3 => 17,
            _ => 24,
        };
        let wire = match rng.range_u64(5) {
            0 | 1 => {
                let mut buf = [0u8; MAX_UUID_LEN];
                let len = encode_uuid(&u, &mut buf).unwrap_or(0);
                let mut w = buf.get(..len).unwrap_or(&[]).to_vec();
                if rng.next_bool() {
                    let fnum = u32::try_from(rng.range_u64(20).saturating_add(3)).unwrap_or(3);
                    w.extend_from_slice(&rng.pick_random_unknown_field(fnum));
                }
                w
            }
            2 => {
                // Non-minimal valid key tag + fixed64
                let mut w = vec![0x89, 0x00];
                w.extend_from_slice(&u.msb().to_le_bytes());
                w.extend_from_slice(&[0x91, 0x00]);
                w.extend_from_slice(&u.lsb().to_le_bytes());
                w
            }
            3 => {
                // Random garbage / truncated
                let len = rng.range_usize(16).saturating_add(1);
                rng.pick_bytes(len)
            }
            _ => {
                // Valid wire with one random byte mutated
                let mut buf = [0u8; MAX_UUID_LEN];
                let len = encode_uuid(&u, &mut buf).unwrap_or(0);
                let mut w = buf.get(..len).unwrap_or(&[]).to_vec();
                if !w.is_empty() {
                    let pos = rng.range_usize(w.len());
                    if let Some(slot) = w.get_mut(pos) {
                        *slot ^= 0x07;
                    }
                }
                w
            }
        };
        cases.push(eval_uuid_case(
            format!("uuid_{idx:03}"),
            &UuidParams {
                msb: u.msb(),
                lsb: u.lsb(),
                out_cap,
                wire,
            },
        )?);
    }
    Ok(cases)
}

/* -------------------------------------------------------------------------- */
/* Category 3: `status` (100 vectors)                                         */
/* -------------------------------------------------------------------------- */

#[derive(Debug, Clone)]
struct StatusParams {
    code: i32,
    message: Option<String>,
    details: Vec<Vec<u8>>,
    out_cap: usize,
    wire: Vec<u8>,
}

fn eval_status_case(id: String, p: &StatusParams) -> Result<DrtCase, String> {
    let codec = ProtobufStatusCodec::<STATUS_MSG_CAP>;
    if codec.wire_format() != PROTOBUF_WIRE_FORMAT_ID {
        return Err("ProtobufStatusCodec wire_format mismatch".to_owned());
    }

    let mut input = format!("status {id} {} {}", p.code, b_str(p.message.is_some()));
    if let Some(m) = &p.message {
        let _ = write!(input, " {}", fmt_hex(m.as_bytes()));
    }
    let _ = write!(input, " {}", p.details.len());
    for d in &p.details {
        let _ = write!(input, " {}", fmt_hex(d));
    }
    let _ = write!(input, " {} {}", p.out_cap, fmt_hex(&p.wire));

    let detail_refs: Vec<&[u8]> = p.details.iter().map(Vec::as_slice).collect();
    let status = UStatus::with_details(
        UStatusCode::from_raw(p.code),
        p.message.as_deref(),
        &detail_refs,
    );

    let mut enc_buf = vec![0xA5u8; p.out_cap];
    let enc_str = match encode_status(&status, &mut enc_buf) {
        Ok(len) => {
            let written = enc_buf
                .get(..len)
                .ok_or_else(|| "encode_status length out of bounds".to_owned())?;
            if enc_buf
                .get(len..)
                .is_some_and(|t| t.iter().any(|&b| b != 0xA5))
            {
                return Err(format!(
                    "status {id}: encode_status modified trailing bytes"
                ));
            }
            let view = decode_status(written)
                .map_err(|e| format!("status {id}: encode/decode round-trip failed: {e:?}"))?;
            if view.code().raw_code() != p.code
                || view.message() != p.message.as_deref()
                || view.detail_count() != p.details.len()
            {
                return Err(format!("status {id}: round-trip field mismatch"));
            }
            format!("ok:{len}:{}", fmt_hex(written))
        }
        Err(EncodeError::OutputTooSmall) => {
            if enc_buf.iter().any(|&b| b != 0xA5) {
                return Err(format!(
                    "status {id}: encode_status mutated buffer on error"
                ));
            }
            "err:output_too_small".to_owned()
        }
        Err(EncodeError::InvalidDetail { index, reason }) => {
            if enc_buf.iter().any(|&b| b != 0xA5) {
                return Err(format!(
                    "status {id}: encode_status mutated buffer on error"
                ));
            }
            format!("err:invalid_detail:{index}:{}", decode_err_name(reason))
        }
        Err(other) => {
            return Err(format!(
                "status {id}: unexpected encode_status error {other:?}"
            ));
        }
    };

    let dec_str = match decode_status(&p.wire) {
        Ok(view) => {
            let mut dets: Vec<&[u8]> = Vec::with_capacity(view.detail_count());
            let mut iter = view.details();
            if iter.len() != view.detail_count() {
                return Err(format!("status {id}: StatusDetails len mismatch"));
            }
            for item in &mut iter {
                dets.push(item);
            }
            if iter.next().is_some() || dets.len() != view.detail_count() {
                return Err(format!("status {id}: StatusDetails iterator mismatch"));
            }
            // Verify `to_status` with exact slot count.
            let mut slots = vec![&[][..]; view.detail_count()];
            let converted = view
                .to_status(&mut slots)
                .ok_or_else(|| format!("status {id}: to_status failed with exact slots"))?;
            if converted.code() != view.code() || converted.message() != view.message() {
                return Err(format!("status {id}: to_status mismatch"));
            }
            format!(
                "ok:{}:{}:{}:{}",
                view.code().raw_code(),
                fmt_opt_bytes(view.message_bytes()),
                view.detail_count(),
                fmt_bytes_csv(&dets)
            )
        }
        Err(e) => format!("err:{}", decode_err_name(e)),
    };

    let codec_enc_str = match OwnedStatus::<STATUS_MSG_CAP>::with_message(
        UStatusCode::from_raw(p.code),
        p.message.as_deref(),
    ) {
        Err(code) => format!("owned_err:{}", code.raw_code()),
        Ok(owned) => {
            let mut fbuf = vec![0xA5u8; p.out_cap];
            match encode_framed(&codec, &NoEnvelope, &owned, &mut fbuf) {
                Ok(len) => {
                    let written = fbuf
                        .get(..len)
                        .ok_or_else(|| "encode_framed status length out of bounds".to_owned())?;
                    if fbuf.get(len..).is_some_and(|t| t.iter().any(|&b| b != 0)) {
                        return Err(format!("status {id}: encode_framed non-zero tail"));
                    }
                    format!("ok:{len}:{}", fmt_hex(written))
                }
                Err(code) => {
                    if fbuf.iter().any(|&b| b != 0) {
                        return Err(format!("status {id}: encode_framed failed to wipe buffer"));
                    }
                    format!("err:{}", code.raw_code())
                }
            }
        }
    };

    let sentinel = OwnedStatus::<STATUS_MSG_CAP>::with_message(UStatusCode::ABORTED, Some("keep"))
        .map_err(|e| format!("failed to build status sentinel: {e:?}"))?;
    let mut out = sentinel;
    let codec_dec_str = match decode_framed(&codec, &NoEnvelope, &p.wire, &mut out) {
        Ok(()) => format!(
            "ok:{}:{}",
            out.code().raw_code(),
            fmt_opt_bytes(out.message_bytes())
        ),
        Err(code) => {
            if out != sentinel {
                return Err(format!("status {id}: decode_framed mutated out on error"));
            }
            format!("err:{}", code.raw_code())
        }
    };

    let rust_verdict = format!("status {id} {enc_str} {dec_str} {codec_enc_str} {codec_dec_str}");
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn build_status_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let valid_any = b"\x0a\x01x\x12\x02hi".to_vec();
    let bad_utf8_any = b"\x0a\x02\xc0\x80".to_vec();
    let g64_any = nested_groups(5, MAX_GROUP_DEPTH);
    let g65_any = nested_groups(5, MAX_GROUP_DEPTH + 1);

    let mut wire_g64_detail = Vec::new();
    push_block(&mut wire_g64_detail, 0x1A, &g64_any);
    let mut wire_g65_detail = Vec::new();
    push_block(&mut wire_g65_detail, 0x1A, &g65_any);

    let curated: Vec<StatusParams> = vec![
        // 0: Empty OK status, empty wire
        StatusParams {
            code: 0,
            message: None,
            details: vec![],
            out_cap: 0,
            wire: vec![],
        },
        // 1: Present empty message (emits 0x12 0x00)
        StatusParams {
            code: 0,
            message: Some(String::new()),
            details: vec![],
            out_cap: 4,
            wire: vec![0x12, 0x00],
        },
        // 2: NotFound + "gone" + 1 Any detail (decodes via decode_status, codec refuses details -> 8)
        StatusParams {
            code: 5,
            message: Some("gone".to_owned()),
            details: vec![valid_any.clone()],
            out_cap: 32,
            wire: b"\x08\x05\x12\x04gone\x1a\x07\x0a\x01x\x12\x02hi".to_vec(),
        },
        // 3: Negative code -1 (10-byte sign-extended varint)
        StatusParams {
            code: -1,
            message: Some("neg".to_owned()),
            details: vec![],
            out_cap: 24,
            wire: vec![
                0x08, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01, 0x12, 0x03, b'n',
                b'e', b'g',
            ],
        },
        // 4: i32::MIN and i32::MAX wire, short out_cap
        StatusParams {
            code: i32::MIN,
            message: None,
            details: vec![],
            out_cap: 4,
            wire: {
                let mut w = vec![0x08];
                push_i32_varint(&mut w, i32::MAX);
                w
            },
        },
        // 5: 17-byte message (> STATUS_MSG_CAP=16 -> OwnedStatus err:8)
        StatusParams {
            code: 3,
            message: Some("0123456789abcdefg".to_owned()),
            details: vec![],
            out_cap: 32,
            wire: b"\x08\x03\x12\x110123456789abcdefg".to_vec(),
        },
        // 6: Exact 16-byte message (fits STATUS_MSG_CAP=16)
        StatusParams {
            code: 4,
            message: Some("0123456789abcdef".to_owned()),
            details: vec![],
            out_cap: 32,
            wire: b"\x08\x04\x12\x100123456789abcdef".to_vec(),
        },
        // 7: Invalid detail at index 0 (bad UTF-8 in Any type_url)
        StatusParams {
            code: 5,
            message: None,
            details: vec![bad_utf8_any.clone()],
            out_cap: 32,
            wire: b"\x1a\x04\x0a\x02\xc0\x80".to_vec(),
        },
        // 8: Valid detail 0 + invalid detail 1 (truncated Any)
        StatusParams {
            code: 5,
            message: None,
            details: vec![valid_any.clone(), vec![0x0a, 0x05]],
            out_cap: 32,
            wire: b"\x1a\x03\x0a\x01x\x1a\x02\x0a\x05".to_vec(),
        },
        // 9: Valid GD-1 depth-64 detail accepted
        StatusParams {
            code: 2,
            message: Some("d64".to_owned()),
            details: vec![g64_any],
            out_cap: 256,
            wire: wire_g64_detail,
        },
        // 10: GD-1 depth-65 detail rejected on both encode (invalid_detail:0:depth_exceeded) and decode (depth_exceeded)
        StatusParams {
            code: 2,
            message: None,
            details: vec![g65_any],
            out_cap: 256,
            wire: wire_g65_detail,
        },
        // 11: Out-of-range code 2^31
        StatusParams {
            code: 0,
            message: None,
            details: vec![],
            out_cap: 8,
            wire: vec![0x08, 0x80, 0x80, 0x80, 0x80, 0x08],
        },
        // 12: Out-of-range code 2^64 - 2^31 - 1
        StatusParams {
            code: 0,
            message: None,
            details: vec![],
            out_cap: 8,
            wire: {
                let mut w = vec![0x08];
                push_varint(&mut w, 0xffff_ffff_7fff_ffff);
                w
            },
        },
        // 13: Invalid UTF-8 in message (overlong C0 80)
        StatusParams {
            code: 1,
            message: None,
            details: vec![],
            out_cap: 8,
            wire: vec![0x12, 0x02, 0xc0, 0x80],
        },
        // 14: Invalid UTF-8 in message (UTF-16 surrogate ED A0 80) overwritten by valid "ok" -> still rejected!
        StatusParams {
            code: 1,
            message: None,
            details: vec![],
            out_cap: 8,
            wire: vec![0x12, 0x03, 0xed, 0xa0, 0x80, 0x12, 0x02, b'o', b'k'],
        },
        // 15: Invalid UTF-8 > U+10FFFF (F4 90 80 80)
        StatusParams {
            code: 1,
            message: None,
            details: vec![],
            out_cap: 8,
            wire: vec![0x12, 0x04, 0xf4, 0x90, 0x80, 0x80],
        },
        // 16: Lone continuation byte 0x80 in message
        StatusParams {
            code: 1,
            message: None,
            details: vec![],
            out_cap: 8,
            wire: vec![0x12, 0x01, 0x80],
        },
        // 17: Top-level GD-1 depth 64 accepted
        StatusParams {
            code: 7,
            message: Some("café".to_owned()),
            details: vec![],
            out_cap: 32,
            wire: {
                let mut w = nested_groups(5, MAX_GROUP_DEPTH);
                w.extend_from_slice(&[0x08, 0x07]);
                w
            },
        },
        // 18: Top-level GD-1 depth 65 rejected
        StatusParams {
            code: 7,
            message: None,
            details: vec![],
            out_cap: 16,
            wire: nested_groups(5, MAX_GROUP_DEPTH + 1),
        },
        // 19: Wrong wire types on field 1/2/3 & multiple repeated codes/messages (last wins)
        StatusParams {
            code: 42,
            message: Some("last".to_owned()),
            details: vec![vec![], valid_any],
            out_cap: 64,
            wire: b"\x08\x01\x12\x05first\x08\x2a\x12\x04last\x1a\x00".to_vec(),
        },
    ];

    let mut cases = Vec::with_capacity(STATUS_VECTORS);
    for (i, p) in curated.iter().enumerate() {
        cases.push(eval_status_case(format!("status_{i:03}"), p)?);
    }

    while cases.len() < STATUS_VECTORS {
        let idx = cases.len();
        let code = match rng.range_u64(6) {
            0 => 0,
            1 => i32::try_from(rng.range_u64(17)).unwrap_or(0),
            2 => -1,
            3 => i32::MIN,
            4 => i32::MAX,
            _ => rng.next_i32(),
        };
        let message = match rng.range_u64(4) {
            0 => None,
            1 => Some(String::new()),
            _ => Some(rng.pick_utf8_string(24)),
        };
        let ndets = rng.range_usize(3);
        let mut details = Vec::with_capacity(ndets);
        for _ in 0..ndets {
            if rng.range_u64(6) == 0 {
                details.push(vec![0x0a, 0x01, 0xff]);
            } else {
                details.push(rng.pick_valid_any());
            }
        }
        let out_cap = match rng.range_u64(5) {
            0 => 0,
            1 => 3,
            2 => 10,
            _ => 96,
        };
        let wire = match rng.range_u64(5) {
            0 | 1 => {
                // Encode a valid status (with valid details) + optional unknown field
                let clean_dets: Vec<Vec<u8>> = (0..rng.range_usize(3))
                    .map(|_| rng.pick_valid_any())
                    .collect();
                let drefs: Vec<&[u8]> = clean_dets.iter().map(Vec::as_slice).collect();
                let st =
                    UStatus::with_details(UStatusCode::from_raw(code), message.as_deref(), &drefs);
                let mut buf = [0u8; 256];
                let len = encode_status(&st, &mut buf).unwrap_or(0);
                let mut w = buf.get(..len).unwrap_or(&[]).to_vec();
                if rng.next_bool() {
                    let f = u32::try_from(rng.range_u64(20).saturating_add(4)).unwrap_or(4);
                    w.extend_from_slice(&rng.pick_random_unknown_field(f));
                }
                w
            }
            2 => {
                // Out-of-range code varint
                let mut w = vec![0x08];
                let bad = 0x8000_0000_u64.wrapping_add(rng.range_u64(0x1000_0000));
                push_varint(&mut w, bad);
                w
            }
            3 => {
                // Invalid UTF-8 in message or detail
                if rng.next_bool() {
                    vec![0x12, 0x02, 0xff, 0xfe]
                } else {
                    vec![0x1a, 0x03, 0x0a, 0x01, 0x80]
                }
            }
            _ => {
                let len = rng.range_usize(18);
                rng.pick_bytes(len)
            }
        };
        cases.push(eval_status_case(
            format!("status_{idx:03}"),
            &StatusParams {
                code,
                message,
                details,
                out_cap,
                wire,
            },
        )?);
    }
    Ok(cases)
}

/* -------------------------------------------------------------------------- */
/* Category 4: `uuri_current` (100 vectors)                                   */
/* -------------------------------------------------------------------------- */

#[derive(Debug, Clone)]
struct UUriParams {
    uri: UUri,
    out_cap: usize,
    wire: Vec<u8>,
}

fn eval_uuri_current_case(id: String, p: &UUriParams) -> Result<DrtCase, String> {
    let codec = ProtobufUUriCodec::CURRENT;
    if codec.wire_format() != PROTOBUF_WIRE_FORMAT_ID
        || codec.descriptor() != UriDescriptor::Current
    {
        return Err("ProtobufUUriCodec::CURRENT metadata mismatch".to_owned());
    }
    let mut input = format!("uuri_current {id}");
    append_uuri_tokens(&mut input, &p.uri);
    let _ = write!(input, " {} {}", p.out_cap, fmt_hex(&p.wire));

    let mut enc_buf = vec![0xA5u8; p.out_cap];
    let enc_str = match encode_uuri(&p.uri, &mut enc_buf) {
        Ok(len) => {
            let written = enc_buf
                .get(..len)
                .ok_or_else(|| "encode_uuri length out of bounds".to_owned())?;
            if enc_buf
                .get(len..)
                .is_some_and(|t| t.iter().any(|&b| b != 0xA5))
            {
                return Err(format!("uuri_current {id}: encode_uuri modified tail"));
            }
            if decode_uuri(UriDescriptor::Current, written) != Ok(p.uri.clone()) {
                return Err(format!(
                    "uuri_current {id}: encode/decode round-trip failed"
                ));
            }
            format!("ok:{len}:{}", fmt_hex(written))
        }
        Err(EncodeError::OutputTooSmall) => {
            if enc_buf.iter().any(|&b| b != 0xA5) {
                return Err(format!("uuri_current {id}: encode_uuri mutated buffer"));
            }
            "err:output_too_small".to_owned()
        }
        Err(other) => {
            return Err(format!(
                "uuri_current {id}: unexpected encode error {other:?}"
            ));
        }
    };

    let dec_str = match decode_uuri(UriDescriptor::Current, &p.wire) {
        Ok(u) => format!("ok:{}", fmt_uuri(&u)),
        Err(e) => format!("err:{}", decode_err_name(e)),
    };

    let mut fbuf = vec![0xA5u8; p.out_cap];
    let codec_enc_str = match encode_framed(&codec, &NoEnvelope, &p.uri, &mut fbuf) {
        Ok(len) => {
            let written = fbuf
                .get(..len)
                .ok_or_else(|| "encode_framed uuri length out of bounds".to_owned())?;
            if fbuf.get(len..).is_some_and(|t| t.iter().any(|&b| b != 0)) {
                return Err(format!("uuri_current {id}: encode_framed non-zero tail"));
            }
            format!("ok:{len}:{}", fmt_hex(written))
        }
        Err(code) => {
            if fbuf.iter().any(|&b| b != 0) {
                return Err(format!("uuri_current {id}: encode_framed failed to wipe"));
            }
            format!("err:{}", code.raw_code())
        }
    };

    let sentinel = make_uuri(b"keep", 7, 8, 9, 10);
    let mut out = sentinel.clone();
    let codec_dec_str = match decode_framed(&codec, &NoEnvelope, &p.wire, &mut out) {
        Ok(()) => format!("ok:{}", fmt_uuri(&out)),
        Err(code) => {
            if out != sentinel {
                return Err(format!("uuri_current {id}: decode_framed mutated out"));
            }
            format!("err:{}", code.raw_code())
        }
    };

    let rust_verdict =
        format!("uuri_current {id} {enc_str} {dec_str} {codec_enc_str} {codec_dec_str}");
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn build_uuri_current_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    // Verify descriptor limit tables match spec constants.
    if !UriDescriptor::Current.is_known_numeric_field(2)
        || !UriDescriptor::Current.is_known_numeric_field(5)
        || UriDescriptor::Current.is_known_numeric_field(6)
        || UriDescriptor::Current.numeric_limit(2) != 65_536
        || UriDescriptor::Current.numeric_limit(4) != 256
    {
        return Err("UriDescriptor::Current limit table mismatch".to_owned());
    }

    let max_auth = [b'a'; MAX_AUTHORITY_LEN];
    let max_uri = make_uuri(&max_auth, u16::MAX, u16::MAX, u8::MAX, u16::MAX);
    let mut ok128_wire = vec![0x0A, 0x80, 0x01];
    ok128_wire.extend_from_slice(&max_auth);
    let mut long129_wire = vec![0x0A, 0x81, 0x01];
    long129_wire.extend(std::iter::repeat_n(b'b', MAX_AUTHORITY_LEN + 1));
    let mut long129_overwritten = long129_wire.clone();
    long129_overwritten.extend_from_slice(&[0x0A, 0x03, b'v', b'c', b'u']);

    let curated: Vec<UUriParams> = vec![
        // 0: All-zero UUri, empty wire
        UUriParams {
            uri: make_uuri(b"", 0, 0, 0, 0),
            out_cap: 0,
            wire: vec![],
        },
        // 1: Max-length 146 B UUri, exact cap 146
        UUriParams {
            uri: max_uri.clone(),
            out_cap: MAX_UURI_LEN,
            wire: ok128_wire,
        },
        // 2: Max-length 146 B UUri, short cap 145 (OutputTooSmall)
        UUriParams {
            uri: max_uri,
            out_cap: MAX_UURI_LEN - 1,
            wire: long129_wire,
        },
        // 3: 129-byte authority overwritten by short valid "vcu" -> accepted!
        UUriParams {
            uri: UUri::any(),
            out_cap: 32,
            wire: long129_overwritten,
        },
        // 4: Ambiguous bytes under Current vs PackedAdapter
        UUriParams {
            uri: make_uuri(b"vcu-1", 0x10a, 2, 1, 0x8001),
            out_cap: 32,
            wire: vec![0x0A, 0x00, 0x10, 0x01, 0x18, 0x01, 0x20, 0x01],
        },
        // 5: Max valid scalars under Current (65535, 65535, 255, 65535)
        UUriParams {
            uri: make_uuri("café.ecu".as_bytes(), 1, 0, 255, 0),
            out_cap: 32,
            wire: vec![
                0x10, 0xff, 0xff, 0x03, 0x18, 0xff, 0xff, 0x03, 0x20, 0xff, 0x01, 0x28, 0xff, 0xff,
                0x03,
            ],
        },
        // 6: Field 2 = 65536 overwritten by 1 -> OutOfRange
        UUriParams {
            uri: make_uuri(b"", 1, 1, 1, 0),
            out_cap: 16,
            wire: vec![0x10, 0x80, 0x80, 0x04, 0x10, 0x01],
        },
        // 7: Field 3 = 65536 overwritten by 1 -> OutOfRange
        UUriParams {
            uri: make_uuri(b"", 1, 1, 1, 0),
            out_cap: 16,
            wire: vec![0x18, 0x80, 0x80, 0x04, 0x18, 0x01],
        },
        // 8: Field 4 = 256 overwritten by 1 -> OutOfRange
        UUriParams {
            uri: make_uuri(b"", 1, 1, 1, 0),
            out_cap: 16,
            wire: vec![0x20, 0x80, 0x02, 0x20, 0x01],
        },
        // 9: Field 5 = 65536 overwritten by 1 -> OutOfRange
        UUriParams {
            uri: make_uuri(b"", 1, 1, 1, 0),
            out_cap: 16,
            wire: vec![0x28, 0x80, 0x80, 0x04, 0x28, 0x01],
        },
        // 10: Field 2 = 2^32 -> OutOfRange
        UUriParams {
            uri: make_uuri(b"", 1, 1, 1, 0),
            out_cap: 16,
            wire: vec![0x10, 0x80, 0x80, 0x80, 0x80, 0x10],
        },
        // 11: Non-minimal 2-byte varint [0x81, 0x00] accepted
        UUriParams {
            uri: make_uuri(b"[2001:db8::1]", 0, 1, 0, 0xffff),
            out_cap: 32,
            wire: vec![0x10, 0x81, 0x00],
        },
        // 12: 6-byte overlong varint -> Malformed
        UUriParams {
            uri: make_uuri(b"", 1, 0, 0, 0),
            out_cap: 16,
            wire: vec![0x10, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00],
        },
        // 13: Invalid UTF-8 authority (overlong C0 80) overwritten by valid -> Malformed
        UUriParams {
            uri: make_uuri(b"", 1, 0, 0, 0),
            out_cap: 16,
            wire: vec![0x0A, 0x02, 0xc0, 0x80, 0x0A, 0x02, b'o', b'k'],
        },
        // 14: Invalid UTF-8 surrogate ED A0 80 -> Malformed
        UUriParams {
            uri: make_uuri(b"", 1, 0, 0, 0),
            out_cap: 16,
            wire: vec![0x0A, 0x03, 0xed, 0xa0, 0x80],
        },
        // 15: GD-1 depth 64 accepted
        UUriParams {
            uri: make_uuri(b"", 7, 3, 0, 0),
            out_cap: 16,
            wire: {
                let mut w = nested_groups(6, MAX_GROUP_DEPTH);
                w.extend_from_slice(&[0x10, 0x07, 0x18, 0x03]);
                w
            },
        },
        // 16: GD-1 depth 65 rejected
        UUriParams {
            uri: make_uuri(b"", 7, 3, 0, 0),
            out_cap: 16,
            wire: nested_groups(6, MAX_GROUP_DEPTH + 1),
        },
        // 17: Wrong wire type on field 5 (len-delim) -> Malformed
        UUriParams {
            uri: make_uuri(b"", 1, 1, 1, 1),
            out_cap: 16,
            wire: vec![0x2A, 0x00],
        },
    ];

    let mut cases = Vec::with_capacity(UURI_CURRENT_VECTORS);
    for (i, p) in curated.iter().enumerate() {
        cases.push(eval_uuri_current_case(format!("uuri_cur_{i:03}"), p)?);
    }

    while cases.len() < UURI_CURRENT_VECTORS {
        let idx = cases.len();
        let u = rng.pick_uuri(32);
        let out_cap = match rng.range_u64(4) {
            0 => 0,
            1 => 4,
            2 => 16,
            _ => MAX_UURI_LEN,
        };
        let wire = match rng.range_u64(5) {
            0 | 1 => {
                let mut buf = [0u8; MAX_UURI_LEN];
                let len = encode_uuri(&u, &mut buf).unwrap_or(0);
                let mut w = buf.get(..len).unwrap_or(&[]).to_vec();
                if rng.next_bool() {
                    let f = u32::try_from(rng.range_u64(20).saturating_add(6)).unwrap_or(6);
                    w.extend_from_slice(&rng.pick_random_unknown_field(f));
                }
                w
            }
            2 => {
                // Overwidth scalar on field 2, 3, 4, or 5
                let (key, val): (u8, u64) = match rng.range_u64(4) {
                    0 => (0x10, 65_536 + rng.range_u64(1000)),
                    1 => (0x18, 65_536 + rng.range_u64(1000)),
                    2 => (0x20, 256 + rng.range_u64(1000)),
                    _ => (0x28, 65_536 + rng.range_u64(1000)),
                };
                let mut w = vec![key];
                push_varint(&mut w, val);
                w
            }
            3 => {
                // Random garbage
                let len = rng.range_usize(16);
                rng.pick_bytes(len)
            }
            _ => {
                // Valid wire with unknown field prepended
                let f = u32::try_from(rng.range_u64(10).saturating_add(6)).unwrap_or(6);
                let mut w = rng.pick_random_unknown_field(f);
                let mut buf = [0u8; MAX_UURI_LEN];
                let len = encode_uuri(&u, &mut buf).unwrap_or(0);
                w.extend_from_slice(buf.get(..len).unwrap_or(&[]));
                w
            }
        };
        cases.push(eval_uuri_current_case(
            format!("uuri_cur_{idx:03}"),
            &UUriParams {
                uri: u,
                out_cap,
                wire,
            },
        )?);
    }
    Ok(cases)
}

/* -------------------------------------------------------------------------- */
/* Category 5: `uuri_packed_adapter` (100 vectors)                            */
/* -------------------------------------------------------------------------- */

fn eval_uuri_packed_case(id: String, p: &UUriParams) -> Result<DrtCase, String> {
    let codec = ProtobufUUriCodec::PACKED_ADAPTER;
    if codec.wire_format() != PROTOBUF_WIRE_FORMAT_ID
        || codec.descriptor() != UriDescriptor::PackedAdapter
    {
        return Err("ProtobufUUriCodec::PACKED_ADAPTER metadata mismatch".to_owned());
    }
    let mut input = format!("uuri_packed_adapter {id}");
    append_uuri_tokens(&mut input, &p.uri);
    let _ = write!(input, " {} {}", p.out_cap, fmt_hex(&p.wire));

    let dec_str = match decode_uuri(UriDescriptor::PackedAdapter, &p.wire) {
        Ok(u) => format!("ok:{}", fmt_uuri(&u)),
        Err(e) => format!("err:{}", decode_err_name(e)),
    };

    let mut fbuf = vec![0xA5u8; p.out_cap];
    let codec_enc_str = match encode_framed(&codec, &NoEnvelope, &p.uri, &mut fbuf) {
        Ok(len) => format!("ok:{len}"),
        Err(code) => {
            if fbuf.iter().any(|&b| b != 0) {
                return Err(format!("uuri_packed {id}: encode_framed failed to wipe"));
            }
            format!("err:{}", code.raw_code())
        }
    };

    let sentinel = make_uuri(b"keep", 7, 8, 9, 10);
    let mut out = sentinel.clone();
    let codec_dec_str = match decode_framed(&codec, &NoEnvelope, &p.wire, &mut out) {
        Ok(()) => format!("ok:{}", fmt_uuri(&out)),
        Err(code) => {
            if out != sentinel {
                return Err(format!("uuri_packed {id}: decode_framed mutated out"));
            }
            format!("err:{}", code.raw_code())
        }
    };

    let rust_verdict =
        format!("uuri_packed_adapter {id} {dec_str} {codec_enc_str} {codec_dec_str}");
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn build_uuri_packed_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    if !UriDescriptor::PackedAdapter.is_known_numeric_field(2)
        || !UriDescriptor::PackedAdapter.is_known_numeric_field(4)
        || UriDescriptor::PackedAdapter.is_known_numeric_field(5)
        || UriDescriptor::PackedAdapter.numeric_limit(2) != (1u64 << 32)
        || UriDescriptor::PackedAdapter.numeric_limit(3) != 256
        || UriDescriptor::PackedAdapter.numeric_limit(4) != 65_536
        || UriDescriptor::PackedAdapter.numeric_limit(5) != 0
    {
        return Err("UriDescriptor::PackedAdapter limit table mismatch".to_owned());
    }

    let sample = make_uuri(b"vcu", 1, 1, 1, 0);
    let sealed = vec![0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x20, 0x00];

    let mut auth128 = vec![0x0A, 0x80, 0x01];
    auth128.extend(std::iter::repeat_n(b'a', MAX_AUTHORITY_LEN));
    auth128.extend_from_slice(&[0x10, 0x01, 0x18, 0x01, 0x20, 0x01]);

    let mut auth129_complete = vec![0x0A, 0x81, 0x01];
    auth129_complete.extend(std::iter::repeat_n(b'a', MAX_AUTHORITY_LEN + 1));
    auth129_complete.extend_from_slice(&[0x10, 0x01, 0x18, 0x01, 0x20, 0x01]);

    let mut auth129_missing4 = vec![0x0A, 0x81, 0x01];
    auth129_missing4.extend(std::iter::repeat_n(b'a', MAX_AUTHORITY_LEN + 1));
    auth129_missing4.extend_from_slice(&[0x10, 0x01, 0x18, 0x01]);

    let mut auth129_overwritten = auth129_complete.clone();
    auth129_overwritten.extend_from_slice(&[0x0A, 0x02, b'o', b'k']);

    let mut g64_field5 = sealed.clone();
    g64_field5.extend_from_slice(&nested_groups(5, MAX_GROUP_DEPTH));

    let mut g65_field5 = sealed.clone();
    g65_field5.extend_from_slice(&nested_groups(5, MAX_GROUP_DEPTH + 1));

    let curated: Vec<UUriParams> = vec![
        // 0: Stage-5 sealed vector
        UUriParams {
            uri: sample.clone(),
            out_cap: 32,
            wire: sealed.clone(),
        },
        // 1: Ambiguous bytes decoded under PackedAdapter (instance=0!)
        UUriParams {
            uri: sample.clone(),
            out_cap: 16,
            wire: vec![0x0A, 0x00, 0x10, 0x01, 0x18, 0x01, 0x20, 0x01],
        },
        // 2: Empty wire -> Malformed
        UUriParams {
            uri: sample.clone(),
            out_cap: 0,
            wire: vec![],
        },
        // 3: Missing required field 1 (authority) -> Malformed
        UUriParams {
            uri: sample.clone(),
            out_cap: 16,
            wire: vec![0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x20, 0x00],
        },
        // 4: Missing required field 2 (packed ue_id) -> Malformed
        UUriParams {
            uri: sample.clone(),
            out_cap: 16,
            wire: vec![0x0A, 0x00, 0x18, 0x01, 0x20, 0x00],
        },
        // 5: Missing required field 3 (major) -> Malformed
        UUriParams {
            uri: sample.clone(),
            out_cap: 16,
            wire: vec![0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x20, 0x00],
        },
        // 6: Missing required field 4 (resource) even with field 5 present -> Malformed
        UUriParams {
            uri: sample.clone(),
            out_cap: 16,
            wire: vec![0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x28, 0x00],
        },
        // 7: Max valid packed bounds (2^32-1, 255, 65535) + unknown field 5 (u64::MAX + block)
        UUriParams {
            uri: sample.clone(),
            out_cap: 16,
            wire: vec![
                0x0A, 0x03, b'e', b'c', b'u', 0x10, 0xff, 0xff, 0xff, 0xff, 0x0f, 0x18, 0xff, 0x01,
                0x20, 0xff, 0xff, 0x03, 0x28, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                0x01, 0x2A, 0x02, b'h', b'i',
            ],
        },
        // 8: Field 2 = 2^32 overwritten by 1 -> OutOfRange
        UUriParams {
            uri: sample.clone(),
            out_cap: 16,
            wire: vec![
                0x0A, 0x00, 0x10, 0x80, 0x80, 0x80, 0x80, 0x10, 0x10, 0x01, 0x18, 0x01, 0x20, 0x01,
            ],
        },
        // 9: Field 3 = 256 overwritten by 1 -> OutOfRange
        UUriParams {
            uri: sample.clone(),
            out_cap: 16,
            wire: vec![
                0x0A, 0x00, 0x10, 0x01, 0x18, 0x80, 0x02, 0x18, 0x01, 0x20, 0x01,
            ],
        },
        // 10: Field 4 = 65536 overwritten by 1 -> OutOfRange
        UUriParams {
            uri: sample.clone(),
            out_cap: 16,
            wire: vec![
                0x0A, 0x00, 0x10, 0x01, 0x18, 0x01, 0x20, 0x80, 0x80, 0x04, 0x20, 0x01,
            ],
        },
        // 11: 6-byte overlong varint on field 2 -> Malformed
        UUriParams {
            uri: sample.clone(),
            out_cap: 16,
            wire: vec![
                0x0A, 0x00, 0x10, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00, 0x18, 0x00, 0x20, 0x00,
            ],
        },
        // 12: 128-byte authority accepted
        UUriParams {
            uri: sample.clone(),
            out_cap: 16,
            wire: auth128,
        },
        // 13: 129-byte authority with all 4 fields -> AuthorityTooLong
        UUriParams {
            uri: sample.clone(),
            out_cap: 16,
            wire: auth129_complete,
        },
        // 14: 129-byte authority with missing field 4 -> Malformed (presence before capacity)
        UUriParams {
            uri: sample.clone(),
            out_cap: 16,
            wire: auth129_missing4,
        },
        // 15: 129-byte authority overwritten by "ok" -> accepted
        UUriParams {
            uri: sample.clone(),
            out_cap: 16,
            wire: auth129_overwritten,
        },
        // 16: Invalid UTF-8 authority -> Malformed
        UUriParams {
            uri: sample.clone(),
            out_cap: 16,
            wire: vec![0x0A, 0x02, 0xc0, 0x80, 0x10, 0x01, 0x18, 0x01, 0x20, 0x01],
        },
        // 17: GD-1 depth 64 inside unknown field 5 accepted
        UUriParams {
            uri: sample.clone(),
            out_cap: 16,
            wire: g64_field5,
        },
        // 18: GD-1 depth 65 inside unknown field 5 refused (GroupDepthExceeded)
        UUriParams {
            uri: sample,
            out_cap: 16,
            wire: g65_field5,
        },
    ];

    let mut cases = Vec::with_capacity(UURI_PACKED_VECTORS);
    for (i, p) in curated.iter().enumerate() {
        cases.push(eval_uuri_packed_case(format!("uuri_pack_{i:03}"), p)?);
    }

    while cases.len() < UURI_PACKED_VECTORS {
        let idx = cases.len();
        let u = rng.pick_uuri(32);
        let out_cap = match rng.range_u64(3) {
            0 => 0,
            1 => 8,
            _ => 32,
        };
        let wire = match rng.range_u64(6) {
            0 | 1 => {
                let mut w = encode_stage5_uuri(&u);
                if rng.next_bool() {
                    // Field 5 or higher is unknown under PackedAdapter!
                    let f = u32::try_from(rng.range_u64(15).saturating_add(5)).unwrap_or(5);
                    w.extend_from_slice(&rng.pick_random_unknown_field(f));
                }
                w
            }
            2 => {
                // Reversed order Stage-5 + duplicate field
                let mut w = Vec::new();
                w.push(0x20);
                push_varint(&mut w, u64::from(u.resource_id()));
                w.push(0x18);
                push_varint(&mut w, u64::from(u.uentity_major_version()));
                w.push(0x10);
                let packed =
                    u32::from(u.uentity_type_id()) | (u32::from(u.uentity_instance_id()) << 16);
                push_varint(&mut w, u64::from(packed));
                push_block(&mut w, 0x0A, u.authority_bytes());
                w
            }
            3 => {
                // Drop one required field
                let skip_idx = rng.range_u64(4);
                let mut w = Vec::new();
                if skip_idx != 0 {
                    push_block(&mut w, 0x0A, u.authority_bytes());
                }
                if skip_idx != 1 {
                    w.push(0x10);
                    push_varint(&mut w, 0x0001_0001);
                }
                if skip_idx != 2 {
                    w.push(0x18);
                    push_varint(&mut w, 1);
                }
                if skip_idx != 3 {
                    w.push(0x20);
                    push_varint(&mut w, 0);
                }
                w
            }
            4 => {
                // Overwidth scalar on field 2, 3, or 4
                let mut w = vec![0x0A, 0x00];
                match rng.range_u64(3) {
                    0 => {
                        w.push(0x10);
                        push_varint(&mut w, (1u64 << 32) + rng.range_u64(100));
                        w.extend_from_slice(&[0x18, 0x01, 0x20, 0x01]);
                    }
                    1 => {
                        w.extend_from_slice(&[0x10, 0x01, 0x18]);
                        push_varint(&mut w, 256 + rng.range_u64(100));
                        w.extend_from_slice(&[0x20, 0x01]);
                    }
                    _ => {
                        w.extend_from_slice(&[0x10, 0x01, 0x18, 0x01, 0x20]);
                        push_varint(&mut w, 65_536 + rng.range_u64(100));
                    }
                }
                w
            }
            _ => {
                let len = rng.range_usize(18);
                rng.pick_bytes(len)
            }
        };
        cases.push(eval_uuri_packed_case(
            format!("uuri_pack_{idx:03}"),
            &UUriParams {
                uri: u,
                out_cap,
                wire,
            },
        )?);
    }
    Ok(cases)
}

/* -------------------------------------------------------------------------- */
/* Category 6: `uattributes` (100 vectors)                                    */
/* -------------------------------------------------------------------------- */

#[derive(Debug, Clone)]
struct AttrSpec {
    id: Option<UUID>,
    kind: i32,
    source: Option<UUri>,
    sink: Option<UUri>,
    priority: i32,
    ttl: u32,
    permission_level: Option<u32>,
    commstatus: Option<i32>,
    request_id: Option<UUID>,
    token: Option<Vec<u8>>,
    traceparent: Option<Vec<u8>>,
    encoding: Option<u16>,
}

impl AttrSpec {
    fn empty() -> Self {
        Self {
            id: None,
            kind: 0,
            source: None,
            sink: None,
            priority: 0,
            ttl: 0,
            permission_level: None,
            commstatus: None,
            request_id: None,
            token: None,
            traceparent: None,
            encoding: None,
        }
    }

    fn as_ref(&self) -> Result<UAttributesRef<'_>, String> {
        let kind = UMessageType::from_i32(self.kind)
            .map_err(|_| format!("AttrSpec.kind must be in 0..=4, got {}", self.kind))?;
        let mut r = UAttributesRef::empty();
        r.id = self.id;
        r.kind = kind;
        r.source = self.source.as_ref();
        r.sink = self.sink.as_ref();
        r.priority = self.priority;
        r.ttl = self.ttl;
        r.permission_level = self.permission_level;
        r.commstatus = self.commstatus.map(UStatusCode::from_raw);
        r.request_id = self.request_id;
        r.token = self.token.as_deref();
        r.traceparent = self.traceparent.as_deref();
        r.encoding = self.encoding.map(EncodingId);
        Ok(r)
    }

    fn append_tokens(&self, buf: &mut String) {
        match self.id {
            None => buf.push_str(" 0"),
            Some(u) => {
                let _ = write!(buf, " 1 {} {}", u.msb(), u.lsb());
            }
        }
        let _ = write!(buf, " {}", self.kind);
        match &self.source {
            None => buf.push_str(" 0"),
            Some(u) => {
                buf.push_str(" 1");
                append_uuri_tokens(buf, u);
            }
        }
        match &self.sink {
            None => buf.push_str(" 0"),
            Some(u) => {
                buf.push_str(" 1");
                append_uuri_tokens(buf, u);
            }
        }
        let _ = write!(buf, " {} {}", self.priority, self.ttl);
        match self.permission_level {
            None => buf.push_str(" 0"),
            Some(v) => {
                let _ = write!(buf, " 1 {v}");
            }
        }
        match self.commstatus {
            None => buf.push_str(" 0"),
            Some(v) => {
                let _ = write!(buf, " 1 {v}");
            }
        }
        match self.request_id {
            None => buf.push_str(" 0"),
            Some(u) => {
                let _ = write!(buf, " 1 {} {}", u.msb(), u.lsb());
            }
        }
        match &self.token {
            None => buf.push_str(" 0"),
            Some(bs) => {
                let _ = write!(buf, " 1 {}", fmt_hex(bs));
            }
        }
        match &self.traceparent {
            None => buf.push_str(" 0"),
            Some(bs) => {
                let _ = write!(buf, " 1 {}", fmt_hex(bs));
            }
        }
        match self.encoding {
            None => buf.push_str(" 0"),
            Some(v) => {
                let _ = write!(buf, " 1 {v}");
            }
        }
    }
}

#[derive(Debug, Clone)]
struct AttrParams {
    desc: UriDescriptor,
    attr: AttrSpec,
    out_cap: usize,
    wire: Vec<u8>,
}

fn desc_code(d: UriDescriptor) -> u8 {
    match d {
        UriDescriptor::Current => 0,
        UriDescriptor::PackedAdapter => 1,
    }
}

fn eval_uattributes_case(id: String, p: &AttrParams) -> Result<DrtCase, String> {
    let codec = ProtobufAttributesCodec::<ATTR_TOKEN_CAP, ATTR_TRACE_CAP>::new(p.desc);
    if codec.wire_format() != PROTOBUF_WIRE_FORMAT_ID || codec.descriptor() != p.desc {
        return Err("ProtobufAttributesCodec metadata mismatch".to_owned());
    }

    let mut input = format!("uattributes {id} {}", desc_code(p.desc));
    p.attr.append_tokens(&mut input);
    let _ = write!(input, " {} {}", p.out_cap, fmt_hex(&p.wire));

    let view = p.attr.as_ref()?;
    let mut enc_buf = vec![0xA5u8; p.out_cap];
    let enc_str = match encode_uattributes(&view, &mut enc_buf) {
        Ok(len) => {
            let written = enc_buf
                .get(..len)
                .ok_or_else(|| "encode_uattributes len out of bounds".to_owned())?;
            if enc_buf
                .get(len..)
                .is_some_and(|t| t.iter().any(|&b| b != 0xA5))
            {
                return Err(format!(
                    "uattributes {id}: encode_uattributes modified tail"
                ));
            }
            let dec = decode_uattributes(UriDescriptor::Current, written)
                .map_err(|e| format!("uattributes {id}: encode/decode round-trip failed: {e:?}"))?;
            if dec.as_attributes_ref() != Ok(view.clone()) {
                return Err(format!("uattributes {id}: round-trip mismatch"));
            }
            format!("ok:{len}:{}", fmt_hex(written))
        }
        Err(EncodeError::InvalidUtf8) => {
            if enc_buf.iter().any(|&b| b != 0xA5) {
                return Err(format!("uattributes {id}: mutated buffer on InvalidUtf8"));
            }
            "err:invalid_utf8".to_owned()
        }
        Err(EncodeError::OutputTooSmall) => {
            if enc_buf.iter().any(|&b| b != 0xA5) {
                return Err(format!(
                    "uattributes {id}: mutated buffer on OutputTooSmall"
                ));
            }
            "err:output_too_small".to_owned()
        }
        Err(other) => {
            return Err(format!(
                "uattributes {id}: unexpected encode error {other:?}"
            ));
        }
    };

    let dec_str = match decode_uattributes(p.desc, &p.wire) {
        Ok(da) => format!("ok:{}", fmt_decoded_attrs(&da)),
        Err(e) => format!("err:{}", decode_err_name(e)),
    };

    let mut owned = UAttributes::<ATTR_TOKEN_CAP, ATTR_TRACE_CAP>::EMPTY;
    let codec_enc_str = match owned.copy_from_raw_ref(&view) {
        Err(err) => format!("copy_err:{}", err.to_status_code().raw_code()),
        Ok(()) => {
            let mut fbuf = vec![0xA5u8; p.out_cap];
            match encode_framed(&codec, &NoEnvelope, &owned, &mut fbuf) {
                Ok(len) => {
                    let written = fbuf
                        .get(..len)
                        .ok_or_else(|| "encode_framed attrs len out of bounds".to_owned())?;
                    if fbuf.get(len..).is_some_and(|t| t.iter().any(|&b| b != 0)) {
                        return Err(format!("uattributes {id}: encode_framed non-zero tail"));
                    }
                    format!("ok:{len}:{}", fmt_hex(written))
                }
                Err(code) => {
                    if fbuf.iter().any(|&b| b != 0) {
                        return Err(format!("uattributes {id}: encode_framed failed to wipe"));
                    }
                    format!("err:{}", code.raw_code())
                }
            }
        }
    };

    let mut out = UAttributes::<ATTR_TOKEN_CAP, ATTR_TRACE_CAP>::EMPTY;
    out.copy_from_raw_ref(&UAttributesRef::empty().with_ttl(77))
        .map_err(|e| format!("sentinel init failed: {e:?}"))?;
    let codec_dec_str = match decode_framed(&codec, &NoEnvelope, &p.wire, &mut out) {
        Ok(()) => format!("ok:{}", fmt_owned_attrs(&out)),
        Err(code) => {
            if out.ttl() != 77 {
                return Err(format!("uattributes {id}: decode_framed mutated sentinel"));
            }
            format!("err:{}", code.raw_code())
        }
    };

    let rust_verdict =
        format!("uattributes {id} {enc_str} {dec_str} {codec_enc_str} {codec_dec_str}");
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn build_uattributes_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let v7 = UUID::from_words(0x0190_e4c3_1a2b_7c3d, 0x8e4f_5a6b_7c8d_9e0f);
    let req_v7 = UUID::from_words(0x0190_e4c3_1a00_7001, 0x8000_0000_0000_0002);
    let src_uri = make_uuri(b"vcu-1", 0x10ab, 1, 1, 0x8001);
    let sink_uri = make_uuri(b"vcu-2", 0x20cd, 2, 1, 0);
    let zero_uri = make_uuri(b"", 0, 0, 0, 0);

    let full_spec = AttrSpec {
        id: Some(v7),
        kind: 2,
        source: Some(src_uri.clone()),
        sink: Some(sink_uri.clone()),
        priority: 6,
        ttl: 5000,
        permission_level: Some(7),
        commstatus: Some(-1),
        request_id: Some(req_v7),
        token: Some(b"tok-123".to_vec()),
        traceparent: Some(b"00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01".to_vec()),
        encoding: Some(2),
    };
    let mut full_wire = [0u8; 512];
    let full_len = encode_uattributes(&full_spec.as_ref()?, &mut full_wire)
        .map_err(|e| format!("failed encoding full_spec: {e:?}"))?;
    let full_bytes = full_wire.get(..full_len).unwrap_or(&[]).to_vec();

    // Explicit zero/empty optional fields
    let explicit_zeros = AttrSpec {
        id: Some(UUID::NIL),
        kind: 0,
        source: Some(zero_uri.clone()),
        sink: Some(zero_uri),
        priority: 0,
        ttl: 0,
        permission_level: Some(0),
        commstatus: Some(0),
        request_id: Some(UUID::NIL),
        token: Some(vec![]),
        traceparent: Some(vec![]),
        encoding: Some(0),
    };
    let mut ez_wire = [0u8; 128];
    let ez_len = encode_uattributes(&explicit_zeros.as_ref()?, &mut ez_wire)
        .map_err(|e| format!("failed encoding explicit_zeros: {e:?}"))?;
    let ez_bytes = ez_wire.get(..ez_len).unwrap_or(&[]).to_vec();

    // Fragment-merged PackedAdapter UAttributes: id split in 2, source split in 2, reqid split in 2
    let mut packed_merge_wire = Vec::new();
    packed_merge_wire.extend_from_slice(&[0x0A, 0x09, 0x09, 1, 0, 0, 0, 0, 0, 0, 0]);
    packed_merge_wire.extend_from_slice(&[0x10, 0x04]);
    packed_merge_wire.extend_from_slice(&[
        0x1A, 0x0B, 0x0A, 0x03, b'v', b'c', b'u', 0x10, 0x81, 0x80, 0x08, 0x28, 0x01,
    ]);
    packed_merge_wire.extend_from_slice(&[
        0x22, 0x0A, 0x0A, 0x00, 0x10, 0x85, 0x80, 0x04, 0x18, 0x02, 0x20, 0x00,
    ]);
    packed_merge_wire.extend_from_slice(&[0x4A, 0x09, 0x09, 3, 0, 0, 0, 0, 0, 0, 0]);
    packed_merge_wire.extend_from_slice(&[0x0A, 0x09, 0x11, 2, 0, 0, 0, 0, 0, 0, 0]);
    packed_merge_wire.extend_from_slice(&[0x1A, 0x06, 0x18, 0x01, 0x20, 0x81, 0x80, 0x02]);
    packed_merge_wire.extend_from_slice(&[0x4A, 0x09, 0x11, 4, 0, 0, 0, 0, 0, 0, 0]);

    // Authority > 128 bytes in nested source (AuthorityTooLong)
    let mut long_src_wire = vec![0x1A, 0x84, 0x01, 0x0A, 0x81, 0x01];
    long_src_wire.extend(std::iter::repeat_n(b'a', MAX_AUTHORITY_LEN + 1));

    // Authority > 128 bytes overwritten by short valid fragment -> accepted!
    let mut long_src_recovered = long_src_wire.clone();
    long_src_recovered.extend_from_slice(&[0x1A, 0x04, 0x0A, 0x02, b'o', b'k']);

    let mut g64_attr = nested_groups(13, MAX_GROUP_DEPTH);
    g64_attr.extend_from_slice(&[0x30, 99]);

    let g65_attr = nested_groups(13, MAX_GROUP_DEPTH + 1);

    let curated: Vec<AttrParams> = vec![
        // 0: Empty UAttributes, empty wire
        AttrParams {
            desc: UriDescriptor::Current,
            attr: AttrSpec::empty(),
            out_cap: 0,
            wire: vec![],
        },
        // 1: Full 12-field UAttributes under Current
        AttrParams {
            desc: UriDescriptor::Current,
            attr: full_spec.clone(),
            out_cap: 256,
            wire: full_bytes,
        },
        // 2: Full UAttributes with short out_cap (OutputTooSmall)
        AttrParams {
            desc: UriDescriptor::Current,
            attr: full_spec.clone(),
            out_cap: 8,
            wire: ez_bytes,
        },
        // 3: Explicit zero/empty optional fields
        AttrParams {
            desc: UriDescriptor::Current,
            attr: explicit_zeros,
            out_cap: 64,
            wire: vec![0x10, 99], // open unknown kind=99 -> dec ok, codec_dec err:3
        },
        // 4: PackedAdapter fragment-merged UAttributes (codec_enc err:12, dec+codec_dec ok!)
        AttrParams {
            desc: UriDescriptor::PackedAdapter,
            attr: full_spec,
            out_cap: 256,
            wire: packed_merge_wire,
        },
        // 5: Invalid UTF-8 in encode token (enc err:invalid_utf8, codec_enc err:3)
        AttrParams {
            desc: UriDescriptor::Current,
            attr: AttrSpec {
                token: Some(vec![0xff, 0xfe]),
                ..AttrSpec::empty()
            },
            out_cap: 32,
            wire: vec![0x52, 0x02, 0xff, 0xfe],
        },
        // 6: Invalid UTF-8 in encode traceparent (overlong C0 80)
        AttrParams {
            desc: UriDescriptor::Current,
            attr: AttrSpec {
                traceparent: Some(vec![0xc0, 0x80]),
                ..AttrSpec::empty()
            },
            out_cap: 32,
            wire: vec![0x5A, 0x03, 0xed, 0xa0, 0x80],
        },
        // 7: Token > ATTR_TOKEN_CAP (17 bytes) -> enc ok, codec_enc copy_err:8, codec_dec err:8
        AttrParams {
            desc: UriDescriptor::Current,
            attr: AttrSpec {
                token: Some(b"0123456789abcdefg".to_vec()),
                ..AttrSpec::empty()
            },
            out_cap: 64,
            wire: b"\x52\x110123456789abcdefg".to_vec(),
        },
        // 8: Traceparent > ATTR_TRACE_CAP (65 bytes) -> enc ok, codec_enc copy_err:8, codec_dec err:8
        AttrParams {
            desc: UriDescriptor::Current,
            attr: AttrSpec {
                traceparent: Some(vec![b't'; ATTR_TRACE_CAP + 1]),
                ..AttrSpec::empty()
            },
            out_cap: 128,
            wire: {
                let mut w = vec![0x5A, 0x41];
                w.extend(std::iter::repeat_n(b't', ATTR_TRACE_CAP + 1));
                w
            },
        },
        // 9: Per-occurrence encoding_id 65536 overwritten by 2 -> OutOfRange
        AttrParams {
            desc: UriDescriptor::Current,
            attr: AttrSpec::empty(),
            out_cap: 16,
            wire: vec![0x60, 0x80, 0x80, 0x04, 0x60, 0x02],
        },
        // 10: Nested source fragment overwidth type_id 65536 overwritten by valid fragment -> OutOfRange
        AttrParams {
            desc: UriDescriptor::Current,
            attr: AttrSpec::empty(),
            out_cap: 16,
            wire: vec![0x1A, 0x04, 0x10, 0x80, 0x80, 0x04, 0x1A, 0x02, 0x10, 0x01],
        },
        // 11: Nested source authority 129 bytes -> AuthorityTooLong
        AttrParams {
            desc: UriDescriptor::Current,
            attr: AttrSpec::empty(),
            out_cap: 16,
            wire: long_src_wire,
        },
        // 12: Nested source authority 129 bytes overwritten by "ok" -> accepted
        AttrParams {
            desc: UriDescriptor::Current,
            attr: AttrSpec::empty(),
            out_cap: 16,
            wire: long_src_recovered,
        },
        // 13: GD-1 depth 64 accepted
        AttrParams {
            desc: UriDescriptor::Current,
            attr: AttrSpec::empty(),
            out_cap: 16,
            wire: g64_attr,
        },
        // 14: GD-1 depth 65 rejected (GroupDepthExceeded -> 8)
        AttrParams {
            desc: UriDescriptor::Current,
            attr: AttrSpec::empty(),
            out_cap: 16,
            wire: g65_attr,
        },
        // 15: Negative open kind (-1) decodes raw, codec_dec rejects with 3
        AttrParams {
            desc: UriDescriptor::Current,
            attr: AttrSpec::empty(),
            out_cap: 16,
            wire: vec![
                0x10, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01,
            ],
        },
        // 16: PackedAdapter incomplete nested source -> Malformed
        AttrParams {
            desc: UriDescriptor::PackedAdapter,
            attr: AttrSpec::empty(),
            out_cap: 16,
            wire: vec![0x1A, 0x04, 0x0A, 0x00, 0x10, 0x01],
        },
        // 17: PackedAdapter nested sink overwidth major=256 -> OutOfRange
        AttrParams {
            desc: UriDescriptor::PackedAdapter,
            attr: AttrSpec::empty(),
            out_cap: 16,
            wire: vec![
                0x22, 0x09, 0x0A, 0x00, 0x10, 0x01, 0x18, 0x80, 0x02, 0x20, 0x01,
            ],
        },
        // 18: Out-of-range ttl = 2^32 -> OutOfRange
        AttrParams {
            desc: UriDescriptor::Current,
            attr: AttrSpec::empty(),
            out_cap: 16,
            wire: vec![0x30, 0x80, 0x80, 0x80, 0x80, 0x10],
        },
        // 19: Out-of-range commstatus = 2^31 -> OutOfRange
        AttrParams {
            desc: UriDescriptor::Current,
            attr: AttrSpec::empty(),
            out_cap: 16,
            wire: vec![0x40, 0x80, 0x80, 0x80, 0x80, 0x08],
        },
    ];

    let mut cases = Vec::with_capacity(UATTRIBUTES_VECTORS);
    for (i, p) in curated.iter().enumerate() {
        cases.push(eval_uattributes_case(format!("uattr_{i:03}"), p)?);
    }

    while cases.len() < UATTRIBUTES_VECTORS {
        let idx = cases.len();
        let desc = if rng.range_u64(3) == 0 {
            UriDescriptor::PackedAdapter
        } else {
            UriDescriptor::Current
        };
        let attr = rng.pick_attrs_spec(true);
        let out_cap = match rng.range_u64(4) {
            0 => 0,
            1 => 8,
            2 => 32,
            _ => 320,
        };
        let wire = match rng.range_u64(5) {
            0 | 1 => {
                // Valid wire for `desc`
                if desc == UriDescriptor::Current {
                    let clean = rng.pick_attrs_spec(false);
                    let mut buf = [0u8; 512];
                    let len = clean
                        .as_ref()
                        .ok()
                        .and_then(|r| encode_uattributes(&r, &mut buf).ok())
                        .unwrap_or(0);
                    let mut w = buf.get(..len).unwrap_or(&[]).to_vec();
                    if rng.next_bool() {
                        let f = u32::try_from(rng.range_u64(20).saturating_add(13)).unwrap_or(13);
                        w.extend_from_slice(&rng.pick_random_unknown_field(f));
                    }
                    w
                } else {
                    // PackedAdapter nested source & sink
                    let mut w = Vec::new();
                    let k = i32::try_from(rng.range_u64(6)).unwrap_or(0); // includes open kind 5!
                    if k != 0 {
                        w.push(0x10);
                        push_i32_varint(&mut w, k);
                    }
                    if rng.next_bool() {
                        let su = encode_stage5_uuri(&rng.pick_uuri(16));
                        push_block(&mut w, 0x1A, &su);
                    }
                    if rng.next_bool() {
                        let du = encode_stage5_uuri(&rng.pick_uuri(16));
                        push_block(&mut w, 0x22, &du);
                    }
                    if rng.next_bool() {
                        w.push(0x60);
                        push_varint(&mut w, u64::from(rng.next_u16()));
                    }
                    w
                }
            }
            2 => {
                // Out-of-range scalar (type/prio/ttl/perm/comm/encoding)
                match rng.range_u64(6) {
                    0 => vec![0x10, 0x80, 0x80, 0x80, 0x80, 0x08],
                    1 => vec![0x28, 0x80, 0x80, 0x80, 0x80, 0x08],
                    2 => vec![0x30, 0x80, 0x80, 0x80, 0x80, 0x10],
                    3 => vec![0x38, 0x80, 0x80, 0x80, 0x80, 0x10],
                    4 => vec![0x40, 0x80, 0x80, 0x80, 0x80, 0x08],
                    _ => vec![0x60, 0x80, 0x80, 0x04],
                }
            }
            3 => {
                // Wrong wire type or bad UTF-8
                match rng.range_u64(4) {
                    0 => vec![0x08, 0x01],
                    1 => vec![0x1A, 0x02, 0x0A, 0x01],
                    2 => vec![0x52, 0x01, 0xff],
                    _ => vec![0x5A, 0x02, 0xc0, 0x80],
                }
            }
            _ => {
                let len = rng.range_usize(20);
                rng.pick_bytes(len)
            }
        };
        cases.push(eval_uattributes_case(
            format!("uattr_{idx:03}"),
            &AttrParams {
                desc,
                attr,
                out_cap,
                wire,
            },
        )?);
    }
    Ok(cases)
}

/* -------------------------------------------------------------------------- */
/* Category 7: `umessage` (100 vectors)                                       */
/* -------------------------------------------------------------------------- */

#[derive(Debug, Clone)]
struct MsgParams {
    desc: UriDescriptor,
    attrs: Option<AttrSpec>,
    payload: Option<Vec<u8>>,
    out_cap: usize,
    wire: Vec<u8>,
}

fn eval_umessage_case(id: String, p: &MsgParams) -> Result<DrtCase, String> {
    let codec =
        ProtobufMessageCodec::<ATTR_TOKEN_CAP, ATTR_TRACE_CAP, MSG_PAYLOAD_CAP>::new(p.desc);
    if codec.wire_format() != PROTOBUF_WIRE_FORMAT_ID || codec.descriptor() != p.desc {
        return Err("ProtobufMessageCodec metadata mismatch".to_owned());
    }

    let mut input = format!(
        "umessage {id} {} {}",
        desc_code(p.desc),
        b_str(p.attrs.is_some())
    );
    if let Some(a) = &p.attrs {
        a.append_tokens(&mut input);
    }
    let _ = write!(input, " {}", b_str(p.payload.is_some()));
    if let Some(pay) = &p.payload {
        let _ = write!(input, " {}", fmt_hex(pay));
    }
    let _ = write!(input, " {} {}", p.out_cap, fmt_hex(&p.wire));

    let attrs_ref = match &p.attrs {
        Some(a) => Some(a.as_ref()?),
        None => None,
    };
    let umsg = UMessage {
        attributes: attrs_ref,
        payload: p.payload.as_deref(),
    };

    let mut enc_buf = vec![0xA5u8; p.out_cap];
    let enc_str = match encode_umessage(&umsg, &mut enc_buf) {
        Ok(len) => {
            let written = enc_buf
                .get(..len)
                .ok_or_else(|| "encode_umessage len out of bounds".to_owned())?;
            if enc_buf
                .get(len..)
                .is_some_and(|t| t.iter().any(|&b| b != 0xA5))
            {
                return Err(format!("umessage {id}: encode_umessage modified tail"));
            }
            let dec = decode_umessage(UriDescriptor::Current, written)
                .map_err(|e| format!("umessage {id}: encode/decode round-trip failed: {e:?}"))?;
            if dec.payload() != p.payload.as_deref() {
                return Err(format!("umessage {id}: round-trip payload mismatch"));
            }
            format!("ok:{len}:{}", fmt_hex(written))
        }
        Err(EncodeError::InvalidUtf8) => {
            if enc_buf.iter().any(|&b| b != 0xA5) {
                return Err(format!("umessage {id}: mutated buffer on InvalidUtf8"));
            }
            "err:invalid_utf8".to_owned()
        }
        Err(EncodeError::OutputTooSmall) => {
            if enc_buf.iter().any(|&b| b != 0xA5) {
                return Err(format!("umessage {id}: mutated buffer on OutputTooSmall"));
            }
            "err:output_too_small".to_owned()
        }
        Err(other) => return Err(format!("umessage {id}: unexpected encode error {other:?}")),
    };

    let dec_str = match decode_umessage(p.desc, &p.wire) {
        Ok(dm) => format!(
            "ok:{}:{}",
            fmt_decoded_attrs(dm.attributes()),
            fmt_opt_bytes(dm.payload())
        ),
        Err(e) => format!("err:{}", decode_err_name(e)),
    };

    let mut owned = OwnedMessage::<ATTR_TOKEN_CAP, ATTR_TRACE_CAP, MSG_PAYLOAD_CAP>::EMPTY;
    let codec_enc_str = match owned.copy_from_umessage(&umsg) {
        Err(code) => format!("copy_err:{}", code.raw_code()),
        Ok(()) => {
            let mut fbuf = vec![0xA5u8; p.out_cap];
            match encode_framed(&codec, &NoEnvelope, &owned, &mut fbuf) {
                Ok(len) => {
                    let written = fbuf
                        .get(..len)
                        .ok_or_else(|| "encode_framed umsg len out of bounds".to_owned())?;
                    if fbuf.get(len..).is_some_and(|t| t.iter().any(|&b| b != 0)) {
                        return Err(format!("umessage {id}: encode_framed non-zero tail"));
                    }
                    // Exercise outer WireEnvelope round-trip + tamper refusal.
                    let mut e2e = vec![0x5Au8; len.saturating_add(4)];
                    let e2e_len = encode_framed(&codec, &XorEnvelope, &owned, &mut e2e)
                        .map_err(|e| format!("umessage {id}: XorEnvelope encode failed: {e:?}"))?;
                    let mut e2e_out =
                        OwnedMessage::<ATTR_TOKEN_CAP, ATTR_TRACE_CAP, MSG_PAYLOAD_CAP>::EMPTY;
                    let e2e_slice = e2e
                        .get(..e2e_len)
                        .ok_or_else(|| "e2e_len out of bounds".to_owned())?;
                    decode_framed(&codec, &XorEnvelope, e2e_slice, &mut e2e_out)
                        .map_err(|e| format!("umessage {id}: XorEnvelope decode failed: {e:?}"))?;
                    if e2e_out != owned {
                        return Err(format!("umessage {id}: XorEnvelope round-trip mismatch"));
                    }
                    // Corrupt trailer byte -> DATA_LOSS, destination untouched.
                    if let Some(last) = e2e.get_mut(e2e_len.saturating_sub(1)) {
                        *last ^= 0xff;
                    }
                    let corrupt_slice = e2e
                        .get(..e2e_len)
                        .ok_or_else(|| "e2e_len out of bounds".to_owned())?;
                    let tamper = decode_framed(&codec, &XorEnvelope, corrupt_slice, &mut e2e_out);
                    if tamper != Err(UStatusCode::DATA_LOSS) || e2e_out != owned {
                        return Err(format!(
                            "umessage {id}: XorEnvelope tamper check failed: {tamper:?}"
                        ));
                    }
                    format!("ok:{len}:{}", fmt_hex(written))
                }
                Err(code) => {
                    if fbuf.iter().any(|&b| b != 0) {
                        return Err(format!("umessage {id}: encode_framed failed to wipe"));
                    }
                    format!("err:{}", code.raw_code())
                }
            }
        }
    };

    let mut out = OwnedMessage::<ATTR_TOKEN_CAP, ATTR_TRACE_CAP, MSG_PAYLOAD_CAP>::EMPTY;
    let init_msg = UMessage::new(UAttributesRef::empty().with_ttl(55), Some(b"ok"));
    out.copy_from_umessage(&init_msg)
        .map_err(|e| format!("sentinel message init failed: {e:?}"))?;
    let codec_dec_str = match decode_framed(&codec, &NoEnvelope, &p.wire, &mut out) {
        Ok(()) => format!(
            "ok:{}:{}",
            fmt_owned_attrs(out.attributes()),
            fmt_opt_bytes(out.payload())
        ),
        Err(code) => {
            if out.attributes().ttl() != 55 || out.payload() != Some(&b"ok"[..]) {
                return Err(format!("umessage {id}: decode_framed mutated sentinel"));
            }
            format!("err:{}", code.raw_code())
        }
    };

    let rust_verdict = format!("umessage {id} {enc_str} {dec_str} {codec_enc_str} {codec_dec_str}");
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn build_umessage_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let v7 = UUID::from_words(0x0190_e4c3_1a2b_7c3d, 0x8e4f_5a6b_7c8d_9e0f);
    let topic = make_uuri(b"vcu-1", 0x10ab, 1, 1, 0x8001);
    let pub_attr = AttrSpec {
        id: Some(v7),
        kind: 1,
        source: Some(topic),
        priority: 4,
        ttl: 1000,
        encoding: Some(2),
        ..AttrSpec::empty()
    };
    let mut pub_wire = [0u8; 256];
    let pub_len = encode_umessage(
        &UMessage::new(pub_attr.as_ref()?, Some(b"hello")),
        &mut pub_wire,
    )
    .map_err(|e| format!("failed encoding pub_wire: {e:?}"))?;
    let pub_bytes = pub_wire.get(..pub_len).unwrap_or(&[]).to_vec();

    // Two field-1 attributes fragments interleaved with payload under PackedAdapter
    let mut split_packed_msg = Vec::new();
    let blk1 = [
        0x0A, 0x09, 0x09, 1, 0, 0, 0, 0, 0, 0, 0, // id msb=1
        0x10, 0x01, // Publish
        0x1A, 0x0B, 0x0A, 0x03, b'v', b'c', b'u', 0x10, 0x81, 0x80, 0x08, 0x28, 0x01, 0x52, 0x03,
        b't', b'o', b'k',
    ];
    push_block(&mut split_packed_msg, 0x0A, &blk1);
    push_block(&mut split_packed_msg, 0x12, &[0xde, 0xad]);
    let blk2 = [
        0x0A, 0x09, 0x11, 2, 0, 0, 0, 0, 0, 0, 0, // id lsb=2
        0x1A, 0x06, 0x18, 0x01, 0x20, 0x81, 0x80, 0x02, 0x30, 42, 0x60, 0x02,
    ];
    push_block(&mut split_packed_msg, 0x0A, &blk2);

    // Nested overwidth source in fragment 1 overwritten in fragment 2 -> OutOfRange!
    let mut bad_frag_msg = Vec::new();
    push_block(
        &mut bad_frag_msg,
        0x0A,
        &[0x1A, 0x04, 0x10, 0x80, 0x80, 0x04],
    );
    push_block(&mut bad_frag_msg, 0x0A, &[0x1A, 0x02, 0x10, 0x01]);

    // Compound: payload > 32 AND kind_raw=99 -> codec_dec checks payload cap FIRST -> 8!
    let mut pay_over_and_bad_kind = Vec::new();
    push_block(&mut pay_over_and_bad_kind, 0x0A, &[0x10, 99]);
    let pay33 = vec![0xab; MSG_PAYLOAD_CAP + 1];
    push_block(&mut pay_over_and_bad_kind, 0x12, &pay33);

    // Nested source authority 129 bytes -> AuthorityTooLong
    let mut long_auth_msg = Vec::new();
    let mut long_src = vec![0x1A, 0x84, 0x01, 0x0A, 0x81, 0x01];
    long_src.extend(std::iter::repeat_n(b'z', MAX_AUTHORITY_LEN + 1));
    push_block(&mut long_auth_msg, 0x0A, &long_src);

    let mut g64_msg = nested_groups(5, MAX_GROUP_DEPTH);
    push_block(&mut g64_msg, 0x12, b"ok");
    let g65_msg = nested_groups(5, MAX_GROUP_DEPTH + 1);

    let curated: Vec<MsgParams> = vec![
        // 0: None attributes, None payload, empty wire
        MsgParams {
            desc: UriDescriptor::Current,
            attrs: None,
            payload: None,
            out_cap: 0,
            wire: vec![],
        },
        // 1: Default empty attributes + present empty payload -> emits ONLY 0x12 0x00!
        MsgParams {
            desc: UriDescriptor::Current,
            attrs: Some(AttrSpec::empty()),
            payload: Some(vec![]),
            out_cap: 8,
            wire: vec![0x12, 0x00],
        },
        // 2: None attributes + present payload
        MsgParams {
            desc: UriDescriptor::Current,
            attrs: None,
            payload: Some(b"raw".to_vec()),
            out_cap: 16,
            wire: b"\x12\x03raw".to_vec(),
        },
        // 3: Full publish message under Current (exercises XorEnvelope too)
        MsgParams {
            desc: UriDescriptor::Current,
            attrs: Some(pub_attr.clone()),
            payload: Some(b"hello".to_vec()),
            out_cap: 128,
            wire: pub_bytes,
        },
        // 4: Short out_cap (OutputTooSmall)
        MsgParams {
            desc: UriDescriptor::Current,
            attrs: Some(pub_attr.clone()),
            payload: Some(b"hello".to_vec()),
            out_cap: 4,
            wire: vec![0x0A, 0x00],
        },
        // 5: Split PackedAdapter attributes across 2 field-1 blocks interleaved with payload
        MsgParams {
            desc: UriDescriptor::PackedAdapter,
            attrs: Some(pub_attr),
            payload: Some(b"hi".to_vec()),
            out_cap: 128,
            wire: split_packed_msg,
        },
        // 6: Payload > MSG_PAYLOAD_CAP (33 bytes) -> enc ok, codec_enc copy_err:8, codec_dec err:8
        MsgParams {
            desc: UriDescriptor::Current,
            attrs: Some(AttrSpec::empty()),
            payload: Some(pay33),
            out_cap: 64,
            wire: pay_over_and_bad_kind,
        },
        // 7: Invalid UTF-8 in attributes token on encode -> err:invalid_utf8 / codec_enc err:3
        MsgParams {
            desc: UriDescriptor::Current,
            attrs: Some(AttrSpec {
                token: Some(vec![0xff]),
                ..AttrSpec::empty()
            }),
            payload: Some(b"p".to_vec()),
            out_cap: 32,
            wire: vec![0x0A, 0x03, 0x52, 0x01, 0xff],
        },
        // 8: Nested overwidth source in fragment 1 overwritten in fragment 2 -> OutOfRange
        MsgParams {
            desc: UriDescriptor::Current,
            attrs: None,
            payload: None,
            out_cap: 8,
            wire: bad_frag_msg,
        },
        // 9: Nested source authority 129 bytes -> AuthorityTooLong
        MsgParams {
            desc: UriDescriptor::Current,
            attrs: None,
            payload: None,
            out_cap: 8,
            wire: long_auth_msg,
        },
        // 10: GD-1 depth 64 accepted
        MsgParams {
            desc: UriDescriptor::Current,
            attrs: None,
            payload: None,
            out_cap: 8,
            wire: g64_msg,
        },
        // 11: GD-1 depth 65 refused (GroupDepthExceeded -> 8)
        MsgParams {
            desc: UriDescriptor::Current,
            attrs: None,
            payload: None,
            out_cap: 8,
            wire: g65_msg,
        },
        // 12: Unknown open kind=99 with valid short payload -> dec ok, codec_dec err:3
        MsgParams {
            desc: UriDescriptor::Current,
            attrs: None,
            payload: None,
            out_cap: 8,
            wire: vec![0x0A, 0x02, 0x10, 99, 0x12, 0x02, 0xca, 0xfe],
        },
        // 13: Wrong wire types on field 1 (varint) and field 2 (varint) -> Malformed
        MsgParams {
            desc: UriDescriptor::Current,
            attrs: None,
            payload: None,
            out_cap: 8,
            wire: vec![0x08, 0x01],
        },
        // 14: Field 2 wrong wire type -> Malformed
        MsgParams {
            desc: UriDescriptor::Current,
            attrs: None,
            payload: None,
            out_cap: 8,
            wire: vec![0x10, 0x01],
        },
        // 15: Multiple payload fields (last wins, including empty overwriting non-empty)
        MsgParams {
            desc: UriDescriptor::Current,
            attrs: None,
            payload: Some(vec![]),
            out_cap: 8,
            wire: vec![0x12, 0x02, 0xde, 0xad, 0x12, 0x00],
        },
    ];

    let mut cases = Vec::with_capacity(UMESSAGE_VECTORS);
    for (i, p) in curated.iter().enumerate() {
        cases.push(eval_umessage_case(format!("umsg_{i:03}"), p)?);
    }

    while cases.len() < UMESSAGE_VECTORS {
        let idx = cases.len();
        let desc = if rng.range_u64(3) == 0 {
            UriDescriptor::PackedAdapter
        } else {
            UriDescriptor::Current
        };
        let attrs = if rng.range_u64(5) == 0 {
            None
        } else {
            Some(rng.pick_attrs_spec(true))
        };
        let payload = match rng.range_u64(5) {
            0 => None,
            1 => Some(vec![]),
            2 => Some(rng.pick_bytes(MSG_PAYLOAD_CAP + 4)),
            _ => {
                let n = rng.range_usize(20).saturating_add(1);
                Some(rng.pick_bytes(n))
            }
        };
        let out_cap = match rng.range_u64(4) {
            0 => 0,
            1 => 8,
            2 => 32,
            _ => 384,
        };
        let wire = match rng.range_u64(5) {
            0 | 1 => {
                if desc == UriDescriptor::Current {
                    let clean = rng.pick_attrs_spec(false);
                    let pay_len = rng.range_usize(24);
                    let pay_opt = if rng.next_bool() {
                        Some(rng.pick_bytes(pay_len))
                    } else {
                        None
                    };
                    let mut buf = [0u8; 640];
                    let len = clean
                        .as_ref()
                        .ok()
                        .and_then(|r| {
                            let m = UMessage::new(r, pay_opt.as_deref());
                            encode_umessage(&m, &mut buf).ok()
                        })
                        .unwrap_or(0);
                    let mut w = buf.get(..len).unwrap_or(&[]).to_vec();
                    if rng.next_bool() {
                        let f = u32::try_from(rng.range_u64(20).saturating_add(3)).unwrap_or(3);
                        w.extend_from_slice(&rng.pick_random_unknown_field(f));
                    }
                    w
                } else {
                    // PackedAdapter message
                    let mut ab = Vec::new();
                    let k = i32::try_from(rng.range_u64(5)).unwrap_or(0);
                    if k != 0 {
                        ab.push(0x10);
                        push_i32_varint(&mut ab, k);
                    }
                    let su = encode_stage5_uuri(&rng.pick_uuri(16));
                    push_block(&mut ab, 0x1A, &su);
                    let mut w = Vec::new();
                    push_block(&mut w, 0x0A, &ab);
                    if rng.next_bool() {
                        let n = rng.range_usize(16);
                        let pbytes = rng.pick_bytes(n);
                        push_block(&mut w, 0x12, &pbytes);
                    }
                    w
                }
            }
            2 => {
                // Overwidth encoding inside attributes block
                vec![0x0A, 0x04, 0x60, 0x80, 0x80, 0x04]
            }
            3 => {
                // Malformed inner UTF-8 token inside attributes block
                vec![0x0A, 0x04, 0x52, 0x02, 0xc0, 0x80]
            }
            _ => {
                let len = rng.range_usize(20);
                rng.pick_bytes(len)
            }
        };
        cases.push(eval_umessage_case(
            format!("umsg_{idx:03}"),
            &MsgParams {
                desc,
                attrs,
                payload,
                out_cap,
                wire,
            },
        )?);
    }
    Ok(cases)
}

/* -------------------------------------------------------------------------- */
/* Corpus generation, Lean invocation, comparator, and negative controls      */
/* -------------------------------------------------------------------------- */

/// Generate the full deterministic 700-vector DRT corpus and compute Rust verdicts.
///
/// # Errors
///
/// Returns an error if any internal invariant fails during corpus construction.
pub fn generate_corpus(seed: u64) -> Result<Vec<DrtCase>, String> {
    let mut rng = Rng::new(seed);
    let mut cases = Vec::with_capacity(TOTAL_VECTORS);
    cases.extend(build_varint_cases(&mut rng)?);
    cases.extend(build_uuid_cases(&mut rng)?);
    cases.extend(build_status_cases(&mut rng)?);
    cases.extend(build_uuri_current_cases(&mut rng)?);
    cases.extend(build_uuri_packed_cases(&mut rng)?);
    cases.extend(build_uattributes_cases(&mut rng)?);
    cases.extend(build_umessage_cases(&mut rng)?);
    if cases.len() != TOTAL_VECTORS {
        return Err(format!(
            "internal DRT corpus size mismatch: expected {TOTAL_VECTORS}, got {}",
            cases.len()
        ));
    }
    Ok(cases)
}

/// Invoke the compiled Lean 4 `up-wire-protobuf-drt` oracle on a batch of input lines.
///
/// # Errors
///
/// Returns an error if the binary cannot be spawned, returns a non-zero exit status, or emits
/// a different number of verdict lines than input lines.
pub fn invoke_lean_oracle(oracle_bin: &Path, inputs: &[&str]) -> Result<Vec<String>, String> {
    let mut child = Command::new(oracle_bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn Lean oracle {}: {e}", oracle_bin.display()))?;

    {
        let mut stdin = child
            .stdin
            .take()
            .ok_or_else(|| "failed to open Lean oracle stdin".to_owned())?;
        for line in inputs {
            writeln!(stdin, "{line}")
                .map_err(|e| format!("failed writing to Lean oracle stdin: {e}"))?;
        }
    }

    let output = child
        .wait_with_output()
        .map_err(|e| format!("failed waiting on Lean oracle: {e}"))?;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "Lean oracle exited with status {}: {}",
            output.status,
            stderr.trim()
        ));
    }

    let stdout = String::from_utf8(output.stdout)
        .map_err(|e| format!("Lean oracle emitted non-UTF-8 stdout: {e}"))?;
    let lines: Vec<String> = stdout
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(ToOwned::to_owned)
        .collect();

    if lines.len() != inputs.len() {
        return Err(format!(
            "Lean oracle verdict count mismatch: sent {}, received {}",
            inputs.len(),
            lines.len()
        ));
    }
    Ok(lines)
}

/// Compare Rust verdicts against Lean oracle verdicts line-for-line.
///
/// # Errors
///
/// Returns an error if `cases.len() != lean_verdicts.len()`.
pub fn compare_verdicts(cases: &[DrtCase], lean_verdicts: &[String]) -> Result<DrtReport, String> {
    if cases.len() != lean_verdicts.len() {
        return Err(format!(
            "verdict slice length mismatch: rust={}, lean={}",
            cases.len(),
            lean_verdicts.len()
        ));
    }
    let mut matched = 0usize;
    let mut divergences = Vec::new();
    for (index, (case, lean)) in cases.iter().zip(lean_verdicts.iter()).enumerate() {
        if case.rust_verdict == *lean {
            matched += 1;
        } else {
            divergences.push(Divergence {
                index,
                id: case.id.clone(),
                input: case.input.clone(),
                rust_verdict: case.rust_verdict.clone(),
                lean_verdict: lean.clone(),
            });
        }
    }
    Ok(DrtReport {
        total: cases.len(),
        matched,
        divergences,
    })
}

/// Negative-control self-check #1: mutate a single Rust verdict and verify `compare_verdicts`
/// catches the exact divergence instead of silently passing.
///
/// # Errors
///
/// Returns an error if the comparator fails to detect the injected mutation.
pub fn verify_comparator_negative_control(cases: &[DrtCase]) -> Result<(), String> {
    if cases.is_empty() {
        return Err("negative control requires non-empty corpus".to_owned());
    }
    let baseline: Vec<String> = cases.iter().map(|c| c.rust_verdict.clone()).collect();
    let mut mutated = baseline;
    let target_idx = cases.len() / 2;
    let target_slot = mutated
        .get_mut(target_idx)
        .ok_or_else(|| "negative control target index out of bounds".to_owned())?;
    target_slot.push_str(" MUTATED_VERDICT");

    let report = compare_verdicts(cases, &mutated)?;
    if report.divergences.len() != 1 {
        return Err(format!(
            "comparator negative control expected 1 divergence, got {}",
            report.divergences.len()
        ));
    }
    let div = report
        .divergences
        .first()
        .ok_or_else(|| "missing divergence entry".to_owned())?;
    if div.index != target_idx {
        return Err(format!(
            "comparator negative control reported index {}, expected {target_idx}",
            div.index
        ));
    }
    Ok(())
}

/// Negative-control self-check #2: feed 7 deliberately perturbed adversarial inputs (one per
/// category) to the LIVE Lean oracle vs unperturbed Rust evaluations and verify all 7 diverge,
/// proving the live Lean oracle actively computes spec verdicts rather than rubber-stamping.
///
/// # Errors
///
/// Returns an error if the live Lean oracle fails to diverge on any of the 7 perturbed probes.
pub fn verify_live_oracle_negative_controls(oracle_bin: &Path) -> Result<usize, String> {
    // 1. varint: canonical [0x00] in Rust vs perturbed non-minimal [0x80, 0x00] in Lean.
    let c_varint = eval_varint_case(
        "neg_varint".to_owned(),
        &VarintParams {
            enc_val: 0,
            var_bytes: vec![0x00],
            tag_bytes: vec![0x08],
            skip_field: 1,
            skip_wt: 0,
            skip_bytes: vec![0x00],
        },
    )?;
    let bad_varint = "varint neg_varint 0 8000 08 1 0 00";

    // 2. uuid: valid v7 in Rust vs perturbed v4 UUID in Lean.
    let v7 = UUID::from_words(0x0190_e4c3_1a2b_7c3d, 0x8e4f_5a6b_7c8d_9e0f);
    let c_uuid = eval_uuid_case(
        "neg_uuid".to_owned(),
        &UuidParams {
            msb: v7.msb(),
            lsb: v7.lsb(),
            out_cap: 18,
            wire: vec![],
        },
    )?;
    let bad_uuid = format!(
        "uuid neg_uuid {} {} 18 -",
        0x0190_e4c3_1a2b_4c3d_u64,
        v7.lsb()
    );

    // 3. status: valid code 5 in Rust vs perturbed out-of-range code 2^31 wire in Lean.
    let c_status = eval_status_case(
        "neg_status".to_owned(),
        &StatusParams {
            code: 5,
            message: Some("ok".to_owned()),
            details: vec![],
            out_cap: 16,
            wire: vec![0x08, 0x05],
        },
    )?;
    let bad_status = "status neg_status 5 1 6f6b 0 16 088080808008";

    // 4. uuri_current: max valid type_id 65535 in Rust vs perturbed 65536 (OutOfRange) in Lean.
    let c_cur = eval_uuri_current_case(
        "neg_cur".to_owned(),
        &UUriParams {
            uri: make_uuri(b"", 1, 1, 1, 0),
            out_cap: 16,
            wire: vec![0x10, 0xff, 0xff, 0x03],
        },
    )?;
    let bad_cur = "uuri_current neg_cur - 1 1 1 0 16 10808004";

    // 5. uuri_packed_adapter: complete Stage-5 wire in Rust vs perturbed missing authority tag in Lean.
    let c_pack = eval_uuri_packed_case(
        "neg_pack".to_owned(),
        &UUriParams {
            uri: make_uuri(b"", 1, 1, 1, 0),
            out_cap: 16,
            wire: vec![0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x20, 0x00],
        },
    )?;
    let bad_pack = "uuri_packed_adapter neg_pack - 1 1 1 0 16 1081800418012000";

    // 6. uattributes: valid encoding 65535 in Rust vs perturbed 65536 (OutOfRange) in Lean.
    let c_attr = eval_uattributes_case(
        "neg_attr".to_owned(),
        &AttrParams {
            desc: UriDescriptor::Current,
            attr: AttrSpec::empty(),
            out_cap: 16,
            wire: vec![0x60, 0xff, 0xff, 0x03],
        },
    )?;
    let bad_attr = "uattributes neg_attr 0 0 0 0 0 0 0 0 0 0 0 0 0 16 60808004";

    // 7. umessage: valid payload in Rust vs perturbed GD-1 depth-65 group in Lean.
    let c_msg = eval_umessage_case(
        "neg_msg".to_owned(),
        &MsgParams {
            desc: UriDescriptor::Current,
            attrs: None,
            payload: Some(vec![0xca, 0xfe]),
            out_cap: 16,
            wire: vec![0x12, 0x02, 0xca, 0xfe],
        },
    )?;
    let g65_hex = fmt_hex(&nested_groups(5, MAX_GROUP_DEPTH + 1));
    let bad_msg = format!("umessage neg_msg 0 0 1 cafe 16 {g65_hex}");

    let rust_cases = [c_varint, c_uuid, c_status, c_cur, c_pack, c_attr, c_msg];
    let perturbed: Vec<&str> = vec![
        bad_varint,
        bad_uuid.as_str(),
        bad_status,
        bad_cur,
        bad_pack,
        bad_attr,
        bad_msg.as_str(),
    ];
    let lean_out = invoke_lean_oracle(oracle_bin, &perturbed)?;
    let report = compare_verdicts(&rust_cases, &lean_out)?;
    if report.divergences.len() != rust_cases.len() {
        return Err(format!(
            "live oracle negative control expected {}/{} divergences, got {}",
            rust_cases.len(),
            rust_cases.len(),
            report.divergences.len()
        ));
    }
    Ok(report.divergences.len())
}

/// Resolve the default path to the compiled Lean oracle binary (`proofs/.lake/build/bin/up-wire-protobuf-drt`).
#[must_use]
pub fn default_oracle_path() -> PathBuf {
    if let Ok(from_env) = std::env::var("UP_WIRE_PROTOBUF_DRT_BIN") {
        let trimmed = from_env.trim();
        if !trimmed.is_empty() {
            return PathBuf::from(trimmed);
        }
    }
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../proofs/.lake/build/bin/up-wire-protobuf-drt")
}

/// Run the full 700-vector Rust-vs-Lean DRT cross-check plus both negative-control self-checks.
///
/// # Errors
///
/// Returns a detailed diagnostic error on any divergence, oracle error, or failed negative control.
pub fn run_full_drt(oracle_bin: &Path, seed: u64) -> Result<(DrtReport, usize), String> {
    let corpus = generate_corpus(seed)?;
    verify_comparator_negative_control(&corpus)?;
    let inputs: Vec<&str> = corpus.iter().map(|c| c.input.as_str()).collect();
    let lean_verdicts = invoke_lean_oracle(oracle_bin, &inputs)?;
    let report = compare_verdicts(&corpus, &lean_verdicts)?;
    if !report.divergences.is_empty() {
        let mut msg = format!(
            "DRT FAILED: {}/{} vectors diverged against Lean oracle {}",
            report.divergences.len(),
            report.total,
            oracle_bin.display()
        );
        for d in report.divergences.iter().take(5) {
            let _ = write!(
                msg,
                "\n  [{}] id={}\n    input: {}\n    rust : {}\n    lean : {}",
                d.index, d.id, d.input, d.rust_verdict, d.lean_verdict
            );
        }
        return Err(msg);
    }
    let live_neg = verify_live_oracle_negative_controls(oracle_bin)?;
    Ok((report, live_neg))
}

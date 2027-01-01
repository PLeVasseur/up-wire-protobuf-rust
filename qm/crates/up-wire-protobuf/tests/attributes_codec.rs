// SPDX-License-Identifier: Apache-2.0
//! Integration tests for the QM `up-wire-protobuf` `AttributesCodec` adapter.

use std::error::Error;
use std::sync::Arc;

use up_rust::up_core::attributes::{
    MethodAddress, ReplyAddress, TopicAddress, UAttributesRef, UMessageType,
};
use up_rust::up_core::time::TtlMs;
use up_rust::up_core::wire::{NoEnvelope, encode_framed};
use up_rust::{
    AttributesCodec, AuthToken, AuthorityName, EncodingId, EntityId, MAX_TOKEN_BYTES,
    MAX_TRACEPARENT_LEN, UAttributes, UCode, UPriority, UStatusCode, UUID, UUri, WireDecoder,
    WireEncoder,
};
use up_wire_protobuf::{PROTOBUF_WIRE_FORMAT_ID, ProtobufAttributesCodec, UriDescriptor};
use up_wire_protobuf_core::{
    ProtobufAttributesCodec as CoreProtobufAttributesCodec, encode_uattributes,
};

type TestResult = Result<(), Box<dyn Error>>;

fn v7(ts: u64, seq: u64) -> UUID {
    UUID::from_words((ts << 16) | 0x7000, 0x8000_0000_0000_0000 | seq)
}

fn make_uri(auth: &str, type_id: u16, inst: u16, res: u16) -> Result<UUri, Box<dyn Error>> {
    let host: AuthorityName = auth.parse()?;
    Ok(UUri::new(
        host,
        EntityId::from_parts(type_id, inst),
        1,
        res,
    )?)
}

fn encode_core_ref(header: &UAttributesRef<'_>) -> Result<Vec<u8>, Box<dyn Error>> {
    let cap = 512usize
        .saturating_add(header.token.map_or(0, <[u8]>::len))
        .saturating_add(header.traceparent.map_or(0, <[u8]>::len));
    let mut buf = vec![0xA5u8; cap];
    let len = encode_uattributes(header, &mut buf)?;
    buf.truncate(len);
    Ok(buf)
}

#[test]
fn blanket_attributes_codec_and_metadata_surface() -> TestResult {
    let current = ProtobufAttributesCodec::CURRENT;
    assert_eq!(current, ProtobufAttributesCodec::default());
    assert_eq!(
        current,
        ProtobufAttributesCodec::new(UriDescriptor::Current)
    );
    assert_eq!(current.descriptor(), UriDescriptor::Current);
    assert_eq!(current.wire_format(), PROTOBUF_WIRE_FORMAT_ID);
    assert_ne!(current, ProtobufAttributesCodec::PACKED_ADAPTER);
    assert_eq!(
        ProtobufAttributesCodec::PACKED_ADAPTER.descriptor(),
        UriDescriptor::PackedAdapter
    );
    assert_eq!(
        ProtobufAttributesCodec::PACKED_ADAPTER.wire_format(),
        PROTOBUF_WIRE_FORMAT_ID
    );

    // Blanket `up_rust::AttributesCodec` impl must be dyn-compatible and `Send + Sync`.
    let dyn_codec: Arc<dyn AttributesCodec> = Arc::new(current);
    let id = v7(0x0190_e4c3_1a2b, 1);
    let topic = make_uri("vcu-1", 0x10AB, 1, 0x8001)?;
    let attrs = UAttributes::publish(id, topic)?.with_encoding(EncodingId(2));

    let mut wire = Vec::new();
    dyn_codec.encode(&attrs, &mut wire)?;
    let decoded = dyn_codec.decode(&wire)?;
    assert_eq!(decoded, attrs);
    Ok(())
}

#[test]
fn canonical_safety_core_vectors_preserve_exact_encode_decode_roundtrip() -> TestResult {
    let codec = ProtobufAttributesCodec::CURRENT;
    let id = v7(0x0190_e4c3_1a2b, 1);
    let resp_id = v7(0x0190_e4c3_1a2c, 9);
    let topic = make_uri("vcu-1", 0x10AB, 1, 0x8001)?;
    let reply = make_uri("vcu-2", 0x20CD, 3, 0)?;
    let method = make_uri("vcu-3", 0x30EF, 2, 0x0007)?;
    let pub_sink = UUri::new(
        "remote-ecu".parse()?,
        EntityId::from_parts(0xFFFF, 0xFFFF),
        0xFF,
        0xFFFF,
    )?;
    let trace = b"00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01";

    // 1. Minimal Publish (priority = 0, ttl = 0, no sink, no encoding).
    let pub_min = UAttributesRef::publish(id, TopicAddress::new(&topic)?)?;

    // 2. Full Publish (authority-only sink, CS2, TTL, traceparent, encoding).
    let pub_full = UAttributesRef::publish(id, TopicAddress::new(&topic)?)?
        .with_sink(&pub_sink)
        .with_priority(UPriority::CS2)
        .with_ttl(5_000)
        .with_traceparent(trace)
        .with_encoding(EncodingId(2));

    // 3. Publish with explicit empty traceparent and EncodingId(0).
    let pub_explicit_zero = UAttributesRef::publish(id, TopicAddress::new(&topic)?)?
        .with_traceparent(b"")
        .with_encoding(EncodingId(0));

    // 4. Notification with required sink and no payload.
    let notification =
        UAttributesRef::notification(id, TopicAddress::new(&topic)?, ReplyAddress::new(&reply)?)?
            .with_priority(UPriority::CS3)
            .with_ttl(1_000);

    // 5. Request with permission_level, compact token, CS5, TTL, traceparent, encoding.
    let request_jwt = UAttributesRef::request_typed(
        id,
        ReplyAddress::new(&reply)?,
        MethodAddress::new(&method)?,
        TtlMs::new(10_000).ok_or("non-zero ttl")?,
    )?
    .with_priority(UPriority::CS5)
    .with_permission_level(7)
    .with_token(b"bearer.jwt.token")
    .with_traceparent(trace)
    .with_encoding(EncodingId(1));

    // 6. Request with explicit permission_level = 0, Bearer token with internal space, u32::MAX TTL.
    let request_bearer = UAttributesRef::request_typed(
        id,
        ReplyAddress::new(&reply)?,
        MethodAddress::new(&method)?,
        TtlMs::new(u32::MAX).ok_or("non-zero ttl")?,
    )?
    .with_priority(UPriority::CS6)
    .with_permission_level(0)
    .with_token(b"Bearer eyJhbGciOiJIUzI1NiJ9.payload.sig")
    .with_encoding(EncodingId::CONTRACT);

    // 7. Response with canonical DeadlineExceeded commstatus.
    let response_deadline = UAttributesRef::response(resp_id, &request_jwt)?
        .with_commstatus(UStatusCode::from_code(UCode::DeadlineExceeded))
        .with_encoding(EncodingId(2));

    // 8. Response with explicit OK (0) commstatus.
    let response_ok =
        UAttributesRef::response(resp_id, &request_jwt)?.with_commstatus(UStatusCode::OK);

    // 9. Response with open negative and vendor commstatus codes.
    let response_neg = UAttributesRef::response(resp_id, &request_jwt)?
        .with_commstatus(UStatusCode::from_raw(-16))
        .with_encoding(EncodingId(9));

    let response_vendor =
        UAttributesRef::response(resp_id, &request_jwt)?.with_commstatus(UStatusCode::from_raw(42));

    // 10. Worst-case maximum-size valid Request: 128-byte authorities, 4096-byte token,
    //     4096-byte W3C v01-extended traceparent.
    let max_auth = "a".repeat(128);
    let max_reply = make_uri(&max_auth, 0xFFFE, 0xFFFE, 0)?;
    let max_method = make_uri(&max_auth, 0xFFFE, 0xFFFE, 0x7FFF)?;
    let max_token = vec![b'k'; MAX_TOKEN_BYTES];
    let mut max_trace = b"01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-".to_vec();
    max_trace.resize(MAX_TRACEPARENT_LEN, b'x');
    let request_max = UAttributesRef::request_typed(
        id,
        ReplyAddress::new(&max_reply)?,
        MethodAddress::new(&max_method)?,
        TtlMs::new(u32::MAX).ok_or("non-zero ttl")?,
    )?
    .with_priority(UPriority::CS6)
    .with_permission_level(u32::MAX)
    .with_token(&max_token)
    .with_traceparent(&max_trace)
    .with_encoding(EncodingId(0xFFFF));

    let vectors: [(&str, &UAttributesRef<'_>); 11] = [
        ("pub_min", &pub_min),
        ("pub_full", &pub_full),
        ("pub_explicit_zero", &pub_explicit_zero),
        ("notification", &notification),
        ("request_jwt", &request_jwt),
        ("request_bearer", &request_bearer),
        ("response_deadline", &response_deadline),
        ("response_ok", &response_ok),
        ("response_neg", &response_neg),
        ("response_vendor", &response_vendor),
        ("request_max_bounds", &request_max),
    ];

    for (label, expected) in vectors {
        assert_eq!(
            expected.validate(expected.encoding.is_some()),
            Ok(()),
            "vector '{label}' must be valid uProtocol header"
        );

        let canonical_wire = encode_core_ref(expected)?;

        // Also cross-check against safety-core `ProtobufAttributesCodec` framed encoding.
        let mut core_owned =
            up_rust::up_core::UAttributes::<MAX_TOKEN_BYTES, MAX_TRACEPARENT_LEN>::EMPTY;
        core_owned.copy_from_raw_ref(expected)?;
        let mut framed = vec![0xA5u8; canonical_wire.len().saturating_add(16)];
        let framed_len = encode_framed(
            &CoreProtobufAttributesCodec::<MAX_TOKEN_BYTES, MAX_TRACEPARENT_LEN>::CURRENT,
            &NoEnvelope,
            &core_owned,
            &mut framed,
        )
        .map_err(|code| format!("core framed encode failed for '{label}': {code:?}"))?;
        assert_eq!(
            framed.get(..framed_len),
            Some(canonical_wire.as_slice()),
            "core framed bytes match canonical wire for '{label}'"
        );

        let decoded = codec.decode(&canonical_wire)?;

        assert_eq!(
            decoded.as_attributes_ref(),
            *expected,
            "fields for '{label}'"
        );
        assert_eq!(decoded.token(), expected.token, "token for '{label}'");
        assert_eq!(
            decoded.traceparent(),
            expected.traceparent,
            "traceparent for '{label}'"
        );

        // Exact byte-for-byte round-trip: `encode(decode(b)) == b`.
        let mut reencoded = Vec::new();
        codec.encode(&decoded, &mut reencoded)?;
        assert_eq!(
            reencoded, canonical_wire,
            "encode(decode(b)) != b for '{label}'"
        );

        // `WireEncoder::encode` appends to existing content without overwriting prefix bytes.
        let prefix = [0xDEu8, 0xAD, 0xBE, 0xEF];
        let mut appended = prefix.to_vec();
        codec.encode(&decoded, &mut appended)?;
        assert_eq!(appended.get(..prefix.len()), Some(&prefix[..]));
        assert_eq!(
            appended.get(prefix.len()..),
            Some(canonical_wire.as_slice())
        );

        // Redaction check: `Debug` must never reveal credential content.
        if let Some(tok) = expected.token {
            let dbg = format!("{decoded:?}");
            let tok_str = std::str::from_utf8(tok)?;
            assert!(
                !dbg.contains(tok_str),
                "Debug output leaked token for '{label}'"
            );
        }
    }
    Ok(())
}

#[test]
fn decode_refuses_every_invalid_auth_token_without_dropping_or_truncating() -> TestResult {
    let codec = ProtobufAttributesCodec::CURRENT;
    let id = v7(0x0190_e4c3_1a2b, 7);
    let reply = make_uri("vcu-caller", 0x10A, 1, 0)?;
    let method = make_uri("vcu-svc", 0x20B, 1, 5)?;
    let base_request = UAttributesRef::request_typed(
        id,
        ReplyAddress::new(&reply)?,
        MethodAddress::new(&method)?,
        TtlMs::new(2_000).ok_or("non-zero ttl")?,
    )?;

    // 1. Valid UTF-8 tokens that violate QM `AuthToken` rules (empty, control chars,
    //    Unicode bidi controls, surrounding ASCII/Unicode whitespace).
    let invalid_utf8_tokens: &[(&str, &[u8])] = &[
        ("empty", b""),
        ("nul", b"abc\x00def"),
        ("newline", b"abc\ndef"),
        ("cr", b"abc\rdef"),
        ("tab", b"abc\tdef"),
        ("unit_separator", b"abc\x1fdef"),
        ("del", b"abc\x7fdef"),
        ("c1_control_80", "abc\u{0080}def".as_bytes()),
        ("c1_nel_85", "abc\u{0085}def".as_bytes()),
        ("c1_control_9f", "abc\u{009F}def".as_bytes()),
        ("line_separator", "abc\u{2028}def".as_bytes()),
        ("paragraph_separator", "abc\u{2029}def".as_bytes()),
        ("bidi_lre", "abc\u{202A}def".as_bytes()),
        ("bidi_rlo", "abc\u{202E}def".as_bytes()),
        ("bidi_lri", "abc\u{2066}def".as_bytes()),
        ("bidi_pdi", "abc\u{2069}def".as_bytes()),
        ("bidi_lrm", "abc\u{200E}def".as_bytes()),
        ("bidi_rlm", "abc\u{200F}def".as_bytes()),
        ("bidi_alm", "abc\u{061C}def".as_bytes()),
        ("leading_space", b" token"),
        ("trailing_space", b"token "),
        ("both_spaces", b" token "),
        ("leading_nbsp", "\u{00A0}token".as_bytes()),
        ("trailing_ideographic_space", "token\u{3000}".as_bytes()),
    ];

    for &(label, bad_tok) in invalid_utf8_tokens {
        let header = base_request.clone().with_token(bad_tok);
        let wire = encode_core_ref(&header)?;
        let err = match codec.decode(&wire) {
            Ok(_) => return Err(format!("invalid token '{label}' MUST be refused").into()),
            Err(err) => err,
        };
        assert_eq!(
            err.canonical_code(),
            Some(UCode::InvalidArgument),
            "unexpected status code for '{label}': {err}"
        );
    }

    // 2. Oversized token (`MAX_TOKEN_BYTES + 1 = 4097`): MUST be refused, NEVER truncated.
    let too_long_token = vec![b'a'; MAX_TOKEN_BYTES.saturating_add(1)];
    let header_too_long = base_request.clone().with_token(&too_long_token);
    let wire_too_long = encode_core_ref(&header_too_long)?;
    let err = match codec.decode(&wire_too_long) {
        Ok(_) => return Err("4097-byte token MUST be refused, never truncated".into()),
        Err(err) => err,
    };
    assert_eq!(err.canonical_code(), Some(UCode::ResourceExhausted));

    // 3. Invalid UTF-8 bytes in field 10 (`token`) appended directly on wire.
    let base_wire = encode_core_ref(&base_request)?;
    for &(label, raw_field10) in &[
        ("invalid_ff_fe", &[0x52u8, 0x02, 0xFF, 0xFE][..]),
        ("overlong_nul", &[0x52u8, 0x02, 0xC0, 0x80][..]),
        ("utf16_surrogate", &[0x52u8, 0x03, 0xED, 0xA0, 0x80][..]),
    ] {
        let mut wire = base_wire.clone();
        wire.extend_from_slice(raw_field10);
        let err = match codec.decode(&wire) {
            Ok(_) => return Err(format!("non-UTF-8 token '{label}' MUST be refused").into()),
            Err(err) => err,
        };
        assert_eq!(err.canonical_code(), Some(UCode::InvalidArgument));
    }

    // 4. Valid AuthToken attached to non-Request headers (`Publish`, `Notification`, `Response`)
    //    MUST be refused fail-closed on decode (never silently dropped).
    let topic = make_uri("vcu-1", 0x10AB, 1, 0x8001)?;
    let pub_with_token =
        UAttributesRef::publish(id, TopicAddress::new(&topic)?)?.with_token(b"valid-token");
    assert_eq!(
        codec
            .decode(&encode_core_ref(&pub_with_token)?)
            .err()
            .and_then(|err| err.canonical_code()),
        Some(UCode::InvalidArgument)
    );

    let notif_with_token =
        UAttributesRef::notification(id, TopicAddress::new(&topic)?, ReplyAddress::new(&reply)?)?
            .with_token(b"valid-token");
    assert_eq!(
        codec
            .decode(&encode_core_ref(&notif_with_token)?)
            .err()
            .and_then(|err| err.canonical_code()),
        Some(UCode::InvalidArgument)
    );

    let resp_with_token = UAttributesRef::response(v7(0x0190_e4c3_1a2d, 2), &base_request)?
        .with_token(b"valid-token");
    assert_eq!(
        codec
            .decode(&encode_core_ref(&resp_with_token)?)
            .err()
            .and_then(|err| err.canonical_code()),
        Some(UCode::InvalidArgument)
    );
    Ok(())
}

#[test]
fn encode_refuses_invalid_headers_and_packed_adapter_without_mutating_output() -> TestResult {
    let id = v7(0x0190_e4c3_1a2b, 11);
    let topic = make_uri("vcu-1", 0x10AB, 1, 0x8001)?;
    let reply = make_uri("vcu-2", 0x20CD, 1, 0)?;
    let method = make_uri("vcu-3", 0x30EF, 1, 7)?;

    let sentinel = vec![0xAAu8, 0xBB, 0xCC, 0xDD];

    // 1. PackedAdapter refuses encode fail-closed with UNIMPLEMENTED, leaving `out` untouched.
    let valid_pub = UAttributes::publish(id, topic)?;
    let mut out = sentinel.clone();
    let err = match ProtobufAttributesCodec::PACKED_ADAPTER.encode(&valid_pub, &mut out) {
        Ok(()) => return Err("PackedAdapter must refuse encode".into()),
        Err(err) => err,
    };
    assert_eq!(err.canonical_code(), Some(UCode::Unimplemented));
    assert_eq!(out, sentinel);

    // 2. Mutated invalid QM headers are refused atomically before modifying `out`.
    let tok = AuthToken::try_new(b"valid-secret")?;
    let invalid_headers = [
        ("publish_with_token", valid_pub.clone().with_token(tok)),
        (
            "publish_with_commstatus",
            valid_pub.clone().with_commstatus(UCode::Ok),
        ),
        (
            "publish_with_bad_traceparent",
            valid_pub
                .clone()
                .with_traceparent(b"not-a-w3c-traceparent")?,
        ),
        (
            "publish_with_non_utf8_traceparent",
            valid_pub.with_traceparent([0xFFu8, 0xFE])?,
        ),
        (
            "request_zero_ttl",
            UAttributes::request(id, reply.clone(), method.clone(), 1_000)?.with_ttl(0),
        ),
        (
            "request_low_priority",
            UAttributes::request(id, reply, method, 1_000)?.with_priority(UPriority::CS1),
        ),
    ];

    for (label, bad_header) in invalid_headers {
        let mut buf = sentinel.clone();
        let err = match ProtobufAttributesCodec::CURRENT.encode(&bad_header, &mut buf) {
            Ok(()) => return Err(format!("invalid header '{label}' must fail encode").into()),
            Err(err) => err,
        };
        assert_eq!(
            err.canonical_code(),
            Some(UCode::InvalidArgument),
            "status for '{label}': {err}"
        );
        assert_eq!(
            buf, sentinel,
            "output buffer mutated on error for '{label}'"
        );
    }
    Ok(())
}

#[test]
fn decode_enforces_wire_structural_bounds_and_packed_adapter_migration() -> TestResult {
    let codec = ProtobufAttributesCodec::CURRENT;

    // Empty wire message lacks required type/id/source.
    assert_eq!(
        codec.decode(&[]).err().and_then(|e| e.canonical_code()),
        Some(UCode::InvalidArgument)
    );

    // Malformed protobuf tag 0.
    assert_eq!(
        codec.decode(&[0x00]).err().and_then(|e| e.canonical_code()),
        Some(UCode::InvalidArgument)
    );

    // Out-of-range varint (`payload_encoding_id = 65536`).
    assert_eq!(
        codec
            .decode(&[0x60, 0x80, 0x80, 0x04])
            .err()
            .and_then(|e| e.canonical_code()),
        Some(UCode::OutOfRange)
    );

    // GD-1 unknown group depth 65 exceeds limit (`RESOURCE_EXHAUSTED`).
    let mut g65 = vec![0x6Bu8; 65];
    g65.extend(std::iter::repeat_n(0x6Cu8, 65));
    assert_eq!(
        codec.decode(&g65).err().and_then(|e| e.canonical_code()),
        Some(UCode::ResourceExhausted)
    );

    // Unknown UMessageType (99) refused fail-closed.
    assert_eq!(
        codec
            .decode(&[0x10, 99])
            .err()
            .and_then(|e| e.canonical_code()),
        Some(UCode::InvalidArgument)
    );

    // Oversized traceparent (`MAX_TRACEPARENT_LEN + 1 = 4097`) refused (`RESOURCE_EXHAUSTED`).
    let id = v7(0x0190_e4c3_1a2b, 55);
    let topic = make_uri("vcu-1", 0x10AB, 1, 0x8001)?;
    let mut long_trace = b"01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-".to_vec();
    long_trace.resize(MAX_TRACEPARENT_LEN.saturating_add(1), b'x');
    let pub_long_trace =
        UAttributesRef::publish(id, TopicAddress::new(&topic)?)?.with_traceparent(&long_trace);
    assert_eq!(
        codec
            .decode(&encode_core_ref(&pub_long_trace)?)
            .err()
            .and_then(|e| e.canonical_code()),
        Some(UCode::ResourceExhausted)
    );

    // Non-v7 UUID id refused fail-closed.
    let v4 = UUID::from_words(0x0190_e4c3_1a2b_4c3d, 0x8e4f_5a6b_7c8d_9e0f);
    let mut bad_uuid = UAttributesRef::empty();
    bad_uuid.id = Some(v4);
    bad_uuid.kind = Some(UMessageType::Publish);
    bad_uuid.source = Some(&topic);
    assert_eq!(
        codec
            .decode(&encode_core_ref(&bad_uuid)?)
            .err()
            .and_then(|e| e.canonical_code()),
        Some(UCode::InvalidArgument)
    );

    // Stage-5 PackedAdapter decode -> valid QM `UAttributes` -> canonical `CURRENT` re-encode.
    let mut id_wire = [0u8; 20];
    let id_len = up_wire_protobuf_core::encode_uuid(&id, &mut id_wire)?;
    let mut stage5 = Vec::new();
    stage5.push(0x0A); // field 1: id
    stage5.push(u8::try_from(id_len)?);
    stage5.extend_from_slice(id_wire.get(..id_len).ok_or("uuid slice")?);
    stage5.extend_from_slice(&[0x10, 0x01]); // field 2: type = Publish
    // field 3: source under PackedAdapter: authority="vcu", packed ue_id=0x0002_0001, major=1, res=0x8001
    let packed_source = [
        0x0A, 0x03, b'v', b'c', b'u', // authority="vcu"
        0x10, 0x81, 0x80, 0x08, // packed ue_id = (2 << 16) | 1
        0x18, 0x01, // major = 1
        0x20, 0x81, 0x80, 0x02, // resource = 0x8001
    ];
    stage5.push(0x1A);
    stage5.push(u8::try_from(packed_source.len())?);
    stage5.extend_from_slice(&packed_source);

    let decoded = ProtobufAttributesCodec::PACKED_ADAPTER.decode(&stage5)?;
    assert_eq!(decoded.id(), id);
    assert_eq!(decoded.kind(), UMessageType::Publish);
    assert_eq!(decoded.source(), &make_uri("vcu", 1, 2, 0x8001)?);

    let mut canonical = Vec::new();
    codec.encode(&decoded, &mut canonical)?;
    assert_eq!(codec.decode(&canonical), Ok(decoded));
    Ok(())
}

fn append_wire_string_field(out: &mut Vec<u8>, tag_byte: u8, bytes: &[u8]) -> TestResult {
    out.push(tag_byte);
    let len = u64::try_from(bytes.len())?;
    let (varint, vlen) = up_wire_protobuf_core::write_varint(len);
    out.extend_from_slice(varint.get(..vlen).ok_or("varint slice")?);
    out.extend_from_slice(bytes);
    Ok(())
}

#[test]
fn decode_preserves_capacity_resource_exhausted_and_rejected_credential_paths() -> TestResult {
    let codec = ProtobufAttributesCodec::CURRENT;
    let id = v7(0x0190_e4c3_1a2b, 77);
    let reply = make_uri("vcu-caller", 0x10A, 1, 0)?;
    let method = make_uri("vcu-svc", 0x20B, 1, 5)?;
    let topic = make_uri("vcu-1", 0x10AB, 1, 0x8001)?;
    let base_request = UAttributesRef::request_typed(
        id,
        ReplyAddress::new(&reply)?,
        MethodAddress::new(&method)?,
        TtlMs::new(5_000).ok_or("non-zero ttl")?,
    )?;
    let base_wire = encode_core_ref(&base_request)?;

    // 1. Exact 4,096-byte token and traceparent boundaries succeed and round-trip.
    let exact_token = vec![b't'; MAX_TOKEN_BYTES];
    let mut exact_trace = b"01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-".to_vec();
    exact_trace.resize(MAX_TRACEPARENT_LEN, b'z');
    let exact_req = base_request
        .clone()
        .with_token(&exact_token)
        .with_traceparent(&exact_trace);
    let exact_wire = encode_core_ref(&exact_req)?;
    let decoded_exact = codec.decode(&exact_wire)?;
    assert_eq!(decoded_exact.token(), Some(exact_token.as_slice()));
    assert_eq!(decoded_exact.traceparent(), Some(exact_trace.as_slice()));
    let mut reencoded_exact = Vec::new();
    codec.encode(&decoded_exact, &mut reencoded_exact)?;
    assert_eq!(reencoded_exact, exact_wire);

    // 2. Oversized (4,097-byte) token returns `RESOURCE_EXHAUSTED` before hosted import, even when
    //    the token bytes also violate AuthToken policy or appear on a non-Request header.
    let mut oversized_policy_bad_token = b"bad\ntoken".to_vec();
    oversized_policy_bad_token.resize(MAX_TOKEN_BYTES.saturating_add(1), b'x');
    let req_oversized_bad = base_request.clone().with_token(&oversized_policy_bad_token);
    assert_eq!(
        codec
            .decode(&encode_core_ref(&req_oversized_bad)?)
            .err()
            .and_then(|err| err.canonical_code()),
        Some(UCode::ResourceExhausted)
    );

    let pub_oversized_token = UAttributesRef::publish(id, TopicAddress::new(&topic)?)?
        .with_token(&oversized_policy_bad_token);
    assert_eq!(
        codec
            .decode(&encode_core_ref(&pub_oversized_token)?)
            .err()
            .and_then(|err| err.canonical_code()),
        Some(UCode::ResourceExhausted)
    );

    // 3. Oversized (4,097-byte) traceparent returns `RESOURCE_EXHAUSTED` before hosted import,
    //    even if syntactically invalid W3C traceparent.
    let oversized_bad_trace = vec![b'x'; MAX_TRACEPARENT_LEN.saturating_add(1)];
    let pub_oversized_bad_trace = UAttributesRef::publish(id, TopicAddress::new(&topic)?)?
        .with_traceparent(&oversized_bad_trace);
    assert_eq!(
        codec
            .decode(&encode_core_ref(&pub_oversized_bad_trace)?)
            .err()
            .and_then(|err| err.canonical_code()),
        Some(UCode::ResourceExhausted)
    );

    // 4. Repeated field 10 (`token`) follows protobuf last-value-wins semantics after per-occurrence
    //    strict UTF-8 checks:
    //    (a) oversized or policy-invalid earlier token superseded by valid final token succeeds.
    let mut superseded_oversized = base_wire.clone();
    append_wire_string_field(&mut superseded_oversized, 0x52, &oversized_policy_bad_token)?;
    append_wire_string_field(&mut superseded_oversized, 0x52, b"Bearer final.valid.token")?;
    let decoded_superseded = codec.decode(&superseded_oversized)?;
    assert_eq!(
        decoded_superseded.token(),
        Some(&b"Bearer final.valid.token"[..])
    );

    //    (b) valid earlier token superseded by policy-invalid final token fails with INVALID_ARGUMENT.
    let mut final_invalid = base_wire.clone();
    append_wire_string_field(&mut final_invalid, 0x52, b"Bearer first.valid.token")?;
    append_wire_string_field(&mut final_invalid, 0x52, b"bad\nfinal")?;
    assert_eq!(
        codec
            .decode(&final_invalid)
            .err()
            .and_then(|err| err.canonical_code()),
        Some(UCode::InvalidArgument)
    );

    //    (c) valid earlier token superseded by 4,097-byte final token fails with RESOURCE_EXHAUSTED.
    let mut final_oversized = base_wire.clone();
    append_wire_string_field(&mut final_oversized, 0x52, b"Bearer first.valid.token")?;
    append_wire_string_field(&mut final_oversized, 0x52, &oversized_policy_bad_token)?;
    assert_eq!(
        codec
            .decode(&final_oversized)
            .err()
            .and_then(|err| err.canonical_code()),
        Some(UCode::ResourceExhausted)
    );

    //    (d) invalid UTF-8 earlier token is still refused fail-closed even when superseded.
    let mut invalid_utf8_then_valid = base_wire;
    append_wire_string_field(&mut invalid_utf8_then_valid, 0x52, &[0xFF, 0xFE])?;
    append_wire_string_field(&mut invalid_utf8_then_valid, 0x52, b"Bearer valid.after")?;
    assert_eq!(
        codec
            .decode(&invalid_utf8_then_valid)
            .err()
            .and_then(|err| err.canonical_code()),
        Some(UCode::InvalidArgument)
    );

    // 5. PackedAdapter decode enforces identical rejected-credential and 4,096-byte bounds.
    let mut id_wire = [0u8; 20];
    let id_len = up_wire_protobuf_core::encode_uuid(&id, &mut id_wire)?;
    let mut packed_req_base = Vec::new();
    packed_req_base.push(0x0A); // id
    packed_req_base.push(u8::try_from(id_len)?);
    packed_req_base.extend_from_slice(id_wire.get(..id_len).ok_or("uuid slice")?);
    packed_req_base.extend_from_slice(&[0x10, 0x03]); // type = Request (3)
    let packed_reply = [
        0x0A, 0x03, b'v', b'c', b'u', // authority="vcu"
        0x10, 0x81, 0x80, 0x08, // packed ue_id
        0x18, 0x01, // major = 1
        0x20, 0x00, // resource = 0 (ReplyAddress)
    ];
    packed_req_base.push(0x1A); // source
    packed_req_base.push(u8::try_from(packed_reply.len())?);
    packed_req_base.extend_from_slice(&packed_reply);
    let packed_method = [
        0x0A, 0x03, b's', b'v', b'c', // authority="svc"
        0x10, 0x82, 0x80, 0x08, // packed ue_id
        0x18, 0x01, // major = 1
        0x20, 0x07, // resource = 7 (MethodAddress)
    ];
    packed_req_base.push(0x22); // sink
    packed_req_base.push(u8::try_from(packed_method.len())?);
    packed_req_base.extend_from_slice(&packed_method);
    packed_req_base.extend_from_slice(&[0x28, 0x05]); // priority = CS4 (5)
    packed_req_base.extend_from_slice(&[0x30, 0xE8, 0x07]); // ttl = 1000

    let mut packed_bad_tok = packed_req_base.clone();
    append_wire_string_field(&mut packed_bad_tok, 0x52, b"bad\ntoken")?;
    assert_eq!(
        ProtobufAttributesCodec::PACKED_ADAPTER
            .decode(&packed_bad_tok)
            .err()
            .and_then(|err| err.canonical_code()),
        Some(UCode::InvalidArgument)
    );

    let mut packed_over_tok = packed_req_base;
    append_wire_string_field(&mut packed_over_tok, 0x52, &oversized_policy_bad_token)?;
    assert_eq!(
        ProtobufAttributesCodec::PACKED_ADAPTER
            .decode(&packed_over_tok)
            .err()
            .and_then(|err| err.canonical_code()),
        Some(UCode::ResourceExhausted)
    );
    Ok(())
}

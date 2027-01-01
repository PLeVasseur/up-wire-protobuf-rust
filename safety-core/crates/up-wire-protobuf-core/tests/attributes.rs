// SPDX-License-Identifier: Apache-2.0
//! Unit and conformance tests for `UAttributes` and `UMessage` protobuf codecs
//! against `UPProtocol.Spec.Wires.Protobuf` (`v0.12.1`).

use up_core::attributes::{
    EncodingId, MethodAddress, ReplyAddress, TopicAddress, UAttributesError, UAttributesRef,
    UAttributesValidationError, UMessage, UMessageType, UPriority,
};
use up_core::time::TtlMs;
use up_core::{AuthorityName, EntityId, UCode, UStatusCode, UUri, UUID};
use up_wire_protobuf_core::{
    decode_uattributes, decode_umessage, encode_uattributes, encode_umessage, DecodeError,
    EncodeError, UriDescriptor,
};

fn v7(ts: u64, seq: u64) -> UUID {
    UUID::from_words((ts << 16) | 0x7000, 0x8000_0000_0000_0000 | seq)
}

fn topic_uri(auth: &str, type_id: u16, inst: u16, res: u16) -> UUri {
    let host = match AuthorityName::from_utf8_bytes(auth.as_bytes()) {
        Ok(h) => h,
        Err(_) => AuthorityName::empty(),
    };
    UUri::from_packed_fields(host, EntityId::from_parts(type_id, inst), 1, res)
}

fn reply_uri(auth: &str, type_id: u16, inst: u16) -> UUri {
    topic_uri(auth, type_id, inst, 0)
}

fn method_uri(auth: &str, type_id: u16, inst: u16, res: u16) -> UUri {
    topic_uri(auth, type_id, inst, res)
}

#[test]
fn round_trips_all_four_message_types_and_optional_fields(
) -> Result<(), Box<dyn core::error::Error>> {
    let id = v7(0x0190_e4c3_1a2b, 1);
    let req_id = v7(0x0190_e4c3_1a00, 2);
    let topic = topic_uri("vcu-1", 0x10AB, 1, 0x8001);
    let reply = reply_uri("vcu-2", 0x20CD, 3);
    let method = method_uri("vcu-3", 0x30EF, 2, 0x0007);
    let pub_sink = UUri::new(
        "remote-ecu".parse().expect("valid host"),
        EntityId::from_parts(0xFFFF, 0xFFFF),
        0xFF,
        0xFFFF,
    )
    .expect("valid authority sink");
    let trace = b"00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01";
    let token = b"bearer.jwt.token";

    // 1. Publish with optional sink, priority, ttl, traceparent, payload_format
    let publish = UAttributesRef::publish(id, TopicAddress::new(&topic)?)?
        .with_sink(&pub_sink)
        .with_priority(UPriority::CS2)
        .with_ttl(5_000)
        .with_traceparent(trace)
        .with_encoding(EncodingId(2));
    assert_eq!(publish.validate(true), Ok(()));

    // 2. Notification with required sink and no payload
    let notification =
        UAttributesRef::notification(id, TopicAddress::new(&topic)?, ReplyAddress::new(&reply)?)?
            .with_priority(UPriority::CS3)
            .with_ttl(1_000);
    assert_eq!(notification.validate(false), Ok(()));

    // 3. Request with permission_level, token, CS5 priority, positive TTL, traceparent
    let request = UAttributesRef::request_typed(
        id,
        ReplyAddress::new(&reply)?,
        MethodAddress::new(&method)?,
        TtlMs::new(10_000).expect("positive ttl"),
    )?
    .with_priority(UPriority::CS5)
    .with_permission_level(7)
    .with_token(token)
    .with_traceparent(trace)
    .with_encoding(EncodingId(1));
    assert_eq!(request.validate(true), Ok(()));

    // 4. Response with reqid, commstatus, priority, payload_format
    let response = UAttributesRef::response(v7(0x0190_e4c3_1a2c, 9), &request)?
        .with_commstatus(UStatusCode::from_code(UCode::DeadlineExceeded))
        .with_encoding(EncodingId(2));
    assert_eq!(response.validate(true), Ok(()));

    // Extra raw header exercising every field simultaneously (including negative commstatus/priority)
    let mut raw_all = UAttributesRef::empty();
    raw_all.id = Some(id);
    raw_all.kind = Some(UMessageType::Response);
    raw_all.source = Some(&method);
    raw_all.sink = Some(&reply);
    raw_all.priority = -5;
    raw_all.ttl = u32::MAX;
    raw_all.permission_level = Some(0);
    raw_all.commstatus = Some(UStatusCode::from_raw(-16));
    raw_all.request_id = Some(req_id);
    raw_all.token = Some(b"");
    raw_all.traceparent = Some(b"");
    raw_all.encoding = Some(EncodingId::CONTRACT);

    for (header, payload) in [
        (&publish, Some(&b"\x01\x02\x03"[..])),
        (&notification, None),
        (&request, Some(&b"req-body"[..])),
        (&response, Some(&b""[..])),
        (&raw_all, Some(&[0xFF, 0x00, 0xFE][..])),
    ] {
        let mut abuf = [0xA5u8; 512];
        let alen = encode_uattributes(header, &mut abuf)?;
        assert!(abuf[alen..].iter().all(|&b| b == 0xA5));
        let dec = decode_uattributes(UriDescriptor::Current, &abuf[..alen])?;
        assert_eq!(dec.as_attributes_ref(), Ok(header.clone()));
        assert_eq!(dec.id(), header.id);
        assert_eq!(dec.kind(), Ok(header.kind));
        assert_eq!(dec.source(), header.source);
        assert_eq!(dec.sink(), header.sink);
        assert_eq!(dec.priority(), header.priority);
        assert_eq!(dec.ttl(), header.ttl);
        assert_eq!(dec.permission_level(), header.permission_level);
        assert_eq!(dec.commstatus(), header.commstatus);
        assert_eq!(dec.request_id(), header.request_id);
        assert_eq!(dec.token_bytes(), header.token);
        assert_eq!(dec.traceparent_bytes(), header.traceparent);
        assert_eq!(dec.encoding(), header.encoding);

        let msg = UMessage::new(header.clone(), payload);
        let mut mbuf = [0x5Au8; 640];
        let mlen = encode_umessage(&msg, &mut mbuf)?;
        assert!(mbuf[mlen..].iter().all(|&b| b == 0x5A));
        let mdec = decode_umessage(UriDescriptor::Current, &mbuf[..mlen])?;
        assert_eq!(mdec.as_umessage(), Ok(msg));
        assert_eq!(mdec.payload(), payload);
    }
    Ok(())
}

#[test]
fn explicit_vs_implicit_presence_matches_lean_spec() -> Result<(), Box<dyn core::error::Error>> {
    // Empty UAttributes encodes to 0 bytes; empty UMessage encodes to 0 bytes.
    let empty = UAttributesRef::empty();
    assert_eq!(encode_uattributes(&empty, &mut []), Ok(0));
    assert_eq!(encode_umessage(&UMessage::empty(), &mut []), Ok(0));
    assert_eq!(
        encode_umessage(&UMessage::new(empty.clone(), None), &mut []),
        Ok(0)
    );

    // Present empty payload with empty attributes emits ONLY field 2 (`0x12, 0x00`), omitting field 1.
    let mut out = [0u8; 8];
    let len = encode_umessage(&UMessage::new(empty.clone(), Some(&[])), &mut out)?;
    assert_eq!(&out[..len], &[0x12, 0x00]);
    let dec_msg = decode_umessage(UriDescriptor::Current, &out[..len])?;
    assert_eq!(dec_msg.attributes().as_attributes_ref(), Ok(empty.clone()));
    assert_eq!(dec_msg.payload(), Some(&b""[..]));
    let dec_absent = decode_umessage(UriDescriptor::Current, &[])?;
    assert_eq!(dec_absent.payload(), None);
    assert_ne!(dec_msg, dec_absent);

    // Explicit zero/empty optional fields on UAttributes are preserved on wire.
    let zero_uri = UUri::from_packed_fields(AuthorityName::empty(), EntityId::from_packed(0), 0, 0);
    let mut explicit_zeros = UAttributesRef::empty();
    explicit_zeros.id = Some(UUID::NIL);
    explicit_zeros.source = Some(&zero_uri);
    explicit_zeros.sink = Some(&zero_uri);
    explicit_zeros.permission_level = Some(0);
    explicit_zeros.commstatus = Some(UStatusCode::OK);
    explicit_zeros.request_id = Some(UUID::NIL);
    explicit_zeros.token = Some(b"");
    explicit_zeros.traceparent = Some(b"");
    explicit_zeros.encoding = Some(EncodingId(0));

    let mut wire = [0u8; 64];
    let wlen = encode_uattributes(&explicit_zeros, &mut wire)?;
    assert_eq!(
        &wire[..wlen],
        &[
            0x0A, 0x00, // field 1: id = NIL (empty submessage)
            0x1A, 0x00, // field 3: source = empty UUri
            0x22, 0x00, // field 4: sink = empty UUri
            0x38, 0x00, // field 7: permission_level = 0
            0x40, 0x00, // field 8: commstatus = 0 (OK)
            0x4A, 0x00, // field 9: reqid = NIL
            0x52, 0x00, // field 10: token = ""
            0x5A, 0x00, // field 11: traceparent = ""
            0x60, 0x00, // field 12: encoding = 0
        ]
    );
    let dec = decode_uattributes(UriDescriptor::Current, &wire[..wlen])?;
    assert_eq!(dec.as_attributes_ref(), Ok(explicit_zeros));
    assert_eq!(dec.token(), Some(""));
    assert_eq!(dec.traceparent(), Some(""));
    Ok(())
}

#[test]
fn submessage_merging_across_fragments_and_packed_adapter() -> Result<(), DecodeError> {
    // Merge UUID `id` (field 1) and `reqid` (field 9) across two fragments each:
    // frag 1 sets msb=1, frag 2 sets lsb=2.
    let id_frag1 = [0x0A, 0x09, 0x09, 1, 0, 0, 0, 0, 0, 0, 0];
    let id_frag2 = [0x0A, 0x09, 0x11, 2, 0, 0, 0, 0, 0, 0, 0];
    let req_frag1 = [0x4A, 0x09, 0x09, 3, 0, 0, 0, 0, 0, 0, 0];
    let req_frag2 = [0x4A, 0x09, 0x11, 4, 0, 0, 0, 0, 0, 0, 0];
    // Merge `source` (field 3) under PackedAdapter across two fragments:
    // frag 1: authority="vcu" + packed ue_id=0x0002_0001 + unknown field 5 skipped
    // frag 2: major=1 + resource=0x8001
    let src_frag1 = [
        0x1A, 0x0B, 0x0A, 0x03, b'v', b'c', b'u', 0x10, 0x81, 0x80, 0x08, 0x28, 0x01,
    ];
    let src_frag2 = [0x1A, 0x06, 0x18, 0x01, 0x20, 0x81, 0x80, 0x02]; // major=1, resource=0x8001
                                                                      // Merge `sink` (field 4) under PackedAdapter in one fragment: empty auth, packed 0x0001_0005, major 2, resource 0
    let sink_packed = [
        0x22, 0x0A, 0x0A, 0x00, 0x10, 0x85, 0x80, 0x04, 0x18, 0x02, 0x20, 0x00,
    ];

    let mut attr_wire = Vec::new();
    attr_wire.extend_from_slice(&id_frag1);
    attr_wire.extend_from_slice(&[0x10, 0x04]); // Notification
    attr_wire.extend_from_slice(&src_frag1);
    attr_wire.extend_from_slice(&sink_packed);
    attr_wire.extend_from_slice(&req_frag1);
    attr_wire.extend_from_slice(&id_frag2);
    attr_wire.extend_from_slice(&src_frag2);
    attr_wire.extend_from_slice(&req_frag2);

    let dec = decode_uattributes(UriDescriptor::PackedAdapter, &attr_wire)?;
    assert_eq!(dec.id(), Some(UUID::from_words(1, 2)));
    assert_eq!(dec.request_id(), Some(UUID::from_words(3, 4)));
    assert_eq!(dec.kind(), Ok(Some(UMessageType::Notification)));
    let expected_src = topic_uri("vcu", 1, 2, 0x8001);
    let expected_sink =
        UUri::from_packed_fields(AuthorityName::empty(), EntityId::from_parts(5, 1), 2, 0);
    assert_eq!(dec.source(), Some(&expected_src));
    assert_eq!(dec.sink(), Some(&expected_sink));

    // Also test UMessage splitting attributes across TWO field-1 blocks!
    let mut msg_wire = Vec::new();
    // Block 1: id_frag1 + type=Publish + src_frag1 + token="tok"
    let mut blk1 = Vec::new();
    blk1.extend_from_slice(&id_frag1);
    blk1.extend_from_slice(&[0x10, 0x01]);
    blk1.extend_from_slice(&src_frag1);
    blk1.extend_from_slice(&[0x52, 0x03, b't', b'o', b'k']);
    msg_wire.push(0x0A);
    msg_wire.push(u8::try_from(blk1.len()).expect("short"));
    msg_wire.extend_from_slice(&blk1);
    // Payload field 2 interleaved between attributes fragments
    msg_wire.extend_from_slice(&[0x12, 0x02, 0xDE, 0xAD]);
    // Block 2: id_frag2 + src_frag2 + ttl=42 + encoding=2
    let mut blk2 = Vec::new();
    blk2.extend_from_slice(&id_frag2);
    blk2.extend_from_slice(&src_frag2);
    blk2.extend_from_slice(&[0x30, 42, 0x60, 0x02]);
    msg_wire.push(0x0A);
    msg_wire.push(u8::try_from(blk2.len()).expect("short"));
    msg_wire.extend_from_slice(&blk2);

    let mdec = decode_umessage(UriDescriptor::PackedAdapter, &msg_wire)?;
    assert_eq!(mdec.attributes().id(), Some(UUID::from_words(1, 2)));
    assert_eq!(mdec.attributes().kind(), Ok(Some(UMessageType::Publish)));
    assert_eq!(mdec.attributes().source(), Some(&expected_src));
    assert_eq!(mdec.attributes().ttl(), 42);
    assert_eq!(mdec.attributes().token(), Some("tok"));
    assert_eq!(mdec.attributes().encoding(), Some(EncodingId(2)));
    assert_eq!(mdec.payload(), Some(&[0xDE, 0xAD][..]));

    // Incomplete PackedAdapter nested URI fails closed even after merging.
    assert_eq!(
        decode_uattributes(UriDescriptor::PackedAdapter, &src_frag1),
        Err(DecodeError::Malformed)
    );
    Ok(())
}

#[test]
fn per_occurrence_width_checks_and_open_enums() -> Result<(), DecodeError> {
    // Open unknown type (field 2 = 99) and negative type (-1) decode raw,
    // then `as_attributes_ref()` rejects with `UnknownMessageType`.
    let unknown_kind = decode_uattributes(UriDescriptor::Current, &[0x10, 99])?;
    assert_eq!(unknown_kind.kind_raw(), 99);
    assert_eq!(
        unknown_kind.kind(),
        Err(UAttributesError::UnknownMessageType)
    );
    assert_eq!(
        unknown_kind.as_attributes_ref(),
        Err(UAttributesError::UnknownMessageType)
    );

    let neg_kind = decode_uattributes(
        UriDescriptor::Current,
        &[
            0x10, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x01,
        ],
    )?;
    assert_eq!(neg_kind.kind_raw(), -1);
    assert_eq!(neg_kind.kind(), Err(UAttributesError::UnknownMessageType));

    // `payload_encoding_id` (field 12): 65536 followed by valid 2 MUST be rejected (`OutOfRange`)!
    let bad_enc_then_good = [0x60, 0x80, 0x80, 0x04, 0x60, 0x02];
    assert_eq!(
        decode_uattributes(UriDescriptor::Current, &bad_enc_then_good),
        Err(DecodeError::OutOfRange)
    );
    // Max valid encoding 65535 decodes cleanly.
    let max_enc = decode_uattributes(UriDescriptor::Current, &[0x60, 0xFF, 0xFF, 0x03])?;
    assert_eq!(max_enc.encoding(), Some(EncodingId(0xFFFF)));

    // Nested `source` fragment with over-wide `ue_type_id` (65536) followed by valid fragment
    // MUST fail closed (`umessage_fragment_width_rejected` in `Protobuf.lean`)!
    let bad_src_frag = [0x1A, 0x04, 0x10, 0x80, 0x80, 0x04];
    let ok_src_frag = [0x1A, 0x02, 0x10, 0x01];
    let mut combined = Vec::new();
    combined.extend_from_slice(&bad_src_frag);
    combined.extend_from_slice(&ok_src_frag);
    assert_eq!(
        decode_uattributes(UriDescriptor::Current, &combined),
        Err(DecodeError::OutOfRange)
    );
    // Same wrapped inside two UMessage field-1 fragments:
    let mut msg_bad = Vec::new();
    msg_bad.push(0x0A);
    msg_bad.push(u8::try_from(bad_src_frag.len()).expect("short"));
    msg_bad.extend_from_slice(&bad_src_frag);
    msg_bad.push(0x0A);
    msg_bad.push(u8::try_from(ok_src_frag.len()).expect("short"));
    msg_bad.extend_from_slice(&ok_src_frag);
    assert_eq!(
        decode_umessage(UriDescriptor::Current, &msg_bad),
        Err(DecodeError::OutOfRange)
    );

    // Non-v7 UUID decodes raw on wire (matching `readWords`), then `UAttributesRef::validate` rejects it.
    let v4 = UUID::from_words(0x0190_e4c3_1a2b_4c3d, 0x8e4f_5a6b_7c8d_9e0f);
    let topic = topic_uri("vcu-1", 0x10AB, 1, 0x8001);
    let mut hdr = UAttributesRef::empty();
    hdr.id = Some(v4);
    hdr.kind = Some(UMessageType::Publish);
    hdr.source = Some(&topic);
    let mut buf = [0u8; 64];
    let len = encode_uattributes(&hdr, &mut buf).expect("encodes");
    let dec = decode_uattributes(UriDescriptor::Current, &buf[..len])?;
    assert_eq!(dec.id(), Some(v4));
    let view = dec.as_attributes_ref().expect("known kind");
    assert_eq!(
        view.validate(false),
        Err(UAttributesValidationError::InvalidId)
    );

    // Over-long authority (> 128 bytes) returns `AuthorityTooLong`, unless overwritten by a later fragment!
    let mut long_auth_attr = vec![0x1A, 0x84, 0x01, 0x0A, 0x81, 0x01];
    long_auth_attr.extend_from_slice(&[b'a'; 129]);
    assert_eq!(
        decode_uattributes(UriDescriptor::Current, &long_auth_attr),
        Err(DecodeError::AuthorityTooLong)
    );
    long_auth_attr.extend_from_slice(&[0x1A, 0x04, 0x0A, 0x02, b'o', b'k']);
    let recovered = decode_uattributes(UriDescriptor::Current, &long_auth_attr)?;
    assert_eq!(
        recovered.source().map(UUri::authority_bytes),
        Some(&b"ok"[..])
    );
    Ok(())
}

#[test]
fn rejects_malformed_varints_utf8_uuid_wrong_wire_types_and_deep_groups() {
    let malformed_cases: &[&[u8]] = &[
        // Invalid tag 0
        &[0x00],
        // Wrong wire types for every known field 1..=12
        &[0x08, 0x01], // field 1 (id) varint instead of len
        &[0x12, 0x00], // field 2 (type) len instead of varint
        &[0x18, 0x01], // field 3 (source) varint instead of len
        &[0x20, 0x01], // field 4 (sink) varint instead of len
        &[0x2A, 0x00], // field 5 (priority) len instead of varint
        &[0x32, 0x00], // field 6 (ttl) len instead of varint
        &[0x3A, 0x00], // field 7 (permission_level) len instead of varint
        &[0x42, 0x00], // field 8 (commstatus) len instead of varint
        &[0x48, 0x01], // field 9 (reqid) varint instead of len
        &[0x50, 0x01], // field 10 (token) varint instead of len
        &[0x58, 0x01], // field 11 (traceparent) varint instead of len
        &[0x62, 0x00], // field 12 (encoding) len instead of varint
        // Malformed nested UUID inside id (field 1) and reqid (field 9)
        &[0x0A, 0x02, 0x08, 0x01], // id: field 1 varint instead of fixed64
        &[0x0A, 0x04, 0x09, 1, 2, 3], // id: truncated fixed64
        &[0x4A, 0x04, 0x11, 1, 2, 3], // reqid: truncated fixed64
        // Invalid UTF-8 in token (field 10) and traceparent (field 11)
        &[0x52, 0x01, 0xFF],
        &[0x52, 0x02, 0xC0, 0x80],
        &[0x5A, 0x03, 0xED, 0xA0, 0x80],
        // Truncated varints
        &[0x10, 0x80],
        &[0x30, 0x80, 0x80],
        &[0x60, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01],
    ];
    for wire in malformed_cases {
        assert_eq!(
            decode_uattributes(UriDescriptor::Current, wire),
            Err(DecodeError::Malformed),
            "expected Malformed for {wire:02x?}"
        );
    }

    let out_of_range_cases: &[&[u8]] = &[
        // type = 2^31 (not int32)
        &[0x10, 0x80, 0x80, 0x80, 0x80, 0x08],
        // priority = 2^31
        &[0x28, 0x80, 0x80, 0x80, 0x80, 0x08],
        // ttl = 2^32
        &[0x30, 0x80, 0x80, 0x80, 0x80, 0x10],
        // permission_level = 2^32
        &[0x38, 0x80, 0x80, 0x80, 0x80, 0x10],
        // commstatus = 2^31
        &[0x40, 0x80, 0x80, 0x80, 0x80, 0x08],
        // encoding = 65536
        &[0x60, 0x80, 0x80, 0x04],
    ];
    for wire in out_of_range_cases {
        assert_eq!(
            decode_uattributes(UriDescriptor::Current, wire),
            Err(DecodeError::OutOfRange),
            "expected OutOfRange for {wire:02x?}"
        );
    }

    // UMessage wrong wire types
    assert_eq!(
        decode_umessage(UriDescriptor::Current, &[0x08, 0x01]),
        Err(DecodeError::Malformed)
    );
    assert_eq!(
        decode_umessage(UriDescriptor::Current, &[0x10, 0x01]),
        Err(DecodeError::Malformed)
    );

    // Unknown fields & balanced groups up to depth 64 skipped; depth 65 rejected with GroupDepthExceeded.
    let mut g64 = vec![0x6B; 64]; // field 13 start group (13*8 + 3 = 107 = 0x6B)
    g64.extend(core::iter::repeat_n(0x6Cu8, 64)); // field 13 end group
    g64.extend_from_slice(&[0x30, 99]); // ttl = 99
    let ok64 = decode_uattributes(UriDescriptor::Current, &g64).expect("depth 64 accepted");
    assert_eq!(ok64.ttl(), 99);

    let mut g65 = vec![0x6B; 65];
    g65.extend(core::iter::repeat_n(0x6Cu8, 65));
    assert_eq!(
        decode_uattributes(UriDescriptor::Current, &g65),
        Err(DecodeError::GroupDepthExceeded)
    );
    assert_eq!(
        decode_umessage(UriDescriptor::Current, &g65),
        Err(DecodeError::GroupDepthExceeded)
    );

    // Encode rejects invalid UTF-8 in token or traceparent atomically (leaving `out` unchanged).
    let mut bad_tok = UAttributesRef::empty();
    bad_tok.token = Some(&[0xFF, 0xFE]);
    let mut out = [0xA5u8; 64];
    assert_eq!(
        encode_uattributes(&bad_tok, &mut out),
        Err(EncodeError::InvalidUtf8)
    );
    assert!(out.iter().all(|&b| b == 0xA5));

    let mut bad_trace = UAttributesRef::empty();
    bad_trace.traceparent = Some(&[0xC0, 0x80]);
    assert_eq!(
        encode_umessage(&UMessage::new(bad_trace, Some(b"ok")), &mut out),
        Err(EncodeError::InvalidUtf8)
    );
    assert!(out.iter().all(|&b| b == 0xA5));

    // Short output buffer fails atomically for both encode_uattributes and encode_umessage.
    let mut valid = UAttributesRef::empty();
    valid.ttl = 1000;
    valid.token = Some(b"secret");
    let mut tiny = [0xA5u8; 4];
    assert_eq!(
        encode_uattributes(&valid, &mut tiny),
        Err(EncodeError::OutputTooSmall)
    );
    assert!(tiny.iter().all(|&b| b == 0xA5));
    assert_eq!(
        encode_umessage(&UMessage::new(valid, Some(b"payload")), &mut tiny),
        Err(EncodeError::OutputTooSmall)
    );
    assert!(tiny.iter().all(|&b| b == 0xA5));
}

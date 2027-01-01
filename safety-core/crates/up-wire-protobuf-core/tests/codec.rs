// SPDX-License-Identifier: Apache-2.0
//! `up_core::WireCodec` composition tests with `encode_framed`, `decode_framed`, and `NoEnvelope`.

use up_core::wire::{decode_framed, encode_framed};
use up_core::{NoEnvelope, UCode, UStatus, UStatusCode, WireCodec, UUID};
use up_wire_protobuf_core::{
    encode_status, OwnedStatus, ProtobufStatusCodec, ProtobufUuidCodec, MAX_UUID_LEN,
    PROTOBUF_WIRE_FORMAT_ID,
};

#[test]
fn uuid_codec_round_trips_via_framed_no_envelope() {
    assert_eq!(ProtobufUuidCodec.wire_format(), PROTOBUF_WIRE_FORMAT_ID);
    let id = UUID::from_words(0x0190_e4c3_1a2b_7c3d, 0x8e4f_5a6b_7c8d_9e0f);
    let mut wire = [0xA5u8; 32];
    let written = encode_framed(&ProtobufUuidCodec, &NoEnvelope, &id, &mut wire)
        .expect("v7 UUID encodes in framed buffer");
    assert_eq!(written, MAX_UUID_LEN);
    // `encode_framed` zeroes unused trailing bytes on success.
    assert!(wire
        .get(written..)
        .is_some_and(|t| t.iter().all(|b| *b == 0)));

    let mut out = UUID::NIL;
    let decoded = decode_framed(&ProtobufUuidCodec, &NoEnvelope, &wire[..written], &mut out);
    assert_eq!(decoded, Ok(()));
    assert_eq!(out, id);
}

#[test]
fn uuid_codec_rejects_nil_and_non_v7_fail_closed() {
    let valid = UUID::from_words(0x0190_e4c3_1a2b_7c3d, 0x8e4f_5a6b_7c8d_9e0f);
    let mut wire = [0xA5u8; 32];

    // Encoding UUID::NIL or v4 fails closed and wipes the output buffer.
    assert_eq!(
        encode_framed(&ProtobufUuidCodec, &NoEnvelope, &UUID::NIL, &mut wire),
        Err(UStatusCode::INVALID_ARGUMENT)
    );
    assert!(wire.iter().all(|b| *b == 0));

    let v4 = UUID::from_words(0x0190_e4c3_1a2b_4c3d, 0x8e4f_5a6b_7c8d_9e0f);
    wire.fill(0xA5);
    assert_eq!(
        encode_framed(&ProtobufUuidCodec, &NoEnvelope, &v4, &mut wire),
        Err(UStatusCode::INVALID_ARGUMENT)
    );
    assert!(wire.iter().all(|b| *b == 0));

    // Short buffer fails with RESOURCE_EXHAUSTED.
    let mut short = [0xA5u8; MAX_UUID_LEN - 1];
    assert_eq!(
        encode_framed(&ProtobufUuidCodec, &NoEnvelope, &valid, &mut short),
        Err(UStatusCode::RESOURCE_EXHAUSTED)
    );
    assert!(short.iter().all(|b| *b == 0));

    // Decoding empty bytes (UUID::NIL) fails and leaves `out` unchanged.
    let mut out = valid;
    assert_eq!(
        decode_framed(&ProtobufUuidCodec, &NoEnvelope, &[], &mut out),
        Err(UStatusCode::INVALID_ARGUMENT)
    );
    assert_eq!(out, valid);

    // Decoding malformed bytes fails and leaves `out` unchanged.
    assert_eq!(
        decode_framed(&ProtobufUuidCodec, &NoEnvelope, &[0x09, 1, 2, 3], &mut out),
        Err(UStatusCode::INVALID_ARGUMENT)
    );
    assert_eq!(out, valid);
}

#[test]
fn status_codec_round_trips_via_framed_no_envelope() {
    let codec = ProtobufStatusCodec::<32>;
    assert_eq!(codec.wire_format(), PROTOBUF_WIRE_FORMAT_ID);

    let cases = [
        OwnedStatus::<32>::EMPTY,
        OwnedStatus::<32>::from_code(UStatusCode::from_raw(-1)),
        OwnedStatus::<32>::with_message(UStatusCode::OK, Some("")).expect("empty fits"),
        OwnedStatus::<32>::with_message(UStatusCode::NOT_FOUND, Some("missing")).expect("fits"),
        OwnedStatus::<32>::with_message(UStatusCode::from_raw(42), Some("café")).expect("fits"),
    ];
    for expected in cases {
        let mut wire = [0xA5u8; 64];
        let written =
            encode_framed(&codec, &NoEnvelope, &expected, &mut wire).expect("status encodes");
        assert!(wire
            .get(written..)
            .is_some_and(|t| t.iter().all(|b| *b == 0)));

        let mut decoded =
            OwnedStatus::<32>::with_message(UStatusCode::INTERNAL, Some("stale")).expect("fits");
        assert_eq!(
            decode_framed(&codec, &NoEnvelope, &wire[..written], &mut decoded),
            Ok(())
        );
        assert_eq!(decoded, expected);
        assert_eq!(decoded.as_status(), expected.as_status());
    }
}

#[test]
fn status_codec_refuses_overflow_details_and_malformed_atomically() {
    let codec = ProtobufStatusCodec::<4>;
    assert_eq!(
        OwnedStatus::<4>::with_message(UStatusCode::NOT_FOUND, Some("hello")),
        Err(UStatusCode::RESOURCE_EXHAUSTED)
    );

    let initial = OwnedStatus::<4>::with_message(UStatusCode::ABORTED, Some("keep")).expect("fits");
    let mut out = initial;

    // Message longer than MSG_CAP fails closed with RESOURCE_EXHAUSTED, leaving `out` unchanged.
    assert_eq!(
        decode_framed(&codec, &NoEnvelope, b"\x08\x05\x12\x05hello", &mut out),
        Err(UStatusCode::RESOURCE_EXHAUSTED)
    );
    assert_eq!(out, initial);

    // Status carrying Any details fails closed with RESOURCE_EXHAUSTED (never silently drops).
    let detail: &[u8] = b"\x0a\x01x";
    let details = [detail];
    let with_detail = UStatus::with_details(UCode::NotFound.into(), Some("ok"), &details);
    let mut wire = [0u8; 32];
    let len = encode_status(&with_detail, &mut wire).expect("encodes");
    assert_eq!(
        decode_framed(&codec, &NoEnvelope, &wire[..len], &mut out),
        Err(UStatusCode::RESOURCE_EXHAUSTED)
    );
    assert_eq!(out, initial);

    // Out-of-range varint code maps to OUT_OF_RANGE, leaving `out` unchanged.
    assert_eq!(
        decode_framed(
            &codec,
            &NoEnvelope,
            &[0x08, 0x80, 0x80, 0x80, 0x80, 0x08],
            &mut out
        ),
        Err(UStatusCode::OUT_OF_RANGE)
    );
    assert_eq!(out, initial);

    // Invalid UTF-8 maps to INVALID_ARGUMENT, leaving `out` unchanged.
    assert_eq!(
        decode_framed(&codec, &NoEnvelope, b"\x12\x01\xff", &mut out),
        Err(UStatusCode::INVALID_ARGUMENT)
    );
    assert_eq!(out, initial);
}

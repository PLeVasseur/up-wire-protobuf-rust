// SPDX-License-Identifier: Apache-2.0
//! `up_core::WireCodec` composition tests with `encode_framed`, `decode_framed`, and `NoEnvelope`.

use up_core::wire::{decode_framed, encode_framed};
use up_core::{
    AuthorityName, EntityId, NoEnvelope, UCode, UStatus, UStatusCode, UUri, WireCodec,
    WireEnvelope, UUID,
};
use up_wire_protobuf_core::{
    encode_status, OwnedStatus, ProtobufStatusCodec, ProtobufUUriCodec, ProtobufUuidCodec,
    UriDescriptor, MAX_UUID_LEN, MAX_UURI_LEN, PROTOBUF_WIRE_FORMAT_ID,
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

/// Minimal test `WireEnvelope` (2-byte header magic + 1-byte XOR trailer) verifying
/// zero-copy composition of `ProtobufUUriCodec` with outer integrity envelopes
/// (such as `up-wire-e2e`).
struct TestXorEnvelope;

impl WireEnvelope for TestXorEnvelope {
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

#[test]
fn uuri_codec_round_trips_via_no_envelope_and_outer_envelope() {
    let codec = ProtobufUUriCodec::CURRENT;
    assert_eq!(codec.wire_format(), PROTOBUF_WIRE_FORMAT_ID);
    assert_eq!(codec.descriptor(), UriDescriptor::Current);
    assert_eq!(codec, ProtobufUUriCodec::new(UriDescriptor::Current));
    assert_ne!(codec, ProtobufUUriCodec::PACKED_ADAPTER);

    let host: AuthorityName = "vehicle-1".parse().expect("valid host");
    let cases = [
        UUri::new(host, EntityId::from_parts(0x10A, 2), 1, 0x8001).expect("valid UUri"),
        UUri::local(0x0001, 1, 1, 0).expect("valid local UUri"),
        UUri::any(),
        UUri::from_packed_fields(AuthorityName::empty(), EntityId::from_packed(0), 0, 0),
    ];

    for expected in &cases {
        let mut wire = [0xA5u8; MAX_UURI_LEN + 8];
        let written = encode_framed(&codec, &NoEnvelope, expected, &mut wire)
            .expect("UUri encodes under NoEnvelope");
        assert!(wire[written..].iter().all(|b| *b == 0));
        let mut decoded = UUri::local(9, 9, 9, 9).expect("valid");
        assert_eq!(
            decode_framed(&codec, &NoEnvelope, &wire[..written], &mut decoded),
            Ok(())
        );
        assert_eq!(&decoded, expected);

        let mut e2e_wire = [0xA5u8; MAX_UURI_LEN + 8];
        let e2e_written = encode_framed(&codec, &TestXorEnvelope, expected, &mut e2e_wire)
            .expect("UUri encodes under outer envelope");
        assert_eq!(e2e_written, written + 3);
        let mut e2e_decoded = UUri::local(9, 9, 9, 9).expect("valid");
        assert_eq!(
            decode_framed(
                &codec,
                &TestXorEnvelope,
                &e2e_wire[..e2e_written],
                &mut e2e_decoded
            ),
            Ok(())
        );
        assert_eq!(&e2e_decoded, expected);

        // Corrupting outer envelope fails before decoding and leaves destination untouched.
        e2e_wire[e2e_written - 1] ^= 0xFF;
        let sentinel = UUri::local(7, 7, 7, 7).expect("valid");
        let mut kept = sentinel.clone();
        assert_eq!(
            decode_framed(
                &codec,
                &TestXorEnvelope,
                &e2e_wire[..e2e_written],
                &mut kept
            ),
            Err(UStatusCode::DATA_LOSS)
        );
        assert_eq!(kept, sentinel);
    }
}

#[test]
fn uuri_codec_packed_adapter_and_refusal_atomicity() {
    let packed = ProtobufUUriCodec::PACKED_ADAPTER;
    assert_eq!(packed.wire_format(), PROTOBUF_WIRE_FORMAT_ID);
    assert_eq!(packed.descriptor(), UriDescriptor::PackedAdapter);

    // PackedAdapter refuses encoding fail-closed with UNIMPLEMENTED and wipes buffer.
    let uri = UUri::local(1, 1, 1, 0).expect("valid");
    let mut wire = [0xA5u8; MAX_UURI_LEN];
    assert_eq!(
        encode_framed(&packed, &NoEnvelope, &uri, &mut wire),
        Err(UStatusCode::UNIMPLEMENTED)
    );
    assert!(wire.iter().all(|b| *b == 0));

    // PackedAdapter decodes Stage-5 wire bytes under NoEnvelope and outer envelope.
    let stage5 = [0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x20, 0x00];
    let mut decoded = UUri::any();
    assert_eq!(
        decode_framed(&packed, &NoEnvelope, &stage5, &mut decoded),
        Ok(())
    );
    assert_eq!(decoded, uri);

    // Refusals leave `out` untouched and map to canonical status codes.
    let sentinel = UUri::local(0x123, 4, 2, 0x8002).expect("valid");
    let mut out = sentinel.clone();
    assert_eq!(
        decode_framed(&packed, &NoEnvelope, &stage5[2..], &mut out),
        Err(UStatusCode::INVALID_ARGUMENT)
    );
    assert_eq!(out, sentinel);

    assert_eq!(
        decode_framed(
            &ProtobufUUriCodec::CURRENT,
            &NoEnvelope,
            &[0x10, 0x80, 0x80, 0x04],
            &mut out
        ),
        Err(UStatusCode::OUT_OF_RANGE)
    );
    assert_eq!(out, sentinel);

    // Short encode buffer wipes output and returns RESOURCE_EXHAUSTED.
    let mut short = [0xA5u8; 2];
    assert_eq!(
        encode_framed(
            &ProtobufUUriCodec::CURRENT,
            &NoEnvelope,
            &sentinel,
            &mut short
        ),
        Err(UStatusCode::RESOURCE_EXHAUSTED)
    );
    assert!(short.iter().all(|b| *b == 0));
}

// SPDX-License-Identifier: Apache-2.0
//! `up-elf-check` audit probe for `up-wire-protobuf-core`.
//! Opaque inputs keep all wire primitives, `UUID`/`UStatus` codecs,
//! `StatusDetails` iteration, and `up_core::WireCodec` framed paths live in
//! the linked bare-metal image (`QEMU_EMULATED_ONLY`).

use core::hint::black_box;
use up_core::wire::{decode_framed, encode_framed};
use up_core::{NoEnvelope, UAttributes, UStatus, UStatusCode, UUri, WireCodec, UUID};
use up_wire_protobuf_core::{
    decode_status, decode_uattributes, decode_umessage, decode_uprotocol_uuid, decode_uuid,
    decode_uuri, encode_status, encode_uattributes, encode_umessage, encode_uuid, encode_uuri,
    skip, tag, varint, DecodedStatus, OwnedMessage, OwnedStatus, ProtobufAttributesCodec,
    ProtobufMessageCodec, ProtobufStatusCodec, ProtobufUUriCodec, ProtobufUuidCodec, UriDescriptor,
    MAX_UURI_LEN,
};

#[no_mangle]
pub fn audit_varint(n: u64, s: &[u8]) {
    let _ = black_box(varint::write_varint(n));
    let _ = black_box(varint::read_varint(s));
    let _ = black_box(varint::read_canonical_varint(s));
    let _ = black_box(varint::read_varint_at_most_five_bytes(s));
    let _ = black_box(varint::read_length_delimited(s));
    if let Err(e) = black_box(varint::read_uint32(s)) {
        let _ = black_box(e);
    }
    if let Err(e) = black_box(varint::read_canonical_uint32(s)) {
        let _ = black_box(e);
    }
}

#[no_mangle]
pub fn audit_tag(n: u64, field: u32, code: u8, s: &[u8]) {
    let _ = black_box(tag::is_valid_field_key(n));
    let _ = black_box(tag::WireTag::new(field, code));
    let _ = black_box(tag::WireTag::from_raw_key(n));
    if let Some((key, _)) = black_box(tag::read_tag(s)) {
        let _ = black_box(key.field_number());
        let _ = black_box(key.wire_type());
        let _ = black_box(key.raw_key());
    }
    if let Some(kind) = black_box(tag::WireType::from_raw(code)) {
        let _ = black_box(kind.as_raw());
    }
}

#[no_mangle]
pub fn audit_skip(field: u32, code: u8, s: &[u8]) {
    let _ = black_box(skip::skip_group(field, s));
    if let Err(e) = black_box(skip::skip_field(field, code, s)) {
        let _ = black_box(e);
    }
}

#[no_mangle]
pub fn audit_uuid(s: &[u8], out: &mut [u8]) {
    match black_box(decode_uuid(s)) {
        Ok(id) => {
            if let Err(e) = black_box(encode_uuid(&id, out)) {
                let _ = black_box(e.to_status_code());
            }
        }
        Err(e) => {
            let _ = black_box(e.to_status_code());
        }
    }
    match black_box(decode_uprotocol_uuid(s)) {
        Ok(id) => {
            let _ = black_box(id.is_uprotocol());
        }
        Err(e) => {
            let _ = black_box(e.to_status_code());
        }
    }
}

#[no_mangle]
#[inline(never)]
pub fn audit_decoded_message(view: &DecodedStatus<'_>) {
    let text: Option<&str> = black_box(view).message();
    let _ = black_box(text);
}

#[no_mangle]
#[inline(never)]
pub fn audit_decoded_to_status<'a>(view: DecodedStatus<'a>, slots: &mut [&'a [u8]]) {
    let converted = black_box(black_box(view).to_status(black_box(slots)));
    if let Some(status) = converted {
        let _ = black_box(status.message());
        let _ = black_box(status.details());
        for detail in status.details() {
            let _ = black_box(*detail);
        }
    }
}

#[no_mangle]
#[inline(never)]
pub fn audit_decoded_eq(left: &DecodedStatus<'_>, right: &DecodedStatus<'_>) {
    let _ = black_box(*black_box(left) == *black_box(right));
}

#[no_mangle]
pub fn audit_status_decode(s: &[u8]) {
    match black_box(decode_status(s)) {
        Ok(view) => {
            let _ = black_box(view.code());
            let _ = black_box(view.message_bytes());
            let _ = black_box(view.detail_count());
            let mut iter = black_box(view.details());
            let _ = black_box(iter.remaining());
            let _ = black_box(iter.size_hint_bounds());
            for detail in iter {
                let _ = black_box(detail);
            }
            audit_decoded_message(&view);
            let mut one: [&[u8]; 1] = [b"sentinel"];
            audit_decoded_to_status(view, &mut one);
            let _ = black_box(one);
            audit_decoded_to_status(view, &mut []);
            let twin = black_box([0x12, 0x01, 0x78, 0x1a, 0x00]);
            let other = black_box([0x12, 0x01, 0x79, 0x1a, 0x00]);
            if let Ok(equal) = black_box(decode_status(black_box(&twin))) {
                audit_decoded_eq(&view, &equal);
            }
            if let Ok(different) = black_box(decode_status(black_box(&other))) {
                audit_decoded_eq(&view, &different);
            }
        }
        Err(e) => {
            let _ = black_box(e.to_status_code());
        }
    }
}

#[no_mangle]
pub fn audit_status_encode(raw: i32, text: Option<&str>, details: &[&[u8]], out: &mut [u8]) {
    let status = UStatus::with_details(UStatusCode::from_raw(raw), text, details);
    if let Err(e) = black_box(encode_status(black_box(&status), out)) {
        let _ = black_box(e.to_status_code());
    }
}

#[no_mangle]
#[inline(never)]
pub fn audit_uuri(descriptor: UriDescriptor, s: &[u8], out: &mut [u8]) {
    let _ = black_box(descriptor.is_known_numeric_field(black_box(2)));
    let _ = black_box(descriptor.numeric_limit(black_box(2)));
    match black_box(decode_uuri(descriptor, s)) {
        Ok(uri) => {
            if let Err(e) = black_box(encode_uuri(&uri, out)) {
                let _ = black_box(e.to_status_code());
            }
        }
        Err(e) => {
            let _ = black_box(e.to_status_code());
        }
    }
}

#[no_mangle]
#[inline(never)]
pub fn audit_uuri_codec(descriptor: UriDescriptor, s: &[u8], buf: &mut [u8]) {
    let codec = ProtobufUUriCodec::new(descriptor);
    let _ = black_box(codec.wire_format());
    let _ = black_box(codec.descriptor());
    let _ = black_box(codec == ProtobufUUriCodec::CURRENT);
    let mut uri = UUri::any();
    if black_box(decode_framed(&codec, &NoEnvelope, s, &mut uri)).is_ok() {
        let _ = black_box(encode_framed(&codec, &NoEnvelope, &uri, buf));
    }
}

#[no_mangle]
#[inline(never)]
pub fn audit_uattributes(descriptor: UriDescriptor, s: &[u8], out: &mut [u8]) {
    match black_box(decode_uattributes(descriptor, s)) {
        Ok(decoded) => {
            let _ = black_box(decoded.id());
            let _ = black_box(decoded.kind_raw());
            let _ = black_box(decoded.kind());
            let _ = black_box(decoded.source().is_some());
            let _ = black_box(decoded.sink().is_some());
            let _ = black_box(decoded.priority());
            let _ = black_box(decoded.ttl());
            let _ = black_box(decoded.permission_level());
            let _ = black_box(decoded.commstatus());
            let _ = black_box(decoded.request_id());
            let _ = black_box(decoded.token_bytes());
            let _ = black_box(decoded.token());
            let _ = black_box(decoded.traceparent_bytes());
            let _ = black_box(decoded.traceparent());
            let _ = black_box(decoded.encoding());
            let _ = black_box(decoded == decoded);
            if let Ok(view) = black_box(decoded.as_attributes_ref()) {
                if let Err(e) = black_box(encode_uattributes(&view, out)) {
                    let _ = black_box(e.to_status_code());
                }
            }
        }
        Err(e) => {
            let _ = black_box(e.to_status_code());
        }
    }
}

#[no_mangle]
#[inline(never)]
pub fn audit_umessage(descriptor: UriDescriptor, s: &[u8], out: &mut [u8]) {
    match black_box(decode_umessage(descriptor, s)) {
        Ok(decoded) => {
            let _ = black_box(decoded.attributes().kind_raw());
            let _ = black_box(decoded.payload());
            let _ = black_box(decoded == decoded);
            if let Ok(msg) = black_box(decoded.as_umessage()) {
                if let Err(e) = black_box(encode_umessage(&msg, out)) {
                    let _ = black_box(e.to_status_code());
                }
            }
        }
        Err(e) => {
            let _ = black_box(e.to_status_code());
        }
    }
}

#[no_mangle]
#[inline(never)]
pub fn audit_attributes_codec(descriptor: UriDescriptor, s: &[u8], buf: &mut [u8]) {
    let codec = ProtobufAttributesCodec::<16, 64>::new(descriptor);
    let _ = black_box(codec.wire_format());
    let _ = black_box(codec.descriptor());
    let _ = black_box(codec == ProtobufAttributesCodec::<16, 64>::CURRENT);
    let mut owned = UAttributes::<16, 64>::EMPTY;
    if black_box(decode_framed(&codec, &NoEnvelope, s, &mut owned)).is_ok() {
        let _ = black_box(encode_framed(&codec, &NoEnvelope, &owned, buf));
    }
}

#[no_mangle]
#[inline(never)]
pub fn audit_message_codec(descriptor: UriDescriptor, s: &[u8], buf: &mut [u8]) {
    let codec = ProtobufMessageCodec::<16, 64, 32>::new(descriptor);
    let _ = black_box(codec.wire_format());
    let _ = black_box(codec.descriptor());
    let _ = black_box(codec == ProtobufMessageCodec::<16, 64, 32>::CURRENT);
    let mut owned = OwnedMessage::<16, 64, 32>::EMPTY;
    if black_box(decode_framed(&codec, &NoEnvelope, s, &mut owned)).is_ok() {
        let _ = black_box(owned.attributes().ttl());
        let _ = black_box(owned.payload());
        let _ = black_box(owned == owned);
        let _ = black_box(encode_framed(&codec, &NoEnvelope, &owned, buf));
    }
}

#[no_mangle]
pub fn audit_wire_codecs(id: UUID, code: UStatusCode, msg: Option<&str>, buf: &mut [u8]) {
    let _ = black_box(ProtobufUuidCodec.wire_format());
    if let Ok(written) = black_box(encode_framed(&ProtobufUuidCodec, &NoEnvelope, &id, buf)) {
        if let Some(frame) = buf.get(..written) {
            let mut decoded = UUID::NIL;
            let _ = black_box(decode_framed(
                &ProtobufUuidCodec,
                &NoEnvelope,
                frame,
                &mut decoded,
            ));
            let _ = black_box(decoded);
        }
    }

    let status_codec = ProtobufStatusCodec::<32>;
    let _ = black_box(status_codec.wire_format());
    if let Ok(owned) = black_box(OwnedStatus::<32>::with_message(code, msg)) {
        if let Ok(written) = black_box(encode_framed(&status_codec, &NoEnvelope, &owned, buf)) {
            if let Some(frame) = buf.get(..written) {
                let mut decoded = OwnedStatus::<32>::EMPTY;
                let _ = black_box(decode_framed(
                    &status_codec,
                    &NoEnvelope,
                    frame,
                    &mut decoded,
                ));
                let _ = black_box(decoded == owned);
            }
        }
    }
}

/// Entry driven by `up-elf-check`; `black_box` keeps every probe live.
pub fn up_audit_entry() {
    let s: &[u8] = black_box(&[0x96, 0x01, 0x08, 0x2a, 0x0c]);
    audit_varint(black_box(150), s);
    audit_tag(black_box(8), black_box(1), black_box(2), s);
    audit_skip(black_box(1), black_box(2), s);
    let mut out = [0u8; MAX_UURI_LEN];
    audit_uuid(s, black_box(&mut out));
    audit_uuri(black_box(UriDescriptor::Current), s, black_box(&mut out));
    let packed = black_box([0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x20, 0x00]);
    audit_uuri(
        black_box(UriDescriptor::PackedAdapter),
        black_box(&packed),
        black_box(&mut out),
    );
    audit_uuri_codec(
        black_box(UriDescriptor::Current),
        black_box(&packed),
        black_box(&mut out),
    );
    audit_uuri_codec(
        black_box(UriDescriptor::PackedAdapter),
        black_box(&packed),
        black_box(&mut out),
    );
    audit_status_decode(s);
    let present = black_box([0x12, 0x01, 0x78, 0x1a, 0x00]);
    audit_status_decode(black_box(&present));
    let details = [s];
    audit_status_encode(
        black_box(-1),
        black_box(Some("m")),
        black_box(&details),
        black_box(&mut out),
    );
    let v7 = black_box(UUID::from_words(
        0x0190_e4c3_1a2b_7c3d,
        0x8e4f_5a6b_7c8d_9e0f,
    ));
    audit_wire_codecs(
        v7,
        black_box(UStatusCode::NOT_FOUND),
        black_box(Some("gone")),
        black_box(&mut out),
    );
    let attr_wire = black_box([
        0x10, 0x01, 0x1A, 0x0A, 0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x20, 0x00, 0x30,
        0x64, 0x52, 0x01, b't', 0x60, 0x02,
    ]);
    audit_uattributes(
        black_box(UriDescriptor::Current),
        black_box(&attr_wire),
        black_box(&mut out),
    );
    audit_uattributes(
        black_box(UriDescriptor::PackedAdapter),
        black_box(&attr_wire),
        black_box(&mut out),
    );
    let msg_wire = black_box([
        0x0A, 0x15, 0x10, 0x01, 0x1A, 0x0A, 0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x20,
        0x00, 0x30, 0x64, 0x52, 0x01, b't', 0x60, 0x02, 0x12, 0x02, b'o', b'k',
    ]);
    audit_umessage(
        black_box(UriDescriptor::Current),
        black_box(&msg_wire),
        black_box(&mut out),
    );
    audit_umessage(
        black_box(UriDescriptor::PackedAdapter),
        black_box(&msg_wire),
        black_box(&mut out),
    );
    audit_attributes_codec(
        black_box(UriDescriptor::Current),
        black_box(&attr_wire),
        black_box(&mut out),
    );
    audit_attributes_codec(
        black_box(UriDescriptor::PackedAdapter),
        black_box(&attr_wire),
        black_box(&mut out),
    );
    audit_message_codec(
        black_box(UriDescriptor::Current),
        black_box(&msg_wire),
        black_box(&mut out),
    );
    audit_message_codec(
        black_box(UriDescriptor::PackedAdapter),
        black_box(&msg_wire),
        black_box(&mut out),
    );
}

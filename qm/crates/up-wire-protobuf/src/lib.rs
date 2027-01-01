// SPDX-License-Identifier: Apache-2.0
//! QM Protobuf [`up_rust::AttributesCodec`] adapter over the proved `#![no_std]`
//! [`up_wire_protobuf_core`] borrowed `UAttributes` codecs.
//!
//! > `PRODUCTION = NO-GO` · `SILICON_QUALIFICATION = NO-GO` · `ASIL-B = NO-GO`
//! > `QEMU_EMULATED_ONLY` · `PRODUCT_QUALIFICATION_PASS = false`
//!
//! `up-wire-protobuf` bridges hosted `std` [`up_rust::UAttributes`] headers directly to the
//! allocation-free safety-core borrowed encoders and decoders
//! ([`up_wire_protobuf_core::encode_uattributes`] and
//! [`up_wire_protobuf_core::decode_uattributes`]) without duplicating wire logic or staging
//! credentials in temporary stack buffers. [`ProtobufAttributesCodec`] implements
//! [`up_rust::WireEncoder<up_rust::UAttributes>`] and
//! [`up_rust::WireDecoder<up_rust::UAttributes>`], which satisfies [`up_rust::AttributesCodec`] via
//! `up-rust`'s blanket implementation and can be passed directly as `Arc<dyn AttributesCodec>` to
//! wire-agnostic transports.
//!
//! Every decoded header is validated against both uProtocol header rules and QM
//! [`up_rust::AuthToken`] validation rules (length `1..=4096`, strict UTF-8, no control or
//! bidirectional-control characters, no leading or trailing whitespace). Protobuf string fields
//! are UTF-8 checked on every wire occurrence and merged with last-value-wins semantics; the final
//! decoded token and traceparent are checked against the 4,096-byte QM limits and policy rules,
//! and invalid or oversized effective values are refused fail-closed and are never silently dropped
//! or truncated.
//!
//! ```
//! use std::sync::Arc;
//! use up_rust::{AttributesCodec, AuthToken, EncodingId, UAttributes, UUID, UUri};
//! use up_wire_protobuf::ProtobufAttributesCodec;
//!
//! # fn main() -> Result<(), Box<dyn std::error::Error>> {
//! let codec: Arc<dyn AttributesCodec> = Arc::new(ProtobufAttributesCodec::CURRENT);
//! let id = UUID::from_words(0x0190_e4c3_1a2b_7000, 0x8000_0000_0000_0001);
//! let caller: UUri = "/10AB/1/1/0".parse()?;
//! let method: UUri = "//vehicle-1/20CD/1/1/7".parse()?;
//! let token = AuthToken::try_new(b"Bearer jwt.payload.sig")?;
//!
//! let header = UAttributes::request(id, caller, method, 5_000)?
//!     .with_token(token)
//!     .with_encoding(EncodingId(2));
//!
//! let mut wire = Vec::new();
//! codec.encode(&header, &mut wire)?;
//! let decoded = codec.decode(&wire)?;
//! assert_eq!(decoded, header);
//!
//! let mut reencoded = Vec::new();
//! codec.encode(&decoded, &mut reencoded)?;
//! assert_eq!(reencoded, wire);
//! # Ok(())
//! # }
//! ```
#![forbid(unsafe_code)]

use up_rust::up_core;
use up_rust::{
    MAX_TOKEN_BYTES, MAX_TRACEPARENT_LEN, UAttributes, UCode, UStatus, UStatusCode, WireDecoder,
    WireEncoder, WireFormatId,
};
use up_wire_protobuf_core::{decode_uattributes, encode_uattributes};

pub use up_wire_protobuf_core::{PROTOBUF_WIRE_FORMAT_ID, UriDescriptor};

/// Upper bound on encoded `UAttributes` fixed fields (tags `1..=9` and `12`):
/// - `id` (field 1): `1 + 1 + 18` (`MAX_UUID_LEN`) = `20`
/// - `type` (field 2): `1 + 10` (signed `int32` varint) = `11`
/// - `source` (field 3): `1 + 2 + 146` (`MAX_UURI_LEN`) = `149`
/// - `sink` (field 4): `1 + 2 + 146` (`MAX_UURI_LEN`) = `149`
/// - `priority` (field 5): `1 + 10` (signed `int32` varint) = `11`
/// - `ttl` (field 6): `1 + 5` (`uint32` varint) = `6`
/// - `permission_level` (field 7): `1 + 5` (`uint32` varint) = `6`
/// - `commstatus` (field 8): `1 + 10` (signed `int32` varint) = `11`
/// - `reqid` (field 9): `1 + 1 + 18` (`MAX_UUID_LEN`) = `20`
/// - `payload_format` (field 12): `1 + 3` (`uint16` varint) = `4`
///
/// Total: `387` bytes.
const MAX_FIXED_FIELDS_LEN: usize = 387;

/// Per-field framing overhead for `token` and `traceparent`: 1-byte key plus up to 5-byte length
/// varint for any protobuf `< 2^31` byte string.
const MAX_TEXT_FIELD_OVERHEAD: usize = 6;

fn max_encoded_len(value: &UAttributes) -> Option<usize> {
    let token_len = value.token().map_or(0, <[u8]>::len);
    let trace_len = value.traceparent().map_or(0, <[u8]>::len);
    MAX_FIXED_FIELDS_LEN
        .checked_add(token_len)?
        .checked_add(MAX_TEXT_FIELD_OVERHEAD)?
        .checked_add(trace_len)?
        .checked_add(MAX_TEXT_FIELD_OVERHEAD)
}

fn wipe_slice(bytes: &mut [u8]) {
    bytes.fill(0);
    let _ = core::hint::black_box(&mut *bytes);
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

fn status_from_core_code(code: UStatusCode) -> UStatus {
    let message = match code.canonical_code() {
        Some(UCode::InvalidArgument) => "protobuf UAttributes wire encoding or value is invalid",
        Some(UCode::OutOfRange) => "protobuf UAttributes scalar field is out of range",
        Some(UCode::ResourceExhausted) => {
            "protobuf UAttributes exceeded capacity or nesting depth limit"
        }
        Some(UCode::Unimplemented) => "protobuf PackedAdapter descriptor does not support encoding",
        _ => "protobuf UAttributes codec failed",
    };
    UStatus::fail(code, message)
}

/// Hosted QM Protobuf codec for [`up_rust::UAttributes`], delegating directly to the proved
/// safety-core borrowed [`up_wire_protobuf_core::encode_uattributes`] and
/// [`up_wire_protobuf_core::decode_uattributes`] codecs at full QM credential and traceparent
/// bounds (`4,096` bytes each).
///
/// Implements [`WireEncoder<UAttributes>`] and [`WireDecoder<UAttributes>`], automatically
/// satisfying [`up_rust::AttributesCodec`].
///
/// - [`ProtobufAttributesCodec::CURRENT`] encodes and decodes canonical current-descriptor
///   `uattributes.proto` messages.
/// - [`ProtobufAttributesCodec::PACKED_ADAPTER`] decodes legacy Stage-5 packed-entity nested
///   `UUri` fields and refuses encoding fail-closed with [`UCode::Unimplemented`].
#[must_use]
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct ProtobufAttributesCodec {
    descriptor: UriDescriptor,
}

impl ProtobufAttributesCodec {
    /// Canonical current-descriptor `UAttributes` codec.
    pub const CURRENT: Self = Self::new(UriDescriptor::Current);

    /// Explicit `v1.6.0-alpha` Stage-5 packed-entity adapter `UAttributes` codec.
    pub const PACKED_ADAPTER: Self = Self::new(UriDescriptor::PackedAdapter);

    /// Constructs a QM `UAttributes` codec bound to an explicit [`UriDescriptor`].
    pub const fn new(descriptor: UriDescriptor) -> Self {
        Self { descriptor }
    }

    /// Returns the explicit [`UriDescriptor`] configured for this codec.
    pub const fn descriptor(self) -> UriDescriptor {
        self.descriptor
    }

    /// Returns the Protobuf [`WireFormatId`] (`WireFormatId(2)`).
    pub const fn wire_format(self) -> WireFormatId {
        PROTOBUF_WIRE_FORMAT_ID
    }
}

impl Default for ProtobufAttributesCodec {
    fn default() -> Self {
        Self::CURRENT
    }
}

impl WireEncoder<UAttributes> for ProtobufAttributesCodec {
    fn encode(&self, value: &UAttributes, out: &mut Vec<u8>) -> Result<(), UStatus> {
        if self.descriptor == UriDescriptor::PackedAdapter {
            return Err(status_from_core_code(UStatusCode::UNIMPLEMENTED));
        }

        value.validate(value.encoding().is_some())?;
        let view = value.as_attributes_ref();

        let prev_len = out.len();
        let Some(room) = max_encoded_len(value) else {
            return Err(UStatus::fail(
                UCode::ResourceExhausted,
                "encoded protobuf UAttributes length exceeds addressable size",
            ));
        };
        let Some(grown_len) = prev_len.checked_add(room) else {
            return Err(UStatus::fail(
                UCode::ResourceExhausted,
                "output buffer length overflow while encoding protobuf UAttributes",
            ));
        };
        if out.try_reserve(room).is_err() {
            return Err(UStatus::fail(
                UCode::ResourceExhausted,
                "output buffer allocation failed while encoding protobuf UAttributes",
            ));
        }
        out.resize(grown_len, 0);
        let Some(dst) = out.get_mut(prev_len..) else {
            out.truncate(prev_len);
            return Err(UStatus::fail(
                UCode::Internal,
                "output buffer slice unavailable while encoding protobuf UAttributes",
            ));
        };

        match encode_uattributes(&view, dst) {
            Ok(written) => {
                let Some(final_len) = prev_len.checked_add(written) else {
                    wipe_slice(dst);
                    out.truncate(prev_len);
                    return Err(UStatus::fail(
                        UCode::Internal,
                        "encoded protobuf UAttributes length overflow",
                    ));
                };
                out.truncate(final_len);
                Ok(())
            }
            Err(error) => {
                wipe_slice(dst);
                out.truncate(prev_len);
                Err(status_from_core_code(error.to_status_code()))
            }
        }
    }
}

impl WireDecoder<UAttributes> for ProtobufAttributesCodec {
    fn decode(&self, bytes: &[u8]) -> Result<UAttributes, UStatus> {
        let decoded = decode_uattributes(self.descriptor, bytes)
            .map_err(|error| status_from_core_code(error.to_status_code()))?;
        let view = decoded
            .as_attributes_ref()
            .map_err(|error| status_from_core_code(error.to_status_code()))?;
        if view
            .token
            .is_some_and(|token| token.len() > MAX_TOKEN_BYTES)
            || view
                .traceparent
                .is_some_and(|traceparent| traceparent.len() > MAX_TRACEPARENT_LEN)
        {
            return Err(status_from_core_code(UStatusCode::RESOURCE_EXHAUSTED));
        }
        let attrs = UAttributes::try_from(&view)?;
        Ok(attrs)
    }
}

/// Compile-time check that `ProtobufAttributesCodec` shares the exact same `up_core` identity
/// across `up-rust` and `up-wire-protobuf-core`.
const _: fn() = || {
    fn assert_same_wire_format(_: up_core::WireFormatId) {}
    assert_same_wire_format(PROTOBUF_WIRE_FORMAT_ID);
};

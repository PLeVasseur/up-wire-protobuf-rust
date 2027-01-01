// SPDX-License-Identifier: Apache-2.0
//! Protobuf codecs for [`up_core::UAttributesRef`] (`uattributes.proto`) and
//! [`up_core::UMessage`] (`umessage.proto`).
//!
//! Encoding ([`encode_uattributes`], [`encode_umessage`]) implements
//! `UPProtocol.Wires.Protobuf.{writeAttributes?, writeMessage?}` under the
//! canonical current descriptor, checking UTF-8 and `< 2^31` lengths before
//! writing so the output buffer is unchanged on every error.
//!
//! Decoding ([`decode_uattributes`], [`decode_umessage`]) requires an explicit
//! [`UriDescriptor`] (`UPProtocol.Wires.Protobuf.Descriptor`) before scanning,
//! merges repeated submessage fragments (`id`, `source`, `sink`, `reqid`, and
//! `UMessage.attributes`), enforces per-occurrence width checks on
//! `payload_encoding_id` (`< 65536`) and every nested `UUri` numeric field,
//! enforces strict UTF-8 on `token`/`traceparent`/`authority_name`, and skips
//! unknown fields and balanced groups under the GD-1 64-group depth bound.

use crate::message::{
    block_len, block_len_for, byte_span, bytes_eq, is_valid_utf8_range, put_block, put_byte,
    put_varint, read_block, representable_len_u64, skip_unknown, DecodeError, EncodeError,
};
use crate::status::{opt_bytes_eq, read_code, sign_extend_i32};
use crate::tag::{read_tag, WireTag};
use crate::uri::{
    convert_uri_fields, encoded_uuri_len, low_u16, merge_uri_fields, put_scalar, read_uri_fields,
    scalar_len, write_uuri_at, UriDescriptor, UriFields,
};
use crate::uuid::{read_uuid_into, uuid_message};
use crate::varint::{read_uint32, write_varint, VarintError};
use up_core::attributes::{EncodingId, UAttributesError, UAttributesRef, UMessage, UMessageType};
use up_core::status::UStatusCode;
use up_core::uri::UUri;
use up_core::uuid::UUID;

/// Protobuf wire key for `UAttributes.id` (field 1, wire type 2).
const ATTR_ID_KEY: u8 = 0x0A;
/// Protobuf wire key for `UAttributes.type` (field 2, wire type 0).
const ATTR_TYPE_KEY: u8 = 0x10;
/// Protobuf wire key for `UAttributes.source` (field 3, wire type 2).
const ATTR_SOURCE_KEY: u8 = 0x1A;
/// Protobuf wire key for `UAttributes.sink` (field 4, wire type 2).
const ATTR_SINK_KEY: u8 = 0x22;
/// Protobuf wire key for `UAttributes.priority` (field 5, wire type 0).
const ATTR_PRIORITY_KEY: u8 = 0x28;
/// Protobuf wire key for `UAttributes.ttl` (field 6, wire type 0).
const ATTR_TTL_KEY: u8 = 0x30;
/// Protobuf wire key for `UAttributes.permission_level` (field 7, wire type 0).
const ATTR_PERMISSION_LEVEL_KEY: u8 = 0x38;
/// Protobuf wire key for `UAttributes.commstatus` (field 8, wire type 0).
const ATTR_COMMSTATUS_KEY: u8 = 0x40;
/// Protobuf wire key for `UAttributes.reqid` (field 9, wire type 2).
const ATTR_REQID_KEY: u8 = 0x4A;
/// Protobuf wire key for `UAttributes.token` (field 10, wire type 2).
const ATTR_TOKEN_KEY: u8 = 0x52;
/// Protobuf wire key for `UAttributes.traceparent` (field 11, wire type 2).
const ATTR_TRACEPARENT_KEY: u8 = 0x5A;
/// Protobuf wire key for `UAttributes.payload_format` / `payload_encoding_id` (field 12, wire type 0).
const ATTR_ENCODING_KEY: u8 = 0x60;

/// Protobuf wire key for `UMessage.attributes` (field 1, wire type 2).
const MSG_ATTRIBUTES_KEY: u8 = 0x0A;
/// Protobuf wire key for `UMessage.payload` (field 2, wire type 2).
const MSG_PAYLOAD_KEY: u8 = 0x12;

/// Exclusive upper bound on `payload_encoding_id` (`Id16`: `< 65536`).
const ENCODING_LIMIT: u32 = 65_536;

/// Intermediate accumulator for `UAttributes` protobuf decoding across merged
/// submessage fragments (`UPProtocol.Wires.Protobuf.WireAttributes`).
pub(crate) struct AttrFields {
    pub(crate) id: Option<UUID>,
    pub(crate) kind_raw: i32,
    pub(crate) source: Option<UriFields>,
    pub(crate) sink: Option<UriFields>,
    pub(crate) priority: i32,
    pub(crate) ttl: u32,
    pub(crate) permission_level: Option<u32>,
    pub(crate) commstatus: Option<UStatusCode>,
    pub(crate) request_id: Option<UUID>,
    pub(crate) token_span: Option<(usize, usize)>,
    pub(crate) traceparent_span: Option<(usize, usize)>,
    pub(crate) encoding: Option<EncodingId>,
}

impl AttrFields {
    /// Empty default accumulator before reading any fields.
    pub(crate) const EMPTY: Self = Self {
        id: None,
        kind_raw: 0,
        source: None,
        sink: None,
        priority: 0,
        ttl: 0,
        permission_level: None,
        commstatus: None,
        request_id: None,
        token_span: None,
        traceparent_span: None,
        encoding: None,
    };
}

/// Decoded protobuf `UAttributes` record (`UPProtocol.Wires.Protobuf.DecodedAttributes`)
/// borrowing validated UTF-8 `token` and `traceparent` slices directly from the
/// wire input without heap allocation.
///
/// Preserves open signed enum values for `type` ([`Self::kind_raw`]),
/// `priority`, and `commstatus`, as well as explicit presence on optional
/// fields. Call [`Self::as_attributes_ref`] to narrow `type` to
/// `Option<UMessageType>` (`UPProtocol.Basics.decode? ∘ rawOfDecoded`).
///
/// `token` is a credential: `Debug` records only whether one is present and
/// never prints its bytes or length.
#[must_use]
pub struct DecodedAttributes<'a> {
    id: Option<UUID>,
    kind_raw: i32,
    source: Option<UUri>,
    sink: Option<UUri>,
    priority: i32,
    ttl: u32,
    permission_level: Option<u32>,
    commstatus: Option<UStatusCode>,
    request_id: Option<UUID>,
    token: Option<&'a [u8]>,
    traceparent: Option<&'a [u8]>,
    encoding: Option<EncodingId>,
}

impl<'a> DecodedAttributes<'a> {
    /// Field 1 (`id`): message identifier, if present.
    #[must_use]
    pub const fn id(&self) -> Option<UUID> {
        self.id
    }

    /// Field 2 (`type`): raw signed 32-bit open enum value (`0` if omitted).
    #[must_use]
    pub const fn kind_raw(&self) -> i32 {
        self.kind_raw
    }

    /// Field 2 (`type`) narrowed to a known [`UMessageType`] (`Ok(None)` for `0`).
    ///
    /// # Errors
    ///
    /// Returns [`UAttributesError::UnknownMessageType`] for values outside `0..=4`.
    pub const fn kind(&self) -> Result<Option<UMessageType>, UAttributesError> {
        UMessageType::from_i32(self.kind_raw)
    }

    /// Field 3 (`source`): sending endpoint address, if present.
    #[must_use]
    pub const fn source(&self) -> Option<&UUri> {
        match &self.source {
            Some(uri) => Some(uri),
            None => None,
        }
    }

    /// Field 4 (`sink`): destination or authority-restriction address, if present.
    #[must_use]
    pub const fn sink(&self) -> Option<&UUri> {
        match &self.sink {
            Some(uri) => Some(uri),
            None => None,
        }
    }

    /// Field 5 (`priority`): raw signed 32-bit open priority value (`0` if omitted).
    #[must_use]
    pub const fn priority(&self) -> i32 {
        self.priority
    }

    /// Field 6 (`ttl`): time to live in milliseconds (`0` if omitted).
    #[must_use]
    pub const fn ttl(&self) -> u32 {
        self.ttl
    }

    /// Field 7 (`permission_level`): optional permission level (`Some(0)` distinct from `None`).
    #[must_use]
    pub const fn permission_level(&self) -> Option<u32> {
        self.permission_level
    }

    /// Field 8 (`commstatus`): optional open communication status code.
    #[must_use]
    pub const fn commstatus(&self) -> Option<UStatusCode> {
        self.commstatus
    }

    /// Field 9 (`reqid`): optional correlation identifier.
    #[must_use]
    pub const fn request_id(&self) -> Option<UUID> {
        self.request_id
    }

    /// Field 10 (`token`): validated UTF-8 credential bytes borrowed from the input.
    #[must_use]
    pub const fn token_bytes(&self) -> Option<&'a [u8]> {
        self.token
    }

    /// Field 10 (`token`) as a borrowed UTF-8 string slice.
    #[must_use]
    pub fn token(&self) -> Option<&'a str> {
        match self.token_bytes() {
            Some(utf8) => match core::str::from_utf8(utf8) {
                Ok(text) => Some(text),
                Err(_) => None,
            },
            None => None,
        }
    }

    /// Field 11 (`traceparent`): validated UTF-8 traceparent bytes borrowed from the input.
    #[must_use]
    pub const fn traceparent_bytes(&self) -> Option<&'a [u8]> {
        self.traceparent
    }

    /// Field 11 (`traceparent`) as a borrowed UTF-8 string slice.
    #[must_use]
    pub fn traceparent(&self) -> Option<&'a str> {
        match self.traceparent_bytes() {
            Some(utf8) => match core::str::from_utf8(utf8) {
                Ok(text) => Some(text),
                Err(_) => None,
            },
            None => None,
        }
    }

    /// Field 12 (`payload_format` / `payload_encoding_id`): optional 16-bit encoding identifier.
    #[must_use]
    pub const fn encoding(&self) -> Option<EncodingId> {
        self.encoding
    }

    /// Borrow these attributes as an [`up_core::UAttributesRef`], narrowing
    /// [`Self::kind_raw`] through [`UMessageType::from_i32`].
    ///
    /// # Errors
    ///
    /// Returns [`UAttributesError::UnknownMessageType`] when [`Self::kind_raw`]
    /// is outside `0..=4`.
    pub fn as_attributes_ref(&self) -> Result<UAttributesRef<'_>, UAttributesError> {
        let kind = match self.kind() {
            Ok(k) => k,
            Err(error) => return Err(error),
        };
        Ok(UAttributesRef {
            kind,
            id: self.id,
            source: self.source(),
            sink: self.sink(),
            priority: self.priority,
            ttl: self.ttl,
            permission_level: self.permission_level,
            token: self.token,
            request_id: self.request_id,
            commstatus: self.commstatus,
            traceparent: self.traceparent,
            encoding: self.encoding,
        })
    }
}

/// Compare two optional `UUID` values by their 64-bit words.
pub(crate) fn opt_uuid_eq(left: Option<UUID>, right: Option<UUID>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(a), Some(b)) => a.msb() == b.msb() && a.lsb() == b.lsb(),
        _ => false,
    }
}

/// Compare two `UUri` values field-wise without invoking panic-bearing indexing.
pub(crate) fn uuri_eq(left: &UUri, right: &UUri) -> bool {
    bytes_eq(left.authority_bytes(), right.authority_bytes())
        && left.uentity_type_id() == right.uentity_type_id()
        && left.uentity_instance_id() == right.uentity_instance_id()
        && left.uentity_major_version() == right.uentity_major_version()
        && left.resource_id() == right.resource_id()
}

/// Compare two optional `UUri` references.
pub(crate) fn opt_uuri_eq(left: Option<&UUri>, right: Option<&UUri>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(a), Some(b)) => uuri_eq(a, b),
        _ => false,
    }
}

/// Compare two optional `u32` values.
pub(crate) fn opt_u32_eq(left: Option<u32>, right: Option<u32>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(a), Some(b)) => a == b,
        _ => false,
    }
}

/// Compare two optional `UStatusCode` values by their raw codes.
pub(crate) fn opt_status_code_eq(left: Option<UStatusCode>, right: Option<UStatusCode>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(a), Some(b)) => a.raw_code() == b.raw_code(),
        _ => false,
    }
}

/// Compare two optional `EncodingId` values.
pub(crate) fn opt_encoding_eq(left: Option<EncodingId>, right: Option<EncodingId>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(a), Some(b)) => a.0 == b.0,
        _ => false,
    }
}

/// Compare two optional `UMessageType` values by their wire numbers.
pub(crate) fn opt_kind_eq(left: Option<UMessageType>, right: Option<UMessageType>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(a), Some(b)) => a.to_i32() == b.to_i32(),
        _ => false,
    }
}

/// Field-wise equality of two borrowed `UAttributesRef` headers.
pub(crate) fn attributes_ref_eq(left: &UAttributesRef<'_>, right: &UAttributesRef<'_>) -> bool {
    opt_kind_eq(left.kind, right.kind)
        && opt_uuid_eq(left.id, right.id)
        && opt_uuri_eq(left.source, right.source)
        && opt_uuri_eq(left.sink, right.sink)
        && left.priority == right.priority
        && left.ttl == right.ttl
        && opt_u32_eq(left.permission_level, right.permission_level)
        && opt_bytes_eq(left.token, right.token)
        && opt_uuid_eq(left.request_id, right.request_id)
        && opt_status_code_eq(left.commstatus, right.commstatus)
        && opt_bytes_eq(left.traceparent, right.traceparent)
        && opt_encoding_eq(left.encoding, right.encoding)
}

impl PartialEq for DecodedAttributes<'_> {
    fn eq(&self, other: &Self) -> bool {
        opt_uuid_eq(self.id, other.id)
            && self.kind_raw == other.kind_raw
            && opt_uuri_eq(self.source(), other.source())
            && opt_uuri_eq(self.sink(), other.sink())
            && self.priority == other.priority
            && self.ttl == other.ttl
            && opt_u32_eq(self.permission_level, other.permission_level)
            && opt_status_code_eq(self.commstatus, other.commstatus)
            && opt_uuid_eq(self.request_id, other.request_id)
            && opt_bytes_eq(self.token, other.token)
            && opt_bytes_eq(self.traceparent, other.traceparent)
            && opt_encoding_eq(self.encoding, other.encoding)
    }
}

impl Eq for DecodedAttributes<'_> {}

#[cfg(not(charon))]
impl core::fmt::Debug for DecodedAttributes<'_> {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let token_status = if self.token.is_some() {
            "<redacted>"
        } else {
            "<none>"
        };
        f.debug_struct("DecodedAttributes")
            .field("id", &self.id)
            .field("kind_raw", &self.kind_raw)
            .field("source", &self.source)
            .field("sink", &self.sink)
            .field("priority", &self.priority)
            .field("ttl", &self.ttl)
            .field("permission_level", &self.permission_level)
            .field("commstatus", &self.commstatus)
            .field("request_id", &self.request_id)
            .field("token", &token_status)
            .field("traceparent", &self.traceparent())
            .field("encoding", &self.encoding)
            .finish()
    }
}

/// Decoded protobuf `UMessage` record (`UPProtocol.Wires.Protobuf.WireMessage`)
/// pairing [`DecodedAttributes`] with an optional borrowed payload slice.
///
/// Absence of payload (`None`) stays distinct from a present empty payload
/// (`Some(&[])`). Call [`Self::as_umessage`] to borrow as [`up_core::UMessage`].
#[must_use]
pub struct DecodedMessage<'a> {
    attributes: DecodedAttributes<'a>,
    payload: Option<&'a [u8]>,
}

impl<'a> DecodedMessage<'a> {
    /// Borrow the decoded `UAttributes` header.
    #[must_use]
    pub const fn attributes(&self) -> &DecodedAttributes<'a> {
        &self.attributes
    }

    /// Borrow the optional opaque payload bytes (`None` if absent, `Some(&[])` if present empty).
    #[must_use]
    pub const fn payload(&self) -> Option<&'a [u8]> {
        self.payload
    }

    /// Borrow this decoded message as an [`up_core::UMessage`], narrowing
    /// `attributes.kind_raw()` through [`UMessageType::from_i32`].
    ///
    /// # Errors
    ///
    /// Returns [`UAttributesError::UnknownMessageType`] when
    /// `self.attributes().kind_raw()` is outside `0..=4`.
    pub fn as_umessage(&self) -> Result<UMessage<'_>, UAttributesError> {
        let header = match self.attributes.as_attributes_ref() {
            Ok(h) => h,
            Err(error) => return Err(error),
        };
        Ok(UMessage {
            attributes: Some(header),
            payload: self.payload,
        })
    }
}

impl PartialEq for DecodedMessage<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.attributes == other.attributes && opt_bytes_eq(self.payload, other.payload)
    }
}

impl Eq for DecodedMessage<'_> {}

#[cfg(not(charon))]
impl core::fmt::Debug for DecodedMessage<'_> {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("DecodedMessage")
            .field("attributes", &self.attributes)
            .field("payload_len", &self.payload.map(<[u8]>::len))
            .finish()
    }
}

/// Add `delta` to `total` without overflow, refusing with `OutputTooSmall` if
/// the sum exceeds `usize::MAX`.
fn add_len(total: usize, delta: usize) -> Result<usize, EncodeError> {
    match total.checked_add(delta) {
        Some(sum) => Ok(sum),
        None => Err(EncodeError::OutputTooSmall),
    }
}

/// Encoded byte length of an optional length-delimited `UUID` field
/// (`block key (uuid id)`): `0` when absent, `len + 2` when present (`len <= 18`).
fn opt_uuid_len(id: Option<UUID>) -> usize {
    match id {
        Some(value) => {
            let (_, len) = uuid_message(&value);
            // Cannot wrap: `len <= 18 < 128`, so key (1) + length varint (1) + body (`len`).
            len.wrapping_add(2)
        }
        None => 0,
    }
}

/// Write an optional length-delimited `UUID` field at `offset`.
fn put_opt_uuid(out: &mut [u8], offset: usize, key: u8, id: Option<UUID>) -> Option<usize> {
    match id {
        Some(value) => {
            let (buffer, len) = uuid_message(&value);
            let Some(head) = buffer.get(..len) else {
                return None;
            };
            put_block(out, offset, key, head)
        }
        None => Some(offset),
    }
}

/// Encoded byte length of an optional length-delimited `UUri` field
/// (`block key (uri u)`).
fn opt_uuri_len(address: Option<&UUri>) -> Option<usize> {
    match address {
        Some(value) => {
            let Some(body_len) = encoded_uuri_len(value) else {
                return None;
            };
            block_len_for(body_len)
        }
        None => Some(0),
    }
}

/// Write an optional length-delimited `UUri` field at `offset` without an
/// intermediate stack buffer.
fn put_opt_uuri(out: &mut [u8], offset: usize, key: u8, address: Option<&UUri>) -> Option<usize> {
    match address {
        Some(value) => {
            let Some(body_len) = encoded_uuri_len(value) else {
                return None;
            };
            let Some(len64) = representable_len_u64(body_len) else {
                return None;
            };
            let Some(next) = put_byte(out, offset, key) else {
                return None;
            };
            let Some(body_start) = put_varint(out, next, len64) else {
                return None;
            };
            write_uuri_at(value, out, body_start)
        }
        None => Some(offset),
    }
}

/// Encoded byte length of an implicit-presence signed 32-bit varint field
/// (`if v = 0 then [] else key :: int32Bytes v`).
fn int32_scalar_len(value: i32) -> usize {
    if value == 0 {
        0
    } else {
        let (_, size) = write_varint(sign_extend_i32(value));
        // Cannot wrap: `size <= 10`.
        size.wrapping_add(1)
    }
}

/// Write an implicit-presence signed 32-bit varint field at `offset`.
fn put_int32_scalar(out: &mut [u8], offset: usize, key: u8, value: i32) -> Option<usize> {
    if value == 0 {
        return Some(offset);
    }
    let Some(next) = put_byte(out, offset, key) else {
        return None;
    };
    put_varint(out, next, sign_extend_i32(value))
}

/// Encoded byte length of an explicit-presence varint field (`Some(0)` emits 2 bytes).
fn opt_varint_len(value: Option<u64>) -> usize {
    match value {
        Some(v) => {
            let (_, size) = write_varint(v);
            // Cannot wrap: `size <= 10`.
            size.wrapping_add(1)
        }
        None => 0,
    }
}

/// Write an explicit-presence varint field at `offset`.
fn put_opt_varint(out: &mut [u8], offset: usize, key: u8, value: Option<u64>) -> Option<usize> {
    match value {
        Some(v) => {
            let Some(next) = put_byte(out, offset, key) else {
                return None;
            };
            put_varint(out, next, v)
        }
        None => Some(offset),
    }
}

/// Validate strict UTF-8 and `< 2^31` length for an optional protobuf `string`
/// field, returning its encoded byte length.
fn opt_utf8_len(text: Option<&[u8]>) -> Result<usize, EncodeError> {
    match text {
        Some(bytes) => {
            if !is_valid_utf8_range(bytes, 0, bytes.len()) {
                return Err(EncodeError::InvalidUtf8);
            }
            match block_len(bytes) {
                Some(len) => Ok(len),
                None => Err(EncodeError::MessageTooLong),
            }
        }
        None => Ok(0),
    }
}

/// Write an optional length-delimited block field at `offset`.
fn put_opt_block(out: &mut [u8], offset: usize, key: u8, data: Option<&[u8]>) -> Option<usize> {
    match data {
        Some(bytes) => put_block(out, offset, key, bytes),
        None => Some(offset),
    }
}

/// Map `Option<UMessageType>` to its wire integer (`0..=4`).
fn kind_wire_i32(kind: Option<UMessageType>) -> i32 {
    match kind {
        Some(k) => k.to_i32(),
        None => 0,
    }
}

/// Map `Option<u32>` to `Option<u64>` without closures.
fn opt_u32_to_u64(value: Option<u32>) -> Option<u64> {
    match value {
        Some(v) => Some(u64::from(v)),
        None => None,
    }
}

/// Map `Option<UStatusCode>` to its sign-extended 64-bit varint word.
fn opt_commstatus_to_u64(value: Option<UStatusCode>) -> Option<u64> {
    match value {
        Some(c) => Some(sign_extend_i32(c.raw_code())),
        None => None,
    }
}

/// Map `Option<EncodingId>` to `Option<u64>` without closures.
fn opt_encoding_to_u64(value: Option<EncodingId>) -> Option<u64> {
    match value {
        Some(e) => Some(u64::from(e.0)),
        None => None,
    }
}

/// Validate `value` (`token`/`traceparent` UTF-8 and `< 2^31` bounds) and
/// compute its exact canonical encoded length (`UPProtocol.Wires.Protobuf.uattributes`).
fn encoded_uattributes_len(value: &UAttributesRef<'_>) -> Result<usize, EncodeError> {
    let token_len = match opt_utf8_len(value.token) {
        Ok(len) => len,
        Err(error) => return Err(error),
    };
    let trace_len = match opt_utf8_len(value.traceparent) {
        Ok(len) => len,
        Err(error) => return Err(error),
    };
    let Some(source_len) = opt_uuri_len(value.source) else {
        return Err(EncodeError::MessageTooLong);
    };
    let Some(sink_len) = opt_uuri_len(value.sink) else {
        return Err(EncodeError::MessageTooLong);
    };
    // Fixed scalar/UUID/UUri fields total at most ~370 bytes, so their sum cannot wrap.
    let fixed_len = opt_uuid_len(value.id)
        .wrapping_add(int32_scalar_len(kind_wire_i32(value.kind)))
        .wrapping_add(source_len)
        .wrapping_add(sink_len)
        .wrapping_add(int32_scalar_len(value.priority))
        .wrapping_add(scalar_len(u64::from(value.ttl)))
        .wrapping_add(opt_varint_len(opt_u32_to_u64(value.permission_level)))
        .wrapping_add(opt_varint_len(opt_commstatus_to_u64(value.commstatus)))
        .wrapping_add(opt_uuid_len(value.request_id))
        .wrapping_add(opt_varint_len(opt_encoding_to_u64(value.encoding)));
    let with_token = match add_len(fixed_len, token_len) {
        Ok(sum) => sum,
        Err(error) => return Err(error),
    };
    add_len(with_token, trace_len)
}

/// Write `value` starting at `initial_offset` in `out` in canonical tag order
/// `1..=12` (`UPProtocol.Wires.Protobuf.uattributes`).
fn write_uattributes_at(
    value: &UAttributesRef<'_>,
    out: &mut [u8],
    initial_offset: usize,
) -> Option<usize> {
    let Some(offset) = put_opt_uuid(out, initial_offset, ATTR_ID_KEY, value.id) else {
        return None;
    };
    let Some(offset) = put_int32_scalar(out, offset, ATTR_TYPE_KEY, kind_wire_i32(value.kind))
    else {
        return None;
    };
    let Some(offset) = put_opt_uuri(out, offset, ATTR_SOURCE_KEY, value.source) else {
        return None;
    };
    let Some(offset) = put_opt_uuri(out, offset, ATTR_SINK_KEY, value.sink) else {
        return None;
    };
    let Some(offset) = put_int32_scalar(out, offset, ATTR_PRIORITY_KEY, value.priority) else {
        return None;
    };
    let Some(offset) = put_scalar(out, offset, ATTR_TTL_KEY, u64::from(value.ttl)) else {
        return None;
    };
    let Some(offset) = put_opt_varint(
        out,
        offset,
        ATTR_PERMISSION_LEVEL_KEY,
        opt_u32_to_u64(value.permission_level),
    ) else {
        return None;
    };
    let Some(offset) = put_opt_varint(
        out,
        offset,
        ATTR_COMMSTATUS_KEY,
        opt_commstatus_to_u64(value.commstatus),
    ) else {
        return None;
    };
    let Some(offset) = put_opt_uuid(out, offset, ATTR_REQID_KEY, value.request_id) else {
        return None;
    };
    let Some(offset) = put_opt_block(out, offset, ATTR_TOKEN_KEY, value.token) else {
        return None;
    };
    let Some(offset) = put_opt_block(out, offset, ATTR_TRACEPARENT_KEY, value.traceparent) else {
        return None;
    };
    put_opt_varint(
        out,
        offset,
        ATTR_ENCODING_KEY,
        opt_encoding_to_u64(value.encoding),
    )
}

/// Encode `value` as a canonical current-descriptor protobuf `UAttributes`
/// message (`UPProtocol.Wires.Protobuf.writeAttributes?`) at the start of
/// `out`. Returns the number of bytes written.
///
/// Implicit-presence fields (`type`, `priority`, `ttl`) elide zero; explicit
/// optional fields (`id`, `source`, `sink`, `permission_level`, `commstatus`,
/// `reqid`, `token`, `traceparent`, `payload_format`) retain explicit zero or
/// empty values when `Some`. Bytes of `out` past the returned length are left
/// alone.
///
/// # Errors
///
/// * [`EncodeError::InvalidUtf8`] if `token` or `traceparent` is not valid UTF-8.
/// * [`EncodeError::MessageTooLong`] if `token` or `traceparent` has `2^31` bytes or more.
/// * [`EncodeError::OutputTooSmall`] if the encoded message does not fit in `out`.
///
/// On every error `out` is unchanged.
///
/// ```
/// use up_core::{TopicAddress, UAttributesRef, UUri, UUID};
/// use up_wire_protobuf_core::{
///     decode_uattributes, encode_uattributes, EncodeError, UriDescriptor,
/// };
///
/// let id = UUID::from_words(0x0190_0000_0000_7000, 0x8000_0000_0000_0001);
/// let topic = UUri::local(0x10AB, 1, 1, 0x8001).expect("valid topic");
/// let header = UAttributesRef::publish(id, TopicAddress::new(&topic).expect("topic"))
///     .expect("valid header");
/// let mut out = [0u8; 64];
/// let len = encode_uattributes(&header, &mut out)?;
/// let decoded = decode_uattributes(UriDescriptor::Current, &out[..len]).expect("decodes");
/// assert_eq!(decoded.as_attributes_ref(), Ok(header));
/// # Ok::<(), EncodeError>(())
/// ```
pub fn encode_uattributes(
    value: &UAttributesRef<'_>,
    out: &mut [u8],
) -> Result<usize, EncodeError> {
    let total = match encoded_uattributes_len(value) {
        Ok(len) => len,
        Err(error) => return Err(error),
    };
    if total > out.len() {
        return Err(EncodeError::OutputTooSmall);
    }
    match write_uattributes_at(value, out, 0) {
        Some(written) => Ok(written),
        None => Err(EncodeError::OutputTooSmall),
    }
}

/// Encode `value` as a canonical current-descriptor protobuf `UMessage`
/// (`UPProtocol.Wires.Protobuf.writeMessage?`) at the start of `out`. Returns
/// the number of bytes written.
///
/// When `value.attributes` is `None` or encodes to zero bytes (all default
/// fields), field 1 (`attributes`) is omitted, matching
/// `UPProtocol.Wires.Protobuf.umessage`. Field 2 (`payload`) preserves the
/// distinction between `None` (omitted) and `Some(&[])` (`0x12, 0x00`).
///
/// # Errors
///
/// * [`EncodeError::InvalidUtf8`] if `attributes.token` or
///   `attributes.traceparent` is not valid UTF-8.
/// * [`EncodeError::MessageTooLong`] if `token`, `traceparent`, the encoded
///   `attributes` submessage, or `payload` has `2^31` bytes or more.
/// * [`EncodeError::OutputTooSmall`] if the encoded message does not fit in `out`.
///
/// On every error `out` is unchanged.
///
/// ```
/// use up_core::{EncodingId, TopicAddress, UMessage, UUri, UUID};
/// use up_wire_protobuf_core::{
///     decode_umessage, encode_umessage, EncodeError, UriDescriptor,
/// };
///
/// let id = UUID::from_words(0x0190_0000_0000_7000, 0x8000_0000_0000_0001);
/// let topic = UUri::local(0x10AB, 1, 1, 0x8001).expect("valid topic");
/// let msg = UMessage::publish(id, TopicAddress::new(&topic).expect("topic"))
///     .expect("valid message")
///     .with_payload(EncodingId(2), b"hi");
/// let mut out = [0u8; 64];
/// let len = encode_umessage(&msg, &mut out)?;
/// let decoded = decode_umessage(UriDescriptor::Current, &out[..len]).expect("decodes");
/// assert_eq!(decoded.as_umessage(), Ok(msg));
/// # Ok::<(), EncodeError>(())
/// ```
pub fn encode_umessage(value: &UMessage<'_>, out: &mut [u8]) -> Result<usize, EncodeError> {
    let attrs_body_len = match &value.attributes {
        Some(attrs) => match encoded_uattributes_len(attrs) {
            Ok(len) => len,
            Err(error) => return Err(error),
        },
        None => 0,
    };
    let attrs_field_len = if attrs_body_len == 0 {
        0
    } else {
        match block_len_for(attrs_body_len) {
            Some(len) => len,
            None => return Err(EncodeError::MessageTooLong),
        }
    };
    let payload = value.payload;
    let payload_field_len = match payload {
        Some(bytes) => match block_len(bytes) {
            Some(len) => len,
            None => return Err(EncodeError::MessageTooLong),
        },
        None => 0,
    };
    let total = match add_len(attrs_field_len, payload_field_len) {
        Ok(sum) => sum,
        Err(error) => return Err(error),
    };
    if total > out.len() {
        return Err(EncodeError::OutputTooSmall);
    }
    let mut offset: usize = 0;
    if attrs_body_len > 0 {
        if let Some(attrs) = &value.attributes {
            let Some(len64) = representable_len_u64(attrs_body_len) else {
                return Err(EncodeError::MessageTooLong);
            };
            let Some(next) = put_byte(out, offset, MSG_ATTRIBUTES_KEY) else {
                return Err(EncodeError::OutputTooSmall);
            };
            let Some(body_start) = put_varint(out, next, len64) else {
                return Err(EncodeError::OutputTooSmall);
            };
            let Some(after_attrs) = write_uattributes_at(attrs, out, body_start) else {
                return Err(EncodeError::OutputTooSmall);
            };
            offset = after_attrs;
        }
    }
    match put_opt_block(out, offset, MSG_PAYLOAD_KEY, payload) {
        Some(written) => Ok(written),
        None => Err(EncodeError::OutputTooSmall),
    }
}

/// Read one `uint32` varint field (`readVar 5` + `< 2^32`) whose body starts at `start`.
fn read_uint32_field(
    wire_type: u8,
    bytes: &[u8],
    start: usize,
) -> Result<(u32, usize), DecodeError> {
    if wire_type != 0 {
        return Err(DecodeError::Malformed);
    }
    let Some(body) = bytes.get(start..) else {
        return Err(DecodeError::Malformed);
    };
    let (value, size) = match read_uint32(body) {
        Ok(pair) => pair,
        Err(VarintError::Malformed) => return Err(DecodeError::Malformed),
        Err(VarintError::OutOfRange) => return Err(DecodeError::OutOfRange),
    };
    // Cannot wrap: the varint lies within `bytes`.
    Ok((value, start.wrapping_add(size)))
}

/// Read and merge one length-delimited `UUID` submessage field (`id` or `reqid`)
/// whose body starts at `start`.
fn read_uuid_field(
    prev: Option<UUID>,
    wire_type: u8,
    bytes: &[u8],
    start: usize,
) -> Result<(UUID, usize), DecodeError> {
    let (first, stop) = match read_block(wire_type, bytes, start) {
        Ok(span) => span,
        Err(error) => return Err(error),
    };
    let Some(sub) = byte_span(bytes, first, stop) else {
        return Err(DecodeError::Malformed);
    };
    let (init_msb, init_lsb) = match prev {
        Some(existing) => (existing.msb(), existing.lsb()),
        None => (0, 0),
    };
    match read_uuid_into(sub, init_msb, init_lsb) {
        Ok(merged) => Ok((merged, stop)),
        Err(error) => Err(error),
    }
}

/// Read and merge one length-delimited `UUri` submessage field (`source` or
/// `sink`) whose body starts at `start` within a slice starting at `base`.
fn read_uri_submessage(
    descriptor: UriDescriptor,
    prev: Option<UriFields>,
    wire_type: u8,
    bytes: &[u8],
    start: usize,
    base: usize,
) -> Result<(UriFields, usize), DecodeError> {
    let (first, stop) = match read_block(wire_type, bytes, start) {
        Ok(span) => span,
        Err(error) => return Err(error),
    };
    let Some(sub) = byte_span(bytes, first, stop) else {
        return Err(DecodeError::Malformed);
    };
    let frag = match read_uri_fields(descriptor, sub) {
        Ok(fields) => fields,
        Err(error) => return Err(error),
    };
    // Cannot wrap: `base + first <= outer_bytes.len()`.
    Ok((merge_uri_fields(prev, frag, base.wrapping_add(first)), stop))
}

/// Read and UTF-8 validate one length-delimited `string` field (`token` or
/// `traceparent`), returning its outer-buffer span `(abs_first, abs_stop)` and
/// the local end offset `stop`.
fn read_utf8_field(
    wire_type: u8,
    bytes: &[u8],
    start: usize,
    base: usize,
) -> Result<((usize, usize), usize), DecodeError> {
    let (first, stop) = match read_block(wire_type, bytes, start) {
        Ok(span) => span,
        Err(error) => return Err(error),
    };
    if !is_valid_utf8_range(bytes, first, stop) {
        return Err(DecodeError::Malformed);
    }
    // Cannot wrap: `base + first <= base + stop <= outer_bytes.len()`.
    Ok(((base.wrapping_add(first), base.wrapping_add(stop)), stop))
}

/// Process one `UAttributes` field whose key is `key` and whose body starts at
/// `start` within `bytes` (which begins at offset `base` in the outer input).
fn read_attributes_field(
    descriptor: UriDescriptor,
    acc: &mut AttrFields,
    key: WireTag,
    bytes: &[u8],
    start: usize,
    base: usize,
) -> Result<usize, DecodeError> {
    let field_number = key.field_number();
    let wire_type = key.wire_type();
    if field_number == 1 {
        let (merged, stop) = match read_uuid_field(acc.id, wire_type, bytes, start) {
            Ok(pair) => pair,
            Err(error) => return Err(error),
        };
        acc.id = Some(merged);
        return Ok(stop);
    }
    if field_number == 2 {
        let (val, stop) = match read_code(wire_type, bytes, start) {
            Ok(pair) => pair,
            Err(error) => return Err(error),
        };
        acc.kind_raw = val;
        return Ok(stop);
    }
    if field_number == 3 {
        let (merged, stop) =
            match read_uri_submessage(descriptor, acc.source, wire_type, bytes, start, base) {
                Ok(pair) => pair,
                Err(error) => return Err(error),
            };
        acc.source = Some(merged);
        return Ok(stop);
    }
    if field_number == 4 {
        let (merged, stop) =
            match read_uri_submessage(descriptor, acc.sink, wire_type, bytes, start, base) {
                Ok(pair) => pair,
                Err(error) => return Err(error),
            };
        acc.sink = Some(merged);
        return Ok(stop);
    }
    if field_number == 5 {
        let (val, stop) = match read_code(wire_type, bytes, start) {
            Ok(pair) => pair,
            Err(error) => return Err(error),
        };
        acc.priority = val;
        return Ok(stop);
    }
    if field_number == 6 {
        let (val, stop) = match read_uint32_field(wire_type, bytes, start) {
            Ok(pair) => pair,
            Err(error) => return Err(error),
        };
        acc.ttl = val;
        return Ok(stop);
    }
    if field_number == 7 {
        let (val, stop) = match read_uint32_field(wire_type, bytes, start) {
            Ok(pair) => pair,
            Err(error) => return Err(error),
        };
        acc.permission_level = Some(val);
        return Ok(stop);
    }
    if field_number == 8 {
        let (val, stop) = match read_code(wire_type, bytes, start) {
            Ok(pair) => pair,
            Err(error) => return Err(error),
        };
        acc.commstatus = Some(UStatusCode::from_raw(val));
        return Ok(stop);
    }
    if field_number == 9 {
        let (merged, stop) = match read_uuid_field(acc.request_id, wire_type, bytes, start) {
            Ok(pair) => pair,
            Err(error) => return Err(error),
        };
        acc.request_id = Some(merged);
        return Ok(stop);
    }
    if field_number == 10 {
        let (span, stop) = match read_utf8_field(wire_type, bytes, start, base) {
            Ok(pair) => pair,
            Err(error) => return Err(error),
        };
        acc.token_span = Some(span);
        return Ok(stop);
    }
    if field_number == 11 {
        let (span, stop) = match read_utf8_field(wire_type, bytes, start, base) {
            Ok(pair) => pair,
            Err(error) => return Err(error),
        };
        acc.traceparent_span = Some(span);
        return Ok(stop);
    }
    if field_number == 12 {
        let (val, stop) = match read_uint32_field(wire_type, bytes, start) {
            Ok(pair) => pair,
            Err(error) => return Err(error),
        };
        if val >= ENCODING_LIMIT {
            return Err(DecodeError::OutOfRange);
        }
        acc.encoding = Some(EncodingId(low_u16(val)));
        return Ok(stop);
    }
    skip_unknown(field_number, wire_type, bytes, start)
}

/// Scan and merge one `UAttributes` byte fragment into `acc`
/// (`UPProtocol.Wires.Protobuf.readAttributes` under the GD-1 bound).
fn read_attributes_into(
    descriptor: UriDescriptor,
    acc: &mut AttrFields,
    bytes: &[u8],
    base: usize,
) -> Result<(), DecodeError> {
    let mut offset: usize = 0;
    while let Some(rest) = bytes.get(offset..) {
        if rest.is_empty() {
            return Ok(());
        }
        let Some((key, key_len)) = read_tag(rest) else {
            return Err(DecodeError::Malformed);
        };
        // Cannot wrap: the key lies within `bytes`.
        let start = offset.wrapping_add(key_len);
        match read_attributes_field(descriptor, acc, key, bytes, start, base) {
            Ok(stop) => offset = stop,
            Err(error) => return Err(error),
        }
    }
    Err(DecodeError::Malformed)
}

/// Resolve an optional outer-buffer byte span into a borrowed slice.
pub(crate) fn resolve_span(
    bytes: &[u8],
    span: Option<(usize, usize)>,
) -> Result<Option<&[u8]>, DecodeError> {
    match span {
        Some((first, stop)) => match byte_span(bytes, first, stop) {
            Some(slice) => Ok(Some(slice)),
            None => Err(DecodeError::Malformed),
        },
        None => Ok(None),
    }
}

/// Convert an optional merged `UriFields` accumulator into an optional `UUri`
/// under `descriptor` (`Option.mapM (convert? d)`).
pub(crate) fn convert_opt_uri(
    descriptor: UriDescriptor,
    outer_bytes: &[u8],
    fields: Option<UriFields>,
) -> Result<Option<UUri>, DecodeError> {
    match fields {
        Some(uri_fields) => match convert_uri_fields(descriptor, outer_bytes, uri_fields) {
            Ok(uri) => Ok(Some(uri)),
            Err(error) => Err(error),
        },
        None => Ok(None),
    }
}

/// Finalize merged `AttrFields` by converting `source` and `sink` under
/// `descriptor` and borrowing validated `token` and `traceparent` spans from
/// `outer_bytes` (`UPProtocol.Wires.Protobuf.finalizeAttributes`).
fn finalize_attributes<'a>(
    descriptor: UriDescriptor,
    outer_bytes: &'a [u8],
    fields: &AttrFields,
) -> Result<DecodedAttributes<'a>, DecodeError> {
    let source = match convert_opt_uri(descriptor, outer_bytes, fields.source) {
        Ok(uri) => uri,
        Err(error) => return Err(error),
    };
    let sink = match convert_opt_uri(descriptor, outer_bytes, fields.sink) {
        Ok(uri) => uri,
        Err(error) => return Err(error),
    };
    let token = match resolve_span(outer_bytes, fields.token_span) {
        Ok(slice) => slice,
        Err(error) => return Err(error),
    };
    let traceparent = match resolve_span(outer_bytes, fields.traceparent_span) {
        Ok(slice) => slice,
        Err(error) => return Err(error),
    };
    Ok(DecodedAttributes {
        id: fields.id,
        kind_raw: fields.kind_raw,
        source,
        sink,
        priority: fields.priority,
        ttl: fields.ttl,
        permission_level: fields.permission_level,
        commstatus: fields.commstatus,
        request_id: fields.request_id,
        token,
        traceparent,
        encoding: fields.encoding,
    })
}

/// Finalize merged `AttrFields` directly into an owned [`up_core::UAttributes`]
/// without constructing an intermediate [`DecodedAttributes`] on the stack.
pub(crate) fn finalize_into_owned_attributes<const TOKEN_CAP: usize, const TRACE_CAP: usize>(
    descriptor: UriDescriptor,
    outer_bytes: &[u8],
    fields: &AttrFields,
    out: &mut up_core::attributes::UAttributes<TOKEN_CAP, TRACE_CAP>,
) -> Result<(), UStatusCode> {
    let source = match convert_opt_uri(descriptor, outer_bytes, fields.source) {
        Ok(uri) => uri,
        Err(error) => return Err(error.to_status_code()),
    };
    let sink = match convert_opt_uri(descriptor, outer_bytes, fields.sink) {
        Ok(uri) => uri,
        Err(error) => return Err(error.to_status_code()),
    };
    let token = match resolve_span(outer_bytes, fields.token_span) {
        Ok(slice) => slice,
        Err(error) => return Err(error.to_status_code()),
    };
    let traceparent = match resolve_span(outer_bytes, fields.traceparent_span) {
        Ok(slice) => slice,
        Err(error) => return Err(error.to_status_code()),
    };
    let kind = match UMessageType::from_i32(fields.kind_raw) {
        Ok(k) => k,
        Err(error) => return Err(error.to_status_code()),
    };
    let view = UAttributesRef {
        kind,
        id: fields.id,
        source: match &source {
            Some(u) => Some(u),
            None => None,
        },
        sink: match &sink {
            Some(u) => Some(u),
            None => None,
        },
        priority: fields.priority,
        ttl: fields.ttl,
        permission_level: fields.permission_level,
        token,
        request_id: fields.request_id,
        commstatus: fields.commstatus,
        traceparent,
        encoding: fields.encoding,
    };
    match out.copy_from_raw_ref(&view) {
        Ok(()) => Ok(()),
        Err(error) => Err(error.to_status_code()),
    }
}

/// Decode a standalone protobuf `UAttributes` message directly into `out` in
/// place, leaving `out` unchanged on every refusal.
pub(crate) fn decode_uattributes_into<const TOKEN_CAP: usize, const TRACE_CAP: usize>(
    descriptor: UriDescriptor,
    bytes: &[u8],
    out: &mut up_core::attributes::UAttributes<TOKEN_CAP, TRACE_CAP>,
) -> Result<(), UStatusCode> {
    let mut acc = AttrFields::EMPTY;
    if let Err(error) = read_attributes_into(descriptor, &mut acc, bytes, 0) {
        return Err(error.to_status_code());
    }
    finalize_into_owned_attributes(descriptor, bytes, &acc, out)
}

/// Decode a standalone protobuf `UAttributes` message under an explicitly
/// chosen [`UriDescriptor`] (`UPProtocol.Wires.Protobuf.uattributes?` under
/// the GD-1 group bound and `MAX_AUTHORITY_LEN`).
///
/// Merges repeated `id`, `source`, `sink`, and `reqid` submessage fragments,
/// width-checks every occurrence of `payload_encoding_id` (`< 65536`) and
/// every nested `UUri` numeric field before last-value-wins merging, enforces
/// strict UTF-8 on `token`/`traceparent`/`authority_name`, and skips unknown
/// fields and balanced groups under GD-1.
///
/// # Errors
///
/// * [`DecodeError::OutOfRange`] for out-of-range signed `int32` enums
///   (`type`, `priority`, `commstatus`), `uint32` scalars (`ttl`,
///   `permission_level`), `payload_encoding_id >= 65536`, or over-wide nested
///   `UUri` scalars.
/// * [`DecodeError::GroupDepthExceeded`] at the first skipped unknown group
///   opening a 65th nested group (including inside nested `UUID`/`UUri`
///   submessages).
/// * [`DecodeError::AuthorityTooLong`] when the winning nested `source` or
///   `sink` authority exceeds [`up_core::uri::MAX_AUTHORITY_LEN`] (128 bytes).
/// * [`DecodeError::Malformed`] for every other wire error, invalid UTF-8,
///   wrong wire type, or missing required `PackedAdapter` nested `UUri` field.
pub fn decode_uattributes(
    descriptor: UriDescriptor,
    bytes: &[u8],
) -> Result<DecodedAttributes<'_>, DecodeError> {
    let mut acc = AttrFields::EMPTY;
    if let Err(error) = read_attributes_into(descriptor, &mut acc, bytes, 0) {
        return Err(error);
    }
    finalize_attributes(descriptor, bytes, &acc)
}

/// Scan a `UMessage` stream into `attrs` and `payload_span`, merging repeated
/// field-1 (`attributes`) fragments and retaining explicit presence on field 2
/// (`payload`) (`UPProtocol.Wires.Protobuf.readMessage` under GD-1).
pub(crate) fn read_message_fields(
    descriptor: UriDescriptor,
    attrs: &mut AttrFields,
    bytes: &[u8],
) -> Result<Option<(usize, usize)>, DecodeError> {
    let mut payload_span: Option<(usize, usize)> = None;
    let mut offset: usize = 0;
    while let Some(rest) = bytes.get(offset..) {
        if rest.is_empty() {
            return Ok(payload_span);
        }
        let Some((key, key_len)) = read_tag(rest) else {
            return Err(DecodeError::Malformed);
        };
        // Cannot wrap: the key lies within `bytes`.
        let start = offset.wrapping_add(key_len);
        let field_number = key.field_number();
        let wire_type = key.wire_type();
        if field_number == 1 {
            let (first, stop) = match read_block(wire_type, bytes, start) {
                Ok(span) => span,
                Err(error) => return Err(error),
            };
            let Some(sub) = byte_span(bytes, first, stop) else {
                return Err(DecodeError::Malformed);
            };
            if let Err(error) = read_attributes_into(descriptor, attrs, sub, first) {
                return Err(error);
            }
            offset = stop;
        } else if field_number == 2 {
            let (first, stop) = match read_block(wire_type, bytes, start) {
                Ok(span) => span,
                Err(error) => return Err(error),
            };
            payload_span = Some((first, stop));
            offset = stop;
        } else {
            match skip_unknown(field_number, wire_type, bytes, start) {
                Ok(stop) => offset = stop,
                Err(error) => return Err(error),
            }
        }
    }
    Err(DecodeError::Malformed)
}

/// Decode a protobuf `UMessage` under an explicitly chosen [`UriDescriptor`]
/// (`UPProtocol.Wires.Protobuf.umessage?` under the GD-1 group bound and
/// `MAX_AUTHORITY_LEN`).
///
/// Merges repeated field-1 (`attributes`) fragments (including nested `id`,
/// `source`, `sink`, and `reqid` submessages across fragments), preserves the
/// distinction between an absent payload (`None`) and a present empty payload
/// (`Some(&[])`), and skips unknown fields and balanced groups under GD-1.
///
/// # Errors
///
/// Same failure classification as [`decode_uattributes`], plus wire errors in
/// the outer `UMessage` framing or field 2 (`payload`).
pub fn decode_umessage(
    descriptor: UriDescriptor,
    bytes: &[u8],
) -> Result<DecodedMessage<'_>, DecodeError> {
    let mut acc = AttrFields::EMPTY;
    let payload_span = match read_message_fields(descriptor, &mut acc, bytes) {
        Ok(span) => span,
        Err(error) => return Err(error),
    };
    let source = match convert_opt_uri(descriptor, bytes, acc.source) {
        Ok(uri) => uri,
        Err(error) => return Err(error),
    };
    let sink = match convert_opt_uri(descriptor, bytes, acc.sink) {
        Ok(uri) => uri,
        Err(error) => return Err(error),
    };
    let token = match resolve_span(bytes, acc.token_span) {
        Ok(slice) => slice,
        Err(error) => return Err(error),
    };
    let traceparent = match resolve_span(bytes, acc.traceparent_span) {
        Ok(slice) => slice,
        Err(error) => return Err(error),
    };
    let payload = match resolve_span(bytes, payload_span) {
        Ok(slice) => slice,
        Err(error) => return Err(error),
    };
    Ok(DecodedMessage {
        attributes: DecodedAttributes {
            id: acc.id,
            kind_raw: acc.kind_raw,
            source,
            sink,
            priority: acc.priority,
            ttl: acc.ttl,
            permission_level: acc.permission_level,
            commstatus: acc.commstatus,
            request_id: acc.request_id,
            token,
            traceparent,
            encoding: acc.encoding,
        },
        payload,
    })
}

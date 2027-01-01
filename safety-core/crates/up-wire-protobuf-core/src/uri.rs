// SPDX-License-Identifier: Apache-2.0
//! Protobuf codec for [`up_core::UUri`] (`uri.proto`).
//!
//! Encoding ([`encode_uuri`]) implements `UPProtocol.Wires.Protobuf.uri` using
//! the canonical current descriptor (fields `1`–`5`, eliding empty authority
//! and zero scalars). Decoding ([`decode_uuri`]) requires an explicit
//! [`UriDescriptor`] (`UPProtocol.Wires.Protobuf.Descriptor`) before scanning
//! (`dsn~uri-schema-generation-no-trial~1`), width-checking every known numeric
//! occurrence before last-value-wins merging under the GD-1 group bound and
//! the 128-byte [`up_core::uri::MAX_AUTHORITY_LEN`] capacity bound.

use crate::message::{
    block_len, byte_span, is_valid_utf8_range, put_block, put_byte, put_varint, read_block,
    skip_unknown, DecodeError, EncodeError,
};
use crate::tag::read_tag;
use crate::varint::{read_uint32, write_varint, VarintError};
use up_core::uri::{AuthorityName, EntityId, UUri, MAX_AUTHORITY_LEN};

/// Longest canonical protobuf `UUri` encoding for any [`up_core::UUri`]:
/// `131` bytes for a 128-byte authority (`0x0A`, 2-byte length varint, 128
/// bytes), plus `4` bytes each for `ue_type_id`, `ue_instance_id`, and
/// `resource_id`, plus `3` bytes for `ue_version_major` (`146` bytes total).
pub const MAX_UURI_LEN: usize = 146;

/// Protobuf wire key for `authority_name` (field 1, wire type 2).
const AUTHORITY_KEY: u8 = 0x0A;
/// Protobuf wire key for `ue_type_id` (field 2, wire type 0).
const TYPE_ID_KEY: u8 = 0x10;
/// Protobuf wire key for `ue_instance_id` (field 3, wire type 0).
const INSTANCE_ID_KEY: u8 = 0x18;
/// Protobuf wire key for `ue_version_major` (field 4, wire type 0).
const MAJOR_VERSION_KEY: u8 = 0x20;
/// Protobuf wire key for `resource_id` (field 5, wire type 0).
const RESOURCE_ID_KEY: u8 = 0x28;

/// Schema descriptor selected before decoding a protobuf `UUri`
/// (`UPProtocol.Wires.Protobuf.Descriptor`).
///
/// The caller must choose the descriptor from configuration rather than by
/// trial decoding (`dsn~uri-schema-generation-no-trial~1`,
/// `dsn~uri-schema-generation-adapter-explicit~1`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
pub enum UriDescriptor {
    /// Canonical uProtocol `UUri` descriptor: separate `ue_type_id` (field 2,
    /// `< 65536`), `ue_instance_id` (field 3, `< 65536`), `ue_version_major`
    /// (field 4, `< 256`), and `resource_id` (field 5, `< 65536`), with
    /// implicit empty/zero defaults.
    Current,
    /// Explicit `v1.6.0-alpha` Stage-5 packed-entity adapter: `authority_name`
    /// (field 1), packed 32-bit `ue_id` (field 2, `< 2^32`, low 16 bits
    /// `ue_type_id`, high 16 bits `ue_instance_id`), `ue_version_major`
    /// (field 3, `< 256`), and `resource_id` (field 4, `< 65536`).
    ///
    /// All four fields (`1`–`4`) must physically occur on the wire (explicit
    /// empty authority or zero scalars are kept; omitted fields fail closed
    /// per `dsn~uri-schema-generation-no-default~3`). Field `5` is unknown and
    /// skipped by wire type.
    PackedAdapter,
}

impl PartialEq for UriDescriptor {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Current, Self::Current) => true,
            (Self::PackedAdapter, Self::PackedAdapter) => true,
            _ => false,
        }
    }
}

impl Eq for UriDescriptor {}

#[cfg(not(charon))]
impl core::hash::Hash for UriDescriptor {
    #[inline]
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        let disc: u8 = match self {
            Self::Current => 0,
            Self::PackedAdapter => 1,
        };
        disc.hash(state);
    }
}

impl UriDescriptor {
    /// Whether `field_number` is a known numeric scalar field under `self`
    /// (`UPProtocol.Wires.Protobuf.knownUriNumeric`).
    #[must_use]
    pub const fn is_known_numeric_field(self, field_number: u32) -> bool {
        match self {
            Self::Current => {
                field_number == 2 || field_number == 3 || field_number == 4 || field_number == 5
            }
            Self::PackedAdapter => field_number == 2 || field_number == 3 || field_number == 4,
        }
    }

    /// Exclusive upper bound for a known numeric `field_number` under `self`
    /// (`UPProtocol.Wires.Protobuf.limit`), or `0` for non-numeric or unknown
    /// field numbers.
    #[must_use]
    pub const fn numeric_limit(self, field_number: u32) -> u64 {
        match self {
            Self::Current => {
                if field_number == 2 || field_number == 3 || field_number == 5 {
                    65_536
                } else if field_number == 4 {
                    256
                } else {
                    0
                }
            }
            Self::PackedAdapter => {
                if field_number == 2 {
                    0x1_0000_0000
                } else if field_number == 3 {
                    256
                } else if field_number == 4 {
                    65_536
                } else {
                    0
                }
            }
        }
    }
}

/// Extract the low 16 bits of a 32-bit word without raw narrowing casts.
pub(crate) const fn low_u16(value: u32) -> u16 {
    let [b0, b1, _, _] = value.to_le_bytes();
    u16::from_le_bytes([b0, b1])
}

/// Extract the low 8 bits of a 32-bit word without raw narrowing casts.
const fn low_u8_of_u32(value: u32) -> u8 {
    let [b0, _, _, _] = value.to_le_bytes();
    b0
}

/// Encoded byte length of one optional zero-elided unsigned scalar field
/// (`UPProtocol.Wires.Protobuf.scalar`).
pub(crate) fn scalar_len(value: u64) -> usize {
    if value == 0 {
        0
    } else {
        let (_, size) = write_varint(value);
        // Cannot wrap: `size <= 10`.
        size.wrapping_add(1)
    }
}

/// Write one optional zero-elided unsigned scalar field
/// (`UPProtocol.Wires.Protobuf.scalar`).
pub(crate) fn put_scalar(out: &mut [u8], offset: usize, key: u8, value: u64) -> Option<usize> {
    if value == 0 {
        return Some(offset);
    }
    let Some(next) = put_byte(out, offset, key) else {
        return None;
    };
    put_varint(out, next, value)
}

/// Total canonical encoded byte length of `value`
/// (`UPProtocol.Wires.Protobuf.uri`).
pub(crate) fn encoded_uuri_len(value: &UUri) -> Option<usize> {
    let host = value.authority_bytes();
    let host_len = if host.is_empty() {
        0
    } else {
        match block_len(host) {
            Some(len) => len,
            None => return None,
        }
    };
    let type_len = scalar_len(u64::from(value.uentity_type_id()));
    let instance_len = scalar_len(u64::from(value.uentity_instance_id()));
    let major_len = scalar_len(u64::from(value.uentity_major_version()));
    let resource_len = scalar_len(u64::from(value.resource_id()));
    // Cannot wrap: `host_len <= 131` and the four scalars total at most `15`.
    Some(
        host_len
            .wrapping_add(type_len)
            .wrapping_add(instance_len)
            .wrapping_add(major_len)
            .wrapping_add(resource_len),
    )
}

/// Write `value` starting at `initial_offset` in `out` using the canonical
/// current descriptor (`UPProtocol.Wires.Protobuf.uri`).
pub(crate) fn write_uuri_at(value: &UUri, out: &mut [u8], initial_offset: usize) -> Option<usize> {
    let host = value.authority_bytes();
    let mut offset = initial_offset;
    if !host.is_empty() {
        let Some(next) = put_block(out, offset, AUTHORITY_KEY, host) else {
            return None;
        };
        offset = next;
    }
    let Some(offset) = put_scalar(out, offset, TYPE_ID_KEY, u64::from(value.uentity_type_id()))
    else {
        return None;
    };
    let Some(offset) = put_scalar(
        out,
        offset,
        INSTANCE_ID_KEY,
        u64::from(value.uentity_instance_id()),
    ) else {
        return None;
    };
    let Some(offset) = put_scalar(
        out,
        offset,
        MAJOR_VERSION_KEY,
        u64::from(value.uentity_major_version()),
    ) else {
        return None;
    };
    put_scalar(out, offset, RESOURCE_ID_KEY, u64::from(value.resource_id()))
}

/// Write `value` at the start of `out` using the canonical current descriptor.
fn write_uuri(value: &UUri, out: &mut [u8]) -> Option<usize> {
    let host = value.authority_bytes();
    let mut offset: usize = 0;
    if !host.is_empty() {
        let Some(next) = put_block(out, offset, AUTHORITY_KEY, host) else {
            return None;
        };
        offset = next;
    }
    let Some(offset) = put_scalar(out, offset, TYPE_ID_KEY, u64::from(value.uentity_type_id()))
    else {
        return None;
    };
    let Some(offset) = put_scalar(
        out,
        offset,
        INSTANCE_ID_KEY,
        u64::from(value.uentity_instance_id()),
    ) else {
        return None;
    };
    let Some(offset) = put_scalar(
        out,
        offset,
        MAJOR_VERSION_KEY,
        u64::from(value.uentity_major_version()),
    ) else {
        return None;
    };
    put_scalar(out, offset, RESOURCE_ID_KEY, u64::from(value.resource_id()))
}

/// Encode `value` as a canonical current-descriptor protobuf `UUri` message
/// (`UPProtocol.Wires.Protobuf.uri`) at the start of `out`. Returns the number
/// of bytes written (at most [`MAX_UURI_LEN`]).
///
/// An empty authority and any zero scalar are omitted, so an all-zero local
/// address encodes as the empty message. Bytes of `out` past the returned
/// length are left alone.
///
/// # Errors
///
/// [`EncodeError::OutputTooSmall`] if the message does not fit. `out` is then
/// unchanged. No other error occurs.
///
/// ```
/// use up_core::{AuthorityName, EntityId, UUri};
/// use up_wire_protobuf_core::{
///     decode_uuri, encode_uuri, EncodeError, UriDescriptor, MAX_UURI_LEN,
/// };
///
/// let host: AuthorityName = "vehicle-1".parse().expect("valid host");
/// let uri = UUri::new(host, EntityId::from_parts(0x10A, 2), 1, 0x8001).expect("valid UUri");
/// let mut out = [0u8; MAX_UURI_LEN];
/// let length = encode_uuri(&uri, &mut out)?;
/// assert_eq!(decode_uuri(UriDescriptor::Current, &out[..length]), Ok(uri));
/// # Ok::<(), EncodeError>(())
/// ```
pub fn encode_uuri(value: &UUri, out: &mut [u8]) -> Result<usize, EncodeError> {
    let Some(total) = encoded_uuri_len(value) else {
        return Err(EncodeError::OutputTooSmall);
    };
    // Last refusal. `write_uuri` writes exactly `total` bytes, so `out` is
    // unchanged on every error.
    if total > out.len() {
        return Err(EncodeError::OutputTooSmall);
    }
    match write_uuri(value, out) {
        Some(written) => Ok(written),
        None => Err(EncodeError::OutputTooSmall),
    }
}

/// Raw decoded `UUri` field occurrences before descriptor conversion
/// (`UPProtocol.Wires.Protobuf.Fields`).
#[derive(Copy, Clone)]
pub(crate) struct UriFields {
    host_span: Option<(usize, usize)>,
    entity: Option<u32>,
    third: Option<u32>,
    fourth: Option<u32>,
    fifth: Option<u32>,
}

/// Merge a newly scanned `UUri` submessage fragment `frag` (whose `host_span`,
/// if present, is relative to `base_offset` in the outer message buffer) into
/// `acc`, preserving earlier field occurrences when absent from `frag`.
pub(crate) fn merge_uri_fields(
    acc: Option<UriFields>,
    frag: UriFields,
    base_offset: usize,
) -> UriFields {
    let mut merged = match acc {
        Some(prev) => prev,
        None => UriFields {
            host_span: None,
            entity: None,
            third: None,
            fourth: None,
            fifth: None,
        },
    };
    if let Some((first, stop)) = frag.host_span {
        merged.host_span = Some((
            base_offset.wrapping_add(first),
            base_offset.wrapping_add(stop),
        ));
    }
    if let Some(v) = frag.entity {
        merged.entity = Some(v);
    }
    if let Some(v) = frag.third {
        merged.third = Some(v);
    }
    if let Some(v) = frag.fourth {
        merged.fourth = Some(v);
    }
    if let Some(v) = frag.fifth {
        merged.fifth = Some(v);
    }
    merged
}

/// Read one width-checked numeric `UUri` scalar whose body starts at `start`.
fn read_uri_scalar(
    descriptor: UriDescriptor,
    field_number: u32,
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
    if u64::from(value) >= descriptor.numeric_limit(field_number) {
        return Err(DecodeError::OutOfRange);
    }
    // Cannot wrap: the varint lies within `bytes`.
    Ok((value, start.wrapping_add(size)))
}

/// Process one `UUri` field whose key ends at `start`.
fn read_uri_field(
    descriptor: UriDescriptor,
    seen: UriFields,
    field_number: u32,
    wire_type: u8,
    bytes: &[u8],
    start: usize,
) -> Result<(UriFields, usize), DecodeError> {
    if field_number == 1 {
        let (first, stop) = match read_block(wire_type, bytes, start) {
            Ok(span) => span,
            Err(error) => return Err(error),
        };
        if !is_valid_utf8_range(bytes, first, stop) {
            return Err(DecodeError::Malformed);
        }
        let mut next = seen;
        next.host_span = Some((first, stop));
        return Ok((next, stop));
    }
    if descriptor.is_known_numeric_field(field_number) {
        let (value, stop) = match read_uri_scalar(descriptor, field_number, wire_type, bytes, start)
        {
            Ok(pair) => pair,
            Err(error) => return Err(error),
        };
        let mut next = seen;
        if field_number == 2 {
            next.entity = Some(value);
        } else if field_number == 3 {
            next.third = Some(value);
        } else if field_number == 4 {
            next.fourth = Some(value);
        } else if field_number == 5 {
            next.fifth = Some(value);
        } else {
            return Err(DecodeError::Malformed);
        }
        return Ok((next, stop));
    }
    match skip_unknown(field_number, wire_type, bytes, start) {
        Ok(stop) => Ok((seen, stop)),
        Err(error) => Err(error),
    }
}

/// Scan all wire fields of a `UUri` message under `descriptor`
/// (`UPProtocol.Wires.Protobuf.fields?` under the GD-1 bound).
pub(crate) fn read_uri_fields(
    descriptor: UriDescriptor,
    bytes: &[u8],
) -> Result<UriFields, DecodeError> {
    let mut seen = UriFields {
        host_span: None,
        entity: None,
        third: None,
        fourth: None,
        fifth: None,
    };
    let mut offset: usize = 0;
    while let Some(rest) = bytes.get(offset..) {
        if rest.is_empty() {
            return Ok(seen);
        }
        let Some((key, key_len)) = read_tag(rest) else {
            return Err(DecodeError::Malformed);
        };
        // Cannot wrap: the key lies within `bytes`.
        let start = offset.wrapping_add(key_len);
        match read_uri_field(
            descriptor,
            seen,
            key.field_number(),
            key.wire_type(),
            bytes,
            start,
        ) {
            Ok((next, stop)) => {
                seen = next;
                offset = stop;
            }
            Err(error) => return Err(error),
        }
    }
    Err(DecodeError::Malformed)
}

/// Copy a validated UTF-8 authority span into an [`AuthorityName`], failing
/// with [`DecodeError::AuthorityTooLong`] when the span exceeds
/// [`MAX_AUTHORITY_LEN`] (128 bytes).
fn build_authority(bytes: &[u8], span: (usize, usize)) -> Result<AuthorityName, DecodeError> {
    let (first, stop) = span;
    let Some(host_bytes) = byte_span(bytes, first, stop) else {
        return Err(DecodeError::Malformed);
    };
    if host_bytes.len() > MAX_AUTHORITY_LEN {
        return Err(DecodeError::AuthorityTooLong);
    }
    match AuthorityName::from_utf8_bytes(host_bytes) {
        Ok(authority) => Ok(authority),
        Err(_) => Err(DecodeError::Malformed),
    }
}

/// Finalize scanned `UUri` fields under `descriptor`
/// (`UPProtocol.Wires.Protobuf.convert?`), enforcing [`MAX_AUTHORITY_LEN`].
pub(crate) fn convert_uri_fields(
    descriptor: UriDescriptor,
    bytes: &[u8],
    fields: UriFields,
) -> Result<UUri, DecodeError> {
    match descriptor {
        UriDescriptor::Current => {
            let type_id = match fields.entity {
                Some(v) => low_u16(v),
                None => 0,
            };
            let instance_id = match fields.third {
                Some(v) => low_u16(v),
                None => 0,
            };
            let major = match fields.fourth {
                Some(v) => low_u8_of_u32(v),
                None => 0,
            };
            let resource_id = match fields.fifth {
                Some(v) => low_u16(v),
                None => 0,
            };
            let authority = match fields.host_span {
                Some(span) => match build_authority(bytes, span) {
                    Ok(auth) => auth,
                    Err(error) => return Err(error),
                },
                None => AuthorityName::empty(),
            };
            Ok(UUri::from_packed_fields(
                authority,
                EntityId::from_parts(type_id, instance_id),
                major,
                resource_id,
            ))
        }
        UriDescriptor::PackedAdapter => {
            // Check physical presence of all four ancestor fields before
            // checking authority capacity (`dsn~uri-schema-generation-no-default~3`).
            let Some(host_span) = fields.host_span else {
                return Err(DecodeError::Malformed);
            };
            let Some(packed) = fields.entity else {
                return Err(DecodeError::Malformed);
            };
            let Some(major_u32) = fields.third else {
                return Err(DecodeError::Malformed);
            };
            let Some(resource_u32) = fields.fourth else {
                return Err(DecodeError::Malformed);
            };
            let authority = match build_authority(bytes, host_span) {
                Ok(auth) => auth,
                Err(error) => return Err(error),
            };
            Ok(UUri::from_packed_fields(
                authority,
                EntityId::from_packed(packed),
                low_u8_of_u32(major_u32),
                low_u16(resource_u32),
            ))
        }
    }
}

/// Decode a protobuf `UUri` message under an explicitly chosen
/// [`UriDescriptor`] (`UPProtocol.Wires.Protobuf.uri?` under the GD-1 group
/// bound and [`MAX_AUTHORITY_LEN`] authority capacity bound).
///
/// Every known numeric occurrence is width-checked before last-value-wins
/// merging (`req~uri-data-model-proto-read-width-type-id~2`,
/// `req~uri-data-model-proto-read-width-instance-id~2`,
/// `req~uri-data-model-proto-read-width-version-major~2`,
/// `req~uri-data-model-proto-read-width-resource-id~2`). Well-formed unknown
/// fields and balanced groups are skipped by wire type. Zero instances and
/// non-host-grammar UTF-8 authorities decode raw, matching `UUri.fromFields?`;
/// call [`UUri::validate`] to enforce checked-use `wellFormed` invariants.
///
/// # Errors
///
/// * [`DecodeError::OutOfRange`] when any known numeric occurrence exceeds its
///   descriptor-specific bound (or `u32::MAX`).
/// * [`DecodeError::GroupDepthExceeded`] at the first skipped unknown group
///   that would open a 65th nested group (GD-1).
/// * [`DecodeError::AuthorityTooLong`] when the winning valid UTF-8 authority
///   exceeds [`MAX_AUTHORITY_LEN`] (128 bytes).
/// * [`DecodeError::Malformed`] for every other wire failure, invalid UTF-8
///   authority, wrong wire type, or missing required field under
///   [`UriDescriptor::PackedAdapter`].
///
/// ```
/// use up_wire_protobuf_core::{decode_uuri, DecodeError, UriDescriptor};
///
/// // Stage-5 packed-adapter vector: explicit empty authority, packed ue_id 0x0001_0001,
/// // major 1, resource 0.
/// let packed = [0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x20, 0x00];
/// let uri = decode_uuri(UriDescriptor::PackedAdapter, &packed)?;
/// assert_eq!(
///     (
///         uri.authority_bytes(),
///         uri.uentity_type_id(),
///         uri.uentity_instance_id(),
///         uri.uentity_major_version(),
///         uri.resource_id(),
///     ),
///     (&b""[..], 1, 1, 1, 0)
/// );
/// // Omitting the authority tag fails closed under PackedAdapter.
/// assert_eq!(
///     decode_uuri(UriDescriptor::PackedAdapter, &packed[2..]),
///     Err(DecodeError::Malformed)
/// );
/// # Ok::<(), DecodeError>(())
/// ```
pub fn decode_uuri(descriptor: UriDescriptor, bytes: &[u8]) -> Result<UUri, DecodeError> {
    let fields = match read_uri_fields(descriptor, bytes) {
        Ok(fields) => fields,
        Err(error) => return Err(error),
    };
    convert_uri_fields(descriptor, bytes, fields)
}

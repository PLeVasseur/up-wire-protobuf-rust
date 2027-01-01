// SPDX-License-Identifier: Apache-2.0
//! Error types and field helpers shared by the `uuid`, `uri`, `status`, and `codec` modules.
//!
//! Decoders read a message from a borrowed byte slice with absolute offsets:
//! a field key is read with [`crate::tag::read_tag`], and the field body
//! starts at the offset right after the key. Unknown fields are skipped with
//! [`crate::skip::skip_field`], so the GD-1 bound of 64 open groups applies.
//!
//! The `put_*` writers store into a caller-provided `&mut [u8]` from an offset
//! and return the offset after the last byte, or `None` when the output is too
//! short. They write as they go, so the public encoders measure first and call
//! them only when the whole message fits. Bytes are copied one at a time, so
//! no `memcpy` is linked.

use crate::skip::{skip_field, GroupStackLimit};
use crate::varint::{read_length_delimited, write_varint, VarintError};
use up_core::status::UStatusCode;

/// Why a protobuf message could not be decoded.
///
/// ```
/// use up_wire_protobuf_core::{decode_uuid, DecodeError};
///
/// // Field 1 of a UUID must be `fixed64` (wire type 1), not a varint.
/// assert_eq!(decode_uuid(&[0x08, 0x01]), Err(DecodeError::Malformed));
/// ```
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub enum DecodeError {
    /// An invalid key, a truncated body, a wrong wire type on a known field,
    /// invalid UTF-8, missing required `PackedAdapter` fields, or an invalid
    /// embedded `Any` envelope. The pinned specification rejects the same input.
    Malformed,
    /// A complete varint does not fit its field width (signed 32-bit for
    /// `UStatus.code`, or the descriptor-specific numeric bound for `UUri`).
    /// The pinned specification rejects the same input.
    OutOfRange,
    /// A skipped unknown field would open a 65th nested group (GD-1). This is
    /// a resource refusal: the pinned specification may accept the input.
    GroupDepthExceeded,
    /// A decoded 128-bit UUID failed uProtocol RFC 9562 UUIDv7 validation
    /// (version 7 and variant `0b10`).
    InvalidUuid,
    /// A decoded `UUri` authority is valid UTF-8 and accepted by the wire
    /// decoder, but exceeds [`up_core::uri::MAX_AUTHORITY_LEN`] (128 bytes).
    AuthorityTooLong,
}

impl DecodeError {
    /// Map this decode failure to a non-success [`UStatusCode`].
    pub const fn to_status_code(self) -> UStatusCode {
        match self {
            Self::Malformed | Self::InvalidUuid | Self::AuthorityTooLong => {
                UStatusCode::INVALID_ARGUMENT
            }
            Self::OutOfRange => UStatusCode::OUT_OF_RANGE,
            Self::GroupDepthExceeded => UStatusCode::RESOURCE_EXHAUSTED,
        }
    }
}

#[cfg(not(charon))]
impl core::fmt::Display for DecodeError {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Malformed => "protobuf message is malformed",
            Self::OutOfRange => "protobuf varint does not fit its field width",
            Self::GroupDepthExceeded => "protobuf message nests more than 64 unknown groups",
            Self::InvalidUuid => "decoded UUID is not a valid uProtocol RFC 9562 UUIDv7",
            Self::AuthorityTooLong => "decoded UUri authority exceeds 128 UTF-8 bytes",
        })
    }
}

#[cfg(not(charon))]
impl core::error::Error for DecodeError {}

impl From<GroupStackLimit> for DecodeError {
    #[inline]
    fn from(error: GroupStackLimit) -> Self {
        skip_error(error)
    }
}

impl From<VarintError> for DecodeError {
    #[inline]
    fn from(error: VarintError) -> Self {
        match error {
            VarintError::Malformed => Self::Malformed,
            VarintError::OutOfRange => Self::OutOfRange,
        }
    }
}

/// Why a value could not be encoded. The output buffer is then unchanged.
///
/// Only [`OutputTooSmall`](Self::OutputTooSmall) can be repaired by retrying
/// with a larger buffer.
///
/// ```
/// use up_core::{UCode, UStatus};
/// use up_wire_protobuf_core::{encode_status, EncodeError};
///
/// let status = UStatus::with_message(UCode::NotFound, "gone");
/// let mut out = [0xA5; 7];
/// assert_eq!(encode_status(&status, &mut out), Err(EncodeError::OutputTooSmall));
/// assert_eq!(out, [0xA5; 7]);
/// ```
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub enum EncodeError {
    /// The output is shorter than the encoded message.
    OutputTooSmall,
    /// The status message has `2^31` bytes or more, which protobuf cannot
    /// represent.
    MessageTooLong,
    /// A status detail has `2^31` bytes or more, which protobuf cannot
    /// represent.
    DetailTooLong {
        /// Position of the detail in `UStatus::details`.
        index: usize,
    },
    /// A status detail is not a serialized `google.protobuf.Any` envelope.
    InvalidDetail {
        /// Position of the detail in `UStatus::details`.
        index: usize,
        /// Why the envelope does not decode.
        reason: DecodeError,
    },
    /// A protobuf string field (`UAttributes.token` or `UAttributes.traceparent`)
    /// contains bytes that are not valid UTF-8.
    InvalidUtf8,
}

impl EncodeError {
    /// Map this encode failure to a non-success [`UStatusCode`].
    pub const fn to_status_code(self) -> UStatusCode {
        match self {
            Self::OutputTooSmall => UStatusCode::RESOURCE_EXHAUSTED,
            Self::MessageTooLong | Self::DetailTooLong { .. } => UStatusCode::OUT_OF_RANGE,
            Self::InvalidDetail { reason, .. } => reason.to_status_code(),
            Self::InvalidUtf8 => UStatusCode::INVALID_ARGUMENT,
        }
    }
}

#[cfg(not(charon))]
impl core::fmt::Display for EncodeError {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let (label, mut n) = match *self {
            Self::OutputTooSmall => {
                return f.write_str("output is shorter than the encoded message")
            }
            Self::MessageTooLong => return f.write_str("message field has 2^31 bytes or more"),
            Self::DetailTooLong { index } => {
                ("status detail has 2^31 bytes or more at index ", index)
            }
            Self::InvalidDetail { index, .. } => {
                ("status detail is not a valid Any envelope at index ", index)
            }
            Self::InvalidUtf8 => return f.write_str("text field is not valid UTF-8"),
        };
        // At most 51 ASCII bytes and 20 decimal digits on supported targets.
        let mut bytes = [0u8; 71];
        let mut dst = bytes.iter_mut().rev();
        loop {
            let [digit, ..] = (n % 10).to_le_bytes();
            *dst.next().ok_or(core::fmt::Error)? = b'0'.wrapping_add(digit);
            n /= 10;
            if n == 0 {
                break;
            }
        }
        for b in label.bytes().rev() {
            *dst.next().ok_or(core::fmt::Error)? = b;
        }
        let start = dst.len();
        let text = bytes.get(start..).ok_or(core::fmt::Error)?;
        f.write_str(core::str::from_utf8(text).map_err(|_| core::fmt::Error)?)
    }
}

#[cfg(not(charon))]
impl core::error::Error for EncodeError {
    #[inline]
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::InvalidDetail { reason, .. } => Some(reason),
            _ => None,
        }
    }
}

/// Map a skipping failure to the decoder's error.
fn skip_error(error: GroupStackLimit) -> DecodeError {
    match error {
        GroupStackLimit::Malformed => DecodeError::Malformed,
        GroupStackLimit::GroupDepthExceeded => DecodeError::GroupDepthExceeded,
    }
}

/// Skip the unknown field whose body starts at `start`. Returns the offset
/// after its body.
pub(crate) fn skip_unknown(
    field_number: u32,
    wire_type: u8,
    bytes: &[u8],
    start: usize,
) -> Result<usize, DecodeError> {
    let Some(body) = bytes.get(start..) else {
        return Err(DecodeError::Malformed);
    };
    match skip_field(field_number, wire_type, body) {
        // Cannot wrap: the skipped body lies within `bytes`.
        Ok(consumed) => Ok(start.wrapping_add(consumed)),
        Err(error) => Err(skip_error(error)),
    }
}

/// Read the length-delimited body that starts at `start` (`readBlock`),
/// after checking that the key names wire type 2. Returns the body's
/// absolute range `(first, stop)`.
pub(crate) fn read_block(
    wire_type: u8,
    bytes: &[u8],
    start: usize,
) -> Result<(usize, usize), DecodeError> {
    if wire_type != 2 {
        return Err(DecodeError::Malformed);
    }
    let Some(body) = bytes.get(start..) else {
        return Err(DecodeError::Malformed);
    };
    let Some((header, length)) = read_length_delimited(body) else {
        return Err(DecodeError::Malformed);
    };
    // Cannot wrap: the header and the body lie within `bytes`.
    let first = start.wrapping_add(header);
    Ok((first, first.wrapping_add(length)))
}

/// Borrow `bytes[first..stop]`, or `None` when the range is invalid.
///
/// Uses checked range slicing (no `split_at` panic symbols).
pub(crate) fn byte_span(bytes: &[u8], first: usize, stop: usize) -> Option<&[u8]> {
    bytes.get(first..stop)
}

/// Byte-wise equality of two byte slices without invoking panic-bearing indexing.
pub(crate) fn bytes_eq(left: &[u8], right: &[u8]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut index: usize = 0;
    while let Some(&a) = left.get(index) {
        let Some(&b) = right.get(index) else {
            return false;
        };
        if a != b {
            return false;
        }
        // Cannot wrap: `index < left.len()`.
        index = index.wrapping_add(1);
    }
    true
}

/// A UTF-8 continuation byte `10xxxxxx`.
fn is_utf8_continuation(byte: u8) -> bool {
    (byte & 0xC0) == 0x80
}

/// Strict UTF-8 validation of `bytes[start..stop]` (`String.fromUTF8?`):
/// shortest forms only, no surrogates and nothing above U+10FFFF. An invalid
/// range is rejected.
pub(crate) fn is_valid_utf8_range(bytes: &[u8], start: usize, stop: usize) -> bool {
    if start > stop || stop > bytes.len() {
        return false;
    }
    let mut idx = start;
    while idx < stop {
        let Some(&b0) = bytes.get(idx) else {
            return false;
        };
        if (b0 & 0x80) == 0 {
            // Cannot wrap: `idx < stop`.
            idx = idx.wrapping_add(1);
        } else if (b0 & 0xE0) == 0xC0 {
            if stop.wrapping_sub(idx) < 2 {
                return false;
            }
            let Some(&b1) = bytes.get(idx.wrapping_add(1)) else {
                return false;
            };
            if !is_utf8_continuation(b1) {
                return false;
            }
            let code_point = (u32::from(b0 & 0x1F).wrapping_shl(6)) | u32::from(b1 & 0x3F);
            if code_point < 128 {
                return false;
            }
            idx = idx.wrapping_add(2);
        } else if (b0 & 0xF0) == 0xE0 {
            if stop.wrapping_sub(idx) < 3 {
                return false;
            }
            let Some(&b1) = bytes.get(idx.wrapping_add(1)) else {
                return false;
            };
            let Some(&b2) = bytes.get(idx.wrapping_add(2)) else {
                return false;
            };
            if !is_utf8_continuation(b1) || !is_utf8_continuation(b2) {
                return false;
            }
            let code_point = (u32::from(b0 & 0x0F).wrapping_shl(12))
                | (u32::from(b1 & 0x3F).wrapping_shl(6))
                | u32::from(b2 & 0x3F);
            if code_point < 2048 || matches!(code_point, 55296..=57343) {
                return false;
            }
            idx = idx.wrapping_add(3);
        } else if (b0 & 0xF8) == 0xF0 {
            if stop.wrapping_sub(idx) < 4 {
                return false;
            }
            let Some(&b1) = bytes.get(idx.wrapping_add(1)) else {
                return false;
            };
            let Some(&b2) = bytes.get(idx.wrapping_add(2)) else {
                return false;
            };
            let Some(&b3) = bytes.get(idx.wrapping_add(3)) else {
                return false;
            };
            if !is_utf8_continuation(b1) || !is_utf8_continuation(b2) || !is_utf8_continuation(b3) {
                return false;
            }
            let code_point = (u32::from(b0 & 0x07).wrapping_shl(18))
                | (u32::from(b1 & 0x3F).wrapping_shl(12))
                | (u32::from(b2 & 0x3F).wrapping_shl(6))
                | u32::from(b3 & 0x3F);
            if !matches!(code_point, 65536..=1_114_111) {
                return false;
            }
            idx = idx.wrapping_add(4);
        } else {
            return false;
        }
    }
    true
}

/// Write `source` at `offset`, one byte at a time. Returns the offset after
/// the last byte, or `None` when `out` is too short.
pub(crate) fn put_bytes(out: &mut [u8], offset: usize, source: &[u8]) -> Option<usize> {
    let mut index: usize = 0;
    let mut at = offset;
    while let Some(&byte) = source.get(index) {
        let Some(slot) = out.get_mut(at) else {
            return None;
        };
        *slot = byte;
        // Cannot wrap: `at < out.len()` and `index < source.len()`.
        at = at.wrapping_add(1);
        index = index.wrapping_add(1);
    }
    Some(at)
}

/// Write one byte at `offset`. Returns `offset + 1`, or `None` when `out` is
/// too short.
pub(crate) fn put_byte(out: &mut [u8], offset: usize, byte: u8) -> Option<usize> {
    let Some(slot) = out.get_mut(offset) else {
        return None;
    };
    *slot = byte;
    // Cannot wrap: `offset < out.len()`.
    Some(offset.wrapping_add(1))
}

/// Write a minimal unsigned varint at `offset` (`varint 10`).
pub(crate) fn put_varint(out: &mut [u8], offset: usize, value: u64) -> Option<usize> {
    let (encoded, length) = write_varint(value);
    let Some(head) = encoded.get(..length) else {
        return None;
    };
    put_bytes(out, offset, head)
}

/// Convert a representable slice length (`< 2^31`) to `u64` without raw casts.
pub(crate) fn representable_len_u64(len: usize) -> Option<u64> {
    if len >= 0x8000_0000 {
        return None;
    }
    match u32::try_from(len) {
        Ok(narrow) => Some(u64::from(narrow)),
        Err(_) => None,
    }
}

/// Encoded byte length of a length-delimited field (1-byte key + length varint
/// + `body_len` bytes), or `None` when `body_len` is not a non-negative `int32`.
pub(crate) fn block_len_for(body_len: usize) -> Option<usize> {
    let Some(len64) = representable_len_u64(body_len) else {
        return None;
    };
    let (_, header) = write_varint(len64);
    // Cannot wrap: `header <= 10` and `body_len < 2^31`, so the sum is below `2^32`.
    Some(body_len.wrapping_add(header).wrapping_add(1))
}

/// The bytes [`put_block`] writes for `source`, or `None` when its length is
/// not a non-negative `int32`.
pub(crate) fn block_len(source: &[u8]) -> Option<usize> {
    let Some(len64) = representable_len_u64(source.len()) else {
        return None;
    };
    let (_, header) = write_varint(len64);
    // Cannot wrap: `header <= 10` and `source.len() < 2^31`, so the sum is below `2^32`.
    Some(source.len().wrapping_add(header).wrapping_add(1))
}

/// Write `key`, the length and `source` (`block`). The length must be a
/// non-negative `int32`.
pub(crate) fn put_block(out: &mut [u8], offset: usize, key: u8, source: &[u8]) -> Option<usize> {
    let Some(len64) = representable_len_u64(source.len()) else {
        return None;
    };
    let Some(next) = put_byte(out, offset, key) else {
        return None;
    };
    let Some(body) = put_varint(out, next, len64) else {
        return None;
    };
    put_bytes(out, body, source)
}

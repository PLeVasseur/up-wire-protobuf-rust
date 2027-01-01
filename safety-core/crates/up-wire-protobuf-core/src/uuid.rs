// SPDX-License-Identifier: Apache-2.0
//! Protobuf codec for [`up_core::UUID`] (`uuid.proto`).

use crate::message::{put_bytes, skip_unknown, DecodeError, EncodeError};
use crate::tag::read_tag;
use up_core::uuid::UUID;

/// The longest encoded `UUID` message: two 9-byte fields.
///
/// A buffer of this size always fits [`encode_uuid`].
pub const MAX_UUID_LEN: usize = 18;

/// The key of `msb` (field 1, wire type 1).
const MSB_KEY: u8 = 0x09;
/// The key of `lsb` (field 2, wire type 1).
const LSB_KEY: u8 = 0x11;

/// One protobuf `fixed64` field: the key byte, then the word low-order byte
/// first (`word`).
fn fixed64_field(key: u8, word: u64) -> [u8; 9] {
    let w = word.to_le_bytes();
    [key, w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7]]
}

/// The protobuf `UUID` message of `id` (`Proto.uuid`) in the first `length`
/// bytes of the returned buffer. The other bytes are zero.
pub(crate) fn uuid_message(id: &UUID) -> ([u8; 18], usize) {
    let msb = id.msb();
    let lsb = id.lsb();
    let m = fixed64_field(MSB_KEY, msb);
    let l = fixed64_field(LSB_KEY, lsb);
    if msb == 0 {
        if lsb == 0 {
            ([0; 18], 0)
        } else {
            (
                [
                    l[0], l[1], l[2], l[3], l[4], l[5], l[6], l[7], l[8], 0, 0, 0, 0, 0, 0, 0, 0, 0,
                ],
                9,
            )
        }
    } else if lsb == 0 {
        (
            [
                m[0], m[1], m[2], m[3], m[4], m[5], m[6], m[7], m[8], 0, 0, 0, 0, 0, 0, 0, 0, 0,
            ],
            9,
        )
    } else {
        (
            [
                m[0], m[1], m[2], m[3], m[4], m[5], m[6], m[7], m[8], l[0], l[1], l[2], l[3], l[4],
                l[5], l[6], l[7], l[8],
            ],
            18,
        )
    }
}

/// Encode `id` as a protobuf `UUID` message at the start of `out`. Returns
/// its length, which is 0, 9 or 18.
///
/// The message has two `fixed64` fields: `msb` (field 1) and `lsb` (field 2).
/// A zero word is omitted, so the nil UUID encodes as the empty message. Bytes
/// of `out` past the returned length are left alone.
///
/// # Errors
///
/// [`EncodeError::OutputTooSmall`] if the message does not fit. `out` is then
/// unchanged. No other error occurs.
///
/// ```
/// use up_core::UUID;
/// use up_wire_protobuf_core::{decode_uuid, encode_uuid, EncodeError, MAX_UUID_LEN};
///
/// let id = UUID::from_words(0x0000_0000_0001_7000, 0x8010_1010_1010_1a1a);
/// let mut out = [0; MAX_UUID_LEN];
/// let length = encode_uuid(&id, &mut out)?;
/// assert_eq!(length, 18);
/// assert_eq!(out[..9], [0x09, 0x00, 0x70, 0x01, 0, 0, 0, 0, 0]);
/// assert_eq!(decode_uuid(&out[..length]), Ok(id));
///
/// assert_eq!(encode_uuid(&UUID::from_words(0, 2), &mut out)?, 9);
/// assert_eq!(encode_uuid(&UUID::from_words(0, 0), &mut [])?, 0);
/// # Ok::<(), EncodeError>(())
/// ```
pub fn encode_uuid(id: &UUID, out: &mut [u8]) -> Result<usize, EncodeError> {
    let (buffer, length) = uuid_message(id);
    // Last refusal. Nothing below can fail, so an `Err` never follows a write.
    if length > out.len() {
        return Err(EncodeError::OutputTooSmall);
    }
    let Some(encoded) = buffer.get(..length) else {
        return Err(EncodeError::OutputTooSmall);
    };
    match put_bytes(out, 0, encoded) {
        Some(written) => Ok(written),
        None => Err(EncodeError::OutputTooSmall),
    }
}

/// Read the `fixed64` word whose body starts at `start` (`takeWord 8`),
/// after checking that the key names wire type 1.
fn read_word(wire_type: u8, bytes: &[u8], start: usize) -> Option<u64> {
    if wire_type != 1 {
        return None;
    }
    let Some(body) = bytes.get(start..) else {
        return None;
    };
    let Some(head) = body.get(..8) else {
        return None;
    };
    match <[u8; 8]>::try_from(head) {
        Ok(word) => Some(u64::from_le_bytes(word)),
        Err(_) => None,
    }
}

/// Decode a version-independent protobuf `UUID` message fragment merged onto
/// initial `(init_msb, init_lsb)` words (`UPProtocol.Wires.Protobuf.readWords`
/// under the GD-1 bound).
pub(crate) fn read_uuid_into(
    bytes: &[u8],
    init_msb: u64,
    init_lsb: u64,
) -> Result<UUID, DecodeError> {
    let mut msb: u64 = init_msb;
    let mut lsb: u64 = init_lsb;
    let mut offset: usize = 0;
    while let Some(rest) = bytes.get(offset..) {
        if rest.is_empty() {
            return Ok(UUID::from_words(msb, lsb));
        }
        let Some((key, key_len)) = read_tag(rest) else {
            return Err(DecodeError::Malformed);
        };
        // Cannot wrap: the key lies within `bytes`.
        let start = offset.wrapping_add(key_len);
        let field_number = key.field_number();
        if field_number == 1 || field_number == 2 {
            let Some(word) = read_word(key.wire_type(), bytes, start) else {
                return Err(DecodeError::Malformed);
            };
            if field_number == 1 {
                msb = word;
            } else {
                lsb = word;
            }
            // Cannot wrap: the word lies within `bytes`.
            offset = start.wrapping_add(8);
        } else {
            match skip_unknown(field_number, key.wire_type(), bytes, start) {
                Ok(stop) => offset = stop,
                Err(error) => return Err(error),
            }
        }
    }
    Err(DecodeError::Malformed)
}

/// Decode a version-independent protobuf `UUID` message
/// (`UPProtocol.Wires.Protobuf.uuid?` under the GD-1 bound).
///
/// All of `bytes` is one message. The fields may come in any order, the last
/// occurrence of each wins, a missing word is zero and well-formed unknown
/// fields are skipped. Use [`decode_uprotocol_uuid`] (or
/// [`crate::ProtobufUuidCodec`]) to enforce uProtocol RFC 9562 UUIDv7
/// validation.
///
/// # Errors
///
/// Returns [`DecodeError::GroupDepthExceeded`] at the first skipped unknown
/// group that would open a 65th nested group, and [`DecodeError::Malformed`]
/// for every other input that `UPProtocol.Wires.Protobuf.uuid?` also rejects.
///
/// ```
/// use up_core::UUID;
/// use up_wire_protobuf_core::{decode_uuid, DecodeError};
///
/// // Unknown varint field 3, then `lsb`; `msb` defaults to zero.
/// let id = decode_uuid(&[0x18, 0x96, 0x01, 0x11, 2, 0, 0, 0, 0, 0, 0, 0]);
/// assert_eq!(id, Ok(UUID::from_words(0, 2)));
/// assert_eq!(decode_uuid(&[0x09, 1, 2, 3]), Err(DecodeError::Malformed));
/// ```
pub fn decode_uuid(bytes: &[u8]) -> Result<UUID, DecodeError> {
    let mut msb: u64 = 0;
    let mut lsb: u64 = 0;
    let mut offset: usize = 0;
    while let Some(rest) = bytes.get(offset..) {
        if rest.is_empty() {
            return Ok(UUID::from_words(msb, lsb));
        }
        let Some((key, key_len)) = read_tag(rest) else {
            return Err(DecodeError::Malformed);
        };
        // Cannot wrap: the key lies within `bytes`.
        let start = offset.wrapping_add(key_len);
        let field_number = key.field_number();
        if field_number == 1 || field_number == 2 {
            let Some(word) = read_word(key.wire_type(), bytes, start) else {
                return Err(DecodeError::Malformed);
            };
            if field_number == 1 {
                msb = word;
            } else {
                lsb = word;
            }
            // Cannot wrap: the word lies within `bytes`.
            offset = start.wrapping_add(8);
        } else {
            match skip_unknown(field_number, key.wire_type(), bytes, start) {
                Ok(stop) => offset = stop,
                Err(error) => return Err(error),
            }
        }
    }
    Err(DecodeError::Malformed)
}

/// Decode a protobuf `UUID` message and enforce uProtocol RFC 9562 UUIDv7
/// validation (`UPProtocol.Wires.Protobuf.uuid?` filtered by `UUID.isV7`).
///
/// Rejects [`UUID::NIL`] and any non-version-7 or non-RFC-9562-variant UUID
/// with [`DecodeError::InvalidUuid`].
///
/// # Errors
///
/// Returns every wire error of [`decode_uuid`], or [`DecodeError::InvalidUuid`]
/// when the decoded 128-bit value fails [`UUID::is_uprotocol`].
///
/// ```
/// use up_core::UUID;
/// use up_wire_protobuf_core::{decode_uprotocol_uuid, encode_uuid, DecodeError, MAX_UUID_LEN};
///
/// let id = UUID::from_words(0x0000_0000_0001_7000, 0x8010_1010_1010_1a1a);
/// let mut out = [0u8; MAX_UUID_LEN];
/// let len = encode_uuid(&id, &mut out).expect("fits");
/// assert_eq!(decode_uprotocol_uuid(&out[..len]), Ok(id));
/// assert_eq!(decode_uprotocol_uuid(&[]), Err(DecodeError::InvalidUuid));
/// ```
pub fn decode_uprotocol_uuid(bytes: &[u8]) -> Result<UUID, DecodeError> {
    let id = match decode_uuid(bytes) {
        Ok(id) => id,
        Err(error) => return Err(error),
    };
    if !id.is_uprotocol() {
        return Err(DecodeError::InvalidUuid);
    }
    Ok(id)
}

// SPDX-License-Identifier: Apache-2.0
//! Base-128 scalar and length operations.
//!
//! The width of an occurrence matters. A five-byte varint may carry 35
//! significant bits. Key, length and unsigned 32-bit readers apply their
//! own limits before any narrowing conversion.
//!
//! [`read_varint`] and [`read_varint_at_most_five_bytes`] match
//! `UPProtocol.Wires.Protobuf.{readU64, readVar 5}` strictly (accepting
//! non-minimal encodings up to their byte limit, as protobuf wire format
//! requires). Callers needing canonical minimal varints can use
//! [`read_canonical_varint`] and [`read_canonical_uint32`], which reject
//! overlong encodings cleanly.
//!
//! A length-delimited value is returned as two sizes so that the caller
//! can borrow its body without copying it or losing an explicit empty value.

/// Failure to read an unsigned 32-bit scalar.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub enum VarintError {
    /// Missing terminator in the first five input bytes, or non-canonical form
    /// when reading canonical varints.
    Malformed,
    /// A complete varint has bits outside the unsigned 32-bit domain.
    OutOfRange,
}

#[cfg(not(charon))]
impl core::fmt::Display for VarintError {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Malformed => "varint is truncated, non-canonical, or longer than five bytes",
            Self::OutOfRange => "varint does not fit an unsigned 32-bit value",
        })
    }
}

#[cfg(not(charon))]
impl core::error::Error for VarintError {}

/// Extract the low 8 bits of a 64-bit word without raw narrowing casts.
const fn low_u8(value: u64) -> u8 {
    let [b0, ..] = value.to_le_bytes();
    b0
}

/// Extract the low 32 bits of a 64-bit word without raw narrowing casts.
pub(crate) const fn low_u32(value: u64) -> u32 {
    let [b0, b1, b2, b3, ..] = value.to_le_bytes();
    u32::from_le_bytes([b0, b1, b2, b3])
}

/// Decode a base-128 varint of at most `max_groups` groups whose value fits
/// in 64 bits (`readVar max_groups`, keeping only values below `2^64`).
/// Requires `max_groups <= 10`, so every shift amount is below 64.
fn read_bounded_varint(bytes: &[u8], max_groups: usize) -> Option<(u64, usize)> {
    let mut value: u64 = 0;
    let mut shift: u32 = 0;
    let mut index: usize = 0;
    while index < max_groups {
        let Some(&byte) = bytes.get(index) else {
            return None;
        };
        let group = u64::from(byte & 0x7f);
        // The tenth group lands on bit 63: only its lowest bit fits.
        if shift == 63 && group > 1 {
            return None;
        }
        // `shift = 7 * index <= 63`, so the wrapping shift is an exact shift.
        value |= group.wrapping_shl(shift);
        // Cannot wrap: `shift <= 63` and `index < max_groups <= 10`.
        shift = shift.wrapping_add(7);
        index = index.wrapping_add(1);
        if byte < 0x80 {
            return Some((value, index));
        }
    }
    None
}

/// Decode an unsigned 64-bit varint (`readU64`): at most ten groups and no
/// overflow in the tenth. Returns the value and the bytes consumed.
///
/// Matches `UPProtocol.Wires.Protobuf.readU64` strictly; use
/// [`read_canonical_varint`] when non-minimal encodings must be rejected.
///
/// ```
/// use up_wire_protobuf_core::varint::read_varint;
///
/// assert_eq!(read_varint(&[0x96, 0x01, 0xff]), Some((150, 2)));
/// // Non-minimal encodings are accepted by wire `readU64`; a missing terminator is not.
/// assert_eq!(read_varint(&[0x80, 0x00]), Some((0, 2)));
/// assert_eq!(read_varint(&[0x80]), None);
/// ```
#[must_use]
pub fn read_varint(bytes: &[u8]) -> Option<(u64, usize)> {
    read_bounded_varint(bytes, 10)
}

/// Decode an unsigned 64-bit varint in canonical minimal form only.
///
/// Rejects overlong / non-minimal encodings (such as `[0x80, 0x00]`),
/// unterminated inputs, and overflowing tenth-byte encodings.
///
/// ```
/// use up_wire_protobuf_core::varint::read_canonical_varint;
///
/// assert_eq!(read_canonical_varint(&[0x00]), Some((0, 1)));
/// assert_eq!(read_canonical_varint(&[0x96, 0x01, 0xff]), Some((150, 2)));
/// assert_eq!(read_canonical_varint(&[0x80, 0x00]), None);
/// assert_eq!(read_canonical_varint(&[0x81, 0x00]), None);
/// ```
#[must_use]
pub fn read_canonical_varint(bytes: &[u8]) -> Option<(u64, usize)> {
    let Some((value, size)) = read_varint(bytes) else {
        return None;
    };
    let (_, minimal_len) = write_varint(value);
    if size != minimal_len {
        return None;
    }
    Some((value, size))
}

/// Decode a varint of at most five groups (`readVar 5`), as used for field
/// keys and lengths. Returns the value (below `2^35`) and the bytes consumed.
#[must_use]
pub fn read_varint_at_most_five_bytes(bytes: &[u8]) -> Option<(u64, usize)> {
    read_bounded_varint(bytes, 5)
}

/// `output` with `output[index]` replaced by `byte`; unchanged when `index` is out of range.
fn store_byte<const N: usize>(mut output: [u8; N], index: usize, byte: u8) -> [u8; N] {
    if let Some(slot) = output.get_mut(index) {
        *slot = byte;
    }
    output
}

/// Encode an unsigned 64-bit varint (`varint 10`). The encoding is the first
/// `length` bytes of the returned buffer; the rest are zero.
///
/// ```
/// use up_wire_protobuf_core::varint::{read_varint, write_varint};
///
/// let (buffer, length) = write_varint(300);
/// assert_eq!((&buffer[..length], length), (&[0xac, 0x02][..], 2));
/// assert_eq!(read_varint(&buffer), Some((300, 2)));
/// assert_eq!(write_varint(u64::MAX).1, 10);
/// ```
#[must_use]
pub fn write_varint(value: u64) -> ([u8; 10], usize) {
    let mut out = [0u8; 10];
    let mut rest = value;
    let mut length: usize = 0;
    // Each pass emits one group; a 64-bit value needs at most ten.
    while length < 10 {
        let low = low_u8(rest);
        if rest < 0x80 {
            out = store_byte(out, length, low);
            // Cannot wrap: `length < 10`.
            return (out, length.wrapping_add(1));
        }
        out = store_byte(out, length, low | 0x80);
        rest >>= 7;
        // Cannot wrap: `length < 10`.
        length = length.wrapping_add(1);
    }
    (out, length)
}

/// Read a width-checked unsigned 32-bit occurrence, including its size.
///
/// A terminated fifth group is still too wide if its value exceeds 15.
/// Check this on every occurrence, even if a subsequent value replaces it.
///
/// # Errors
///
/// Reports [`VarintError::Malformed`] for short or unterminated input
/// and [`VarintError::OutOfRange`] for values above `u32::MAX`.
///
/// ```
/// use up_wire_protobuf_core::varint::{read_uint32, VarintError};
///
/// assert!(matches!(read_uint32(&[0xff, 0xff, 0xff, 0xff, 0x0f]), Ok((u32::MAX, 5))));
/// assert!(matches!(read_uint32(&[0x80, 0x80, 0x80, 0x80, 0x10]), Err(VarintError::OutOfRange)));
/// assert!(matches!(read_uint32(&[0x80]), Err(VarintError::Malformed)));
/// ```
#[must_use = "check the width of each occurrence before merging"]
pub fn read_uint32(bytes: &[u8]) -> Result<(u32, usize), VarintError> {
    let Some((value, size)) = read_varint_at_most_five_bytes(bytes) else {
        return Err(VarintError::Malformed);
    };
    if value >= 0x1_0000_0000 {
        return Err(VarintError::OutOfRange);
    }
    Ok((low_u32(value), size))
}

/// Read a width-checked unsigned 32-bit occurrence in canonical minimal form.
///
/// # Errors
///
/// Reports [`VarintError::Malformed`] for short, unterminated, or overlong
/// (non-minimal) input, and [`VarintError::OutOfRange`] for canonical values
/// above `u32::MAX`.
///
/// ```
/// use up_wire_protobuf_core::varint::{read_canonical_uint32, VarintError};
///
/// assert!(matches!(read_canonical_uint32(&[0xff, 0xff, 0xff, 0xff, 0x0f]), Ok((u32::MAX, 5))));
/// assert!(matches!(read_canonical_uint32(&[0x80, 0x00]), Err(VarintError::Malformed)));
/// assert!(matches!(read_canonical_uint32(&[0x80, 0x80, 0x80, 0x80, 0x10]), Err(VarintError::OutOfRange)));
/// ```
#[must_use = "check the width and canonical form of each occurrence before merging"]
pub fn read_canonical_uint32(bytes: &[u8]) -> Result<(u32, usize), VarintError> {
    let Some((value, size)) = read_varint_at_most_five_bytes(bytes) else {
        return Err(VarintError::Malformed);
    };
    let (_, minimal_len) = write_varint(value);
    if size != minimal_len {
        return Err(VarintError::Malformed);
    }
    if value >= 0x1_0000_0000 {
        return Err(VarintError::OutOfRange);
    }
    Ok((low_u32(value), size))
}

/// Decode the header of a length-delimited body (`readBlock`): a
/// non-negative `int32` length that the remaining input can hold. Returns
/// `(header_len, body_len)`; the body is
/// `bytes[header_len..header_len + body_len]`.
///
/// ```
/// use up_wire_protobuf_core::varint::read_length_delimited;
///
/// assert_eq!(read_length_delimited(&[0x02, b'h', b'i', 0x00]), Some((1, 2)));
/// assert_eq!(read_length_delimited(&[0x00]), Some((1, 0)));
/// // The declared length must fit in the remaining input.
/// assert_eq!(read_length_delimited(&[0x03, b'h', b'i']), None);
/// ```
#[must_use]
pub fn read_length_delimited(bytes: &[u8]) -> Option<(usize, usize)> {
    let Some((length, header)) = read_varint_at_most_five_bytes(bytes) else {
        return None;
    };
    if length >= 0x8000_0000 {
        return None;
    }
    // Cannot wrap: the header was read from `bytes`.
    let available = bytes.len().wrapping_sub(header);
    // Lossless on 32-bit and 64-bit targets: `length < 2^31 <= u32::MAX <= usize::MAX`.
    let body = low_u32(length) as usize;
    if body > available {
        return None;
    }
    Some((header, body))
}

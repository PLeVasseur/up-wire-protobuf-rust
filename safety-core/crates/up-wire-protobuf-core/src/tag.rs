// SPDX-License-Identifier: Apache-2.0
//! Field keys and their six defined wire types.
//!
//! Protobuf distinguishes whether a field number is legal from whether a
//! body can be decoded. [`read_tag`] checks the number and preserves all
//! three low bits, including reserved codes. [`WireType::from_raw`]
//! rejects reserved codes. [`crate::skip::skip_field`] also rejects a
//! closing key outside a group.

use crate::varint::{low_u32, read_varint_at_most_five_bytes};

/// The largest protobuf field number, `2^29 - 1` (`maxField`).
pub const MAX_FIELD: u64 = (1 << 29) - 1;

/// Lossless widening from `u32` to `u64` usable in `const fn` without raw casts.
const fn u32_to_u64(value: u32) -> u64 {
    let [b0, b1, b2, b3] = value.to_le_bytes();
    u64::from_le_bytes([b0, b1, b2, b3, 0, 0, 0, 0])
}

/// Lossless widening from `u8` to `u64` usable in `const fn` without raw casts.
const fn u8_to_u64(value: u8) -> u64 {
    u64::from_le_bytes([value, 0, 0, 0, 0, 0, 0, 0])
}

/// Low three bits of a raw key as a `u8` without raw narrowing casts.
const fn low_three_bits(value: u64) -> u8 {
    let [b0, ..] = (value & 7).to_le_bytes();
    b0
}

/// A protobuf key with a field number in `1..=MAX_FIELD` and a code in `0..=7`.
///
/// The numeric key is eight times the field number plus the code. Both
/// constructors preserve reserved codes 6 and 7. Use [`WireType::from_raw`]
/// to check whether a code denotes a defined encoding.
///
/// Only the checked constructors can create a key from external data.
///
/// ```compile_fail,E0451
/// use up_wire_protobuf_core::tag::WireTag;
/// let forged = WireTag { field_num: 0, kind: 255, raw: 0 };
/// ```
///
/// Decoding also keeps the three components read-only.
///
/// ```compile_fail,E0616
/// use up_wire_protobuf_core::tag::read_tag;
/// if let Some((mut key, _)) = read_tag(&[8]) {
///     key.field_num = 0;
///     key.kind = 255;
///     key.raw = 0;
/// }
/// ```
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub struct WireTag {
    field_num: u32,
    kind: u8,
    raw: u64,
}

impl WireTag {
    /// Construct a tag after checking the field-number and wire-code bounds.
    #[must_use]
    pub const fn new(field_number: u32, wire_type: u8) -> Option<Self> {
        if wire_type > 7 {
            return None;
        }
        // Widen first so even an out-of-range field cannot wrap to a valid one.
        Self::from_raw_key((u32_to_u64(field_number) << 3) | u8_to_u64(wire_type))
    }

    /// Validate the full numeric key before narrowing the field number.
    #[must_use]
    pub const fn from_raw_key(raw_key: u64) -> Option<Self> {
        if !is_valid_field_key(raw_key) {
            return None;
        }
        Some(Self {
            field_num: low_u32(raw_key >> 3),
            kind: low_three_bits(raw_key),
            raw: raw_key,
        })
    }

    /// Return the validated field number.
    #[must_use]
    pub const fn field_number(self) -> u32 {
        self.field_num
    }

    /// Return the validated low-three-bit wire code.
    #[must_use]
    pub const fn wire_type(self) -> u8 {
        self.kind
    }

    /// Return the validated raw protobuf key.
    #[must_use]
    pub const fn raw_key(self) -> u64 {
        self.raw
    }
}

/// Defined protobuf encodings, including the two group delimiters.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub enum WireType {
    /// Unsigned base-128 payload of up to ten octets.
    Varint,
    /// Eight little-endian octets.
    Fixed64,
    /// Non-negative int32 length followed by exactly that many bytes.
    LengthDelimited,
    /// Push this field number on the open-group stack.
    StartGroup,
    /// Close the innermost group with a matching number.
    EndGroup,
    /// Four little-endian octets.
    Fixed32,
}

impl WireType {
    /// Interpret a wire code without masking off high bits.
    ///
    /// Returns `None` for reserved codes 6 and 7 and all larger inputs.
    ///
    /// ```
    /// use up_wire_protobuf_core::tag::WireType;
    ///
    /// assert!(matches!(WireType::from_raw(5), Some(WireType::Fixed32)));
    /// assert_eq!(WireType::from_raw(2).map(WireType::as_raw), Some(2));
    /// assert!(WireType::from_raw(6).is_none());
    /// ```
    #[must_use]
    pub const fn from_raw(value: u8) -> Option<Self> {
        match value {
            0 => Some(Self::Varint),
            1 => Some(Self::Fixed64),
            2 => Some(Self::LengthDelimited),
            3 => Some(Self::StartGroup),
            4 => Some(Self::EndGroup),
            5 => Some(Self::Fixed32),
            _ => None,
        }
    }

    /// Return the numeric wire code in the low three bits of a field key.
    #[must_use]
    pub const fn as_raw(self) -> u8 {
        match self {
            Self::Varint => 0,
            Self::Fixed64 => 1,
            Self::LengthDelimited => 2,
            Self::StartGroup => 3,
            Self::EndGroup => 4,
            Self::Fixed32 => 5,
        }
    }
}

/// A field key names a field number in `1..=MAX_FIELD` (`keyValid`).
#[must_use]
pub const fn is_valid_field_key(key: u64) -> bool {
    let field_number = key >> 3;
    1 <= field_number && field_number <= MAX_FIELD
}

/// Decode a field key (`readVar 5` followed by `keyValid`). Returns the tag
/// and the bytes consumed.
///
/// ```
/// use up_wire_protobuf_core::tag::read_tag;
///
/// let (key, consumed) = read_tag(&[0x12, 0x00]).expect("field 2, wire type 2");
/// assert_eq!((key.field_number(), key.wire_type(), key.raw_key(), consumed), (2, 2, 0x12, 1));
/// // Field number zero is not a valid key.
/// assert!(read_tag(&[0x02]).is_none());
/// ```
#[must_use]
pub fn read_tag(bytes: &[u8]) -> Option<(WireTag, usize)> {
    let Some((key, n)) = read_varint_at_most_five_bytes(bytes) else {
        return None;
    };
    let Some(decoded_tag) = WireTag::from_raw_key(key) else {
        return None;
    };
    Some((decoded_tag, n))
}

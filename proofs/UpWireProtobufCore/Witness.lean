-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCoreAllProofs

/-!
# Non-vacuity witnesses (A01)

Every headline theorem is applied to concrete extracted values. Each witness theorem's proof term
is the headline applied to those arguments, with every premise discharged by `decide` or `simp`, so
the premises are inhabited and the theorem is not vacuous. `check-proofs` checks the shape of each
witness in the kernel sweep.
-/

open Aeneas Aeneas.Std Result
open UpWireProtobufCore UpWireProtobufCore.Headline

namespace UpWireProtobufCore.Witness

/-- The varint `150` (`0x96 0x01`) followed by one more byte. -/
def varint150 : Slice U8 := Slice.from [150#u8, 1#u8, 8#u8] (by scalar_tac)
/-- Eight body bytes of a `fixed64`. -/
def bytes8 : Slice U8 := Slice.from [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8, 8#u8] (by scalar_tac)
/-- The length-delimited body `"hi"` (`0x02 h i`), which also reads as the key of field 0. -/
def block2 : Slice U8 := Slice.from [2#u8, 104#u8, 105#u8] (by scalar_tac)
/-- Group 1 holding field 2 (varint 5), closed by the end key `0x0c`. -/
def group1 : Slice U8 := Slice.from [16#u8, 5#u8, 12#u8, 255#u8] (by scalar_tac)
/-- An open-group stack whose every slot holds field 5. -/
def stack5 : Array U32 64#usize := Array.repeat 64#usize 5#u32
/-- A zeroed varint output buffer. -/
def zeros10 : Array U8 10#usize := Array.repeat 10#usize 0#u8
/-- The key of field 2, wire type 2 (`0x12`). -/
def key2 : tag.WireTag := { field_num := 2#u32, kind := 2#u8, raw := 18#u64 }

theorem groupstacklimit_clone_w : type_of% (groupstacklimit_clone_refines skip.GroupStackLimit.Malformed) :=
  groupstacklimit_clone_refines skip.GroupStackLimit.Malformed

theorem store_field_w : type_of% (store_field_refines (N := 64#usize) stack5 1#usize 7#u32) :=
  store_field_refines (N := 64#usize) stack5 1#usize 7#u32

theorem skip_fixed_w : type_of% (skip_fixed_refines 1#u8 bytes8 (by decide) (by decide)) :=
  skip_fixed_refines 1#u8 bytes8 (by decide) (by decide)

theorem skip_value_w : type_of% (skip_value_refines 0#u8 varint150) :=
  skip_value_refines 0#u8 varint150

theorem skip_field_w : type_of% (skip_field_refines 1#u32 2#u8 block2) :=
  skip_field_refines 1#u32 2#u8 block2

theorem skip_group_w : type_of% (skip_group_refines 1#u32 group1) :=
  skip_group_refines 1#u32 group1

theorem wiretag_clone_w : type_of% (wiretag_clone_refines key2) :=
  wiretag_clone_refines key2

theorem new_w : type_of% (new_refines 2#u32 2#u8) :=
  new_refines 2#u32 2#u8

theorem from_raw_key_w : type_of% (from_raw_key_refines 18#u64) :=
  from_raw_key_refines 18#u64

theorem field_number_w : type_of% (field_number_refines key2) :=
  field_number_refines key2

theorem wire_type_w : type_of% (wire_type_refines key2) :=
  wire_type_refines key2

theorem raw_key_w : type_of% (raw_key_refines key2) :=
  raw_key_refines key2

theorem wiretype_clone_w : type_of% (wiretype_clone_refines tag.WireType.Fixed32) :=
  wiretype_clone_refines tag.WireType.Fixed32

theorem from_raw_w : type_of% (from_raw_refines 6#u8) :=
  from_raw_refines 6#u8

theorem as_raw_w : type_of% (as_raw_refines tag.WireType.LengthDelimited) :=
  as_raw_refines tag.WireType.LengthDelimited

theorem max_field_w : type_of% max_field_refines :=
  max_field_refines

theorem is_valid_field_key_w : type_of% (is_valid_field_key_refines 18#u64) :=
  is_valid_field_key_refines 18#u64

theorem read_tag_w : type_of% (read_tag_refines block2) :=
  read_tag_refines block2

theorem varinterror_clone_w : type_of% (varinterror_clone_refines varint.VarintError.OutOfRange) :=
  varinterror_clone_refines varint.VarintError.OutOfRange

theorem read_bounded_varint_w : type_of% (read_bounded_varint_refines varint150 5#usize (by simp)) :=
  read_bounded_varint_refines varint150 5#usize (by simp)

theorem read_varint_w : type_of% (read_varint_refines varint150) :=
  read_varint_refines varint150

theorem read_varint_at_most_five_bytes_w : type_of% (read_varint_at_most_five_bytes_refines varint150) :=
  read_varint_at_most_five_bytes_refines varint150

theorem store_byte_w : type_of% (store_byte_refines (N := 10#usize) zeros10 0#usize 150#u8) :=
  store_byte_refines (N := 10#usize) zeros10 0#usize 150#u8

theorem write_varint_w : type_of% (write_varint_refines 300#u64) :=
  write_varint_refines 300#u64

theorem read_uint32_w : type_of% (read_uint32_refines varint150) :=
  read_uint32_refines varint150

theorem read_length_delimited_w : type_of% (read_length_delimited_refines block2) :=
  read_length_delimited_refines block2

end UpWireProtobufCore.Witness

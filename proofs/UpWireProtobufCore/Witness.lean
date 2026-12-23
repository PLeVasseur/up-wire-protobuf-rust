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

/-! ## C3: `up-core` items, `message.rs`, `uuid.rs` and `status.rs` -/

/-- A `UUID` whose sixteen bytes are all one. -/
def uuid1 : up_core.uuid.UUID := { bytes := Array.repeat 16#usize 1#u8 }
/-- The open code 5 (`NOT_FOUND`). -/
def code5 : up_core.status.UStatusCode := { raw := 5#i32 }
/-- An 18-byte `UUID` message: `msb` 1, then `lsb` 2. -/
def uuidMsg : Slice U8 := Slice.from [9#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
  17#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by scalar_tac)
/-- An `Any` envelope: type URL "x" (field 1). -/
def anyX : Slice U8 := Slice.from [10#u8, 1#u8, 120#u8] (by scalar_tac)
/-- A status message: code 5, message "m", one detail `anyX`. -/
def statusMsg : Slice U8 := Slice.from [8#u8, 5#u8, 18#u8, 1#u8, 109#u8, 26#u8, 3#u8, 10#u8, 1#u8, 120#u8]
  (by scalar_tac)
/-- A zeroed eight-byte output buffer. -/
def out8 : Slice U8 := Slice.from (List.replicate 8 0#u8) (by scalar_tac)
/-- Freshly initialized decoder fields. -/
def fields0 : status.StatusFields :=
  { code_value := 0#i32, message_span := none, detail_total := 0#usize }
/-- The status that `statusMsg` encodes. -/
def status5 : UPProtocol.Basics.Proto.UStatus :=
  { code := 5, message := some "m", details := [[10, 1, 120]] }
/-- The decoded view of `statusMsg`. -/
def view5 : status.DecodedStatus :=
  { input := statusMsg,
    fields := { code_value := 5#i32, message_span := some (4#usize, 5#usize), detail_total := 1#usize } }

theorem fields0_rel (bs : Slice U8) : StatusRel bs fields0 { code := 0 } :=
  ⟨by simp [fields0, absI32], by simp [fields0], by simp [fields0], by simp [fields0]⟩

/-- `view5` is what `decode_status` returns for `statusMsg`, so it represents `status5`. -/
theorem view5_rel : ViewRel view5 status5 where
  decoded := by decide +kernel
  fields :=
    { code := by decide +kernel
      message := by decide +kernel
      message_bounds := by
        intro p hp
        simp only [view5, Option.some.injEq] at hp
        subst hp
        exact ⟨by decide, by simp [view5, statusMsg]⟩
      count := by decide +kernel }

theorem ustatuscode_from_raw_w : type_of% (ustatuscode_from_raw_refines (-1)#i32) :=
  ustatuscode_from_raw_refines (-1)#i32

theorem ustatuscode_raw_code_w : type_of% (ustatuscode_raw_code_refines code5) :=
  ustatuscode_raw_code_refines code5

theorem from_words_w : type_of% (from_words_refines 1#u64 2#u64) :=
  from_words_refines 1#u64 2#u64

theorem msb_w : type_of% (msb_refines uuid1) :=
  msb_refines uuid1

theorem lsb_w : type_of% (lsb_refines uuid1) :=
  lsb_refines uuid1

theorem decodeerror_clone_w : type_of% (decodeerror_clone_refines message.DecodeError.OutOfRange) :=
  decodeerror_clone_refines message.DecodeError.OutOfRange

theorem skip_error_w : type_of% (skip_error_refines skip.GroupStackLimit.GroupDepthExceeded) :=
  skip_error_refines skip.GroupStackLimit.GroupDepthExceeded

theorem skip_unknown_w : type_of% (skip_unknown_refines 1#u32 2#u8 block2 0#usize (by simp [block2])) :=
  skip_unknown_refines 1#u32 2#u8 block2 0#usize (by simp [block2])

theorem msb_key_w : type_of% msb_key_refines :=
  msb_key_refines

theorem lsb_key_w : type_of% lsb_key_refines :=
  lsb_key_refines

theorem fixed64_field_w : type_of% (fixed64_field_refines 9#u8 1#u64) :=
  fixed64_field_refines 9#u8 1#u64

theorem uuid_message_w : type_of% (uuid_message_refines uuid1) :=
  uuid_message_refines uuid1

theorem max_uuid_len_w : type_of% max_uuid_len_refines :=
  max_uuid_len_refines

theorem encode_uuid_w : type_of% (encode_uuid_refines uuid1 out8) :=
  encode_uuid_refines uuid1 out8

theorem read_word_w : type_of% (read_word_refines 1#u8 uuidMsg 1#usize (by simp [uuidMsg])) :=
  read_word_refines 1#u8 uuidMsg 1#usize (by simp [uuidMsg])

theorem decode_uuid_w : type_of% (decode_uuid_refines uuidMsg) :=
  decode_uuid_refines uuidMsg

theorem read_block_w : type_of% (read_block_refines 2#u8 block2 0#usize (by simp [block2])) :=
  read_block_refines 2#u8 block2 0#usize (by simp [block2])

theorem byte_span_w : type_of% (byte_span_refines block2 1#usize 3#usize) :=
  byte_span_refines block2 1#usize 3#usize

theorem is_utf8_continuation_w : type_of% (is_utf8_continuation_refines 128#u8) :=
  is_utf8_continuation_refines 128#u8

theorem is_valid_utf8_range_w : type_of% (is_valid_utf8_range_refines block2 1#usize 3#usize) :=
  is_valid_utf8_range_refines block2 1#usize 3#usize

theorem put_byte_w : type_of% (put_byte_refines out8 0#usize 1#u8) :=
  put_byte_refines out8 0#usize 1#u8

theorem put_bytes_w : type_of% (put_bytes_refines out8 0#usize block2 (by simp)) :=
  put_bytes_refines out8 0#usize block2 (by simp)

theorem put_varint_w : type_of% (put_varint_refines out8 0#usize 300#u64 (by simp)) :=
  put_varint_refines out8 0#usize 300#u64 (by simp)

theorem put_block_w : type_of% (put_block_refines out8 0#usize 18#u8 block2) :=
  put_block_refines out8 0#usize 18#u8 block2

theorem encodeerror_clone_w : type_of% (encodeerror_clone_refines message.EncodeError.OutputTooSmall) :=
  encodeerror_clone_refines message.EncodeError.OutputTooSmall

theorem block_len_w : type_of% (block_len_refines block2) :=
  block_len_refines block2

theorem statusfields_clone_w : type_of% (statusfields_clone_refines fields0) :=
  statusfields_clone_refines fields0

theorem decodedstatus_clone_w : type_of% (decodedstatus_clone_refines view5) :=
  decodedstatus_clone_refines view5

theorem decodedstatus_code_w : type_of% (decodedstatus_code_refines view5 status5 view5_rel) :=
  decodedstatus_code_refines view5 status5 view5_rel

theorem decodedstatus_message_bytes_w : type_of% (decodedstatus_message_bytes_refines view5 status5 view5_rel) :=
  decodedstatus_message_bytes_refines view5 status5 view5_rel

theorem decodedstatus_detail_count_w : type_of% (decodedstatus_detail_count_refines view5 status5 view5_rel) :=
  decodedstatus_detail_count_refines view5 status5 view5_rel

theorem decodedstatus_details_w : type_of% (decodedstatus_details_refines view5 status5 view5_rel) :=
  decodedstatus_details_refines view5 status5 view5_rel

theorem find_detail_w : type_of% (find_detail_refines view5.input 0#usize status5 0 (cursor_start view5_rel)) :=
  find_detail_refines view5.input 0#usize status5 0 (cursor_start view5_rel)

theorem next_detail_w : type_of% (next_detail_refines view5.input 0#usize status5 0 (cursor_start view5_rel)) :=
  next_detail_refines view5.input 0#usize status5 0 (cursor_start view5_rel)

theorem signed_code_w : type_of% (signed_code_refines 18446744071562067968#u64) :=
  signed_code_refines 18446744071562067968#u64

theorem read_any_field_w : type_of% (read_any_field_refines 1#u32 2#u8 anyX 1#usize (by simp [anyX])) :=
  read_any_field_refines 1#u32 2#u8 anyX 1#usize (by simp [anyX])

theorem check_any_w : type_of% (check_any_refines anyX) :=
  check_any_refines anyX

theorem read_code_w : type_of% (read_code_refines 0#u8 statusMsg 1#usize (by simp [statusMsg])) :=
  read_code_refines 0#u8 statusMsg 1#usize (by simp [statusMsg])

theorem read_detail_w : type_of% (read_detail_refines fields0 2#u8 statusMsg 6#usize { code := 0 }
    (by simp [statusMsg]) (fields0_rel statusMsg) (by simp [fields0])) :=
  read_detail_refines fields0 2#u8 statusMsg 6#usize { code := 0 }
    (by simp [statusMsg]) (fields0_rel statusMsg) (by simp [fields0])

theorem read_status_field_w : type_of% (read_status_field_refines fields0 1#u32 0#u8 statusMsg 1#usize { code := 0 }
    (by simp [statusMsg]) (fields0_rel statusMsg) (by simp [fields0])) :=
  read_status_field_refines fields0 1#u32 0#u8 statusMsg 1#usize { code := 0 }
    (by simp [statusMsg]) (fields0_rel statusMsg) (by simp [fields0])

theorem read_fields_w : type_of% (read_fields_refines statusMsg) :=
  read_fields_refines statusMsg

theorem decode_status_w : type_of% (decode_status_refines statusMsg) :=
  decode_status_refines statusMsg

theorem head_len_w : type_of% (head_len_refines code5 none none rfl) :=
  head_len_refines code5 none none rfl

theorem detail_len_w : type_of% (detail_len_refines anyX 0#usize 5#usize) :=
  detail_len_refines anyX 0#usize 5#usize

theorem write_head_w : type_of% (write_head_refines code5 (some anyX) out8) :=
  write_head_refines code5 (some anyX) out8

theorem write_detail_w : type_of% (write_detail_refines anyX out8 0#usize) :=
  write_detail_refines anyX out8 0#usize

end UpWireProtobufCore.Witness

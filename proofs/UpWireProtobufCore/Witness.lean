-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Headline

/-!
# Non-vacuity witnesses (`UpWireProtobufCore.Witness`)

Every headline theorem is applied to concrete extracted values with every premise discharged
by ordinary kernel-checked tactics, so every theorem's hypotheses are inhabited and no headline is vacuous.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Basics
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

/-- A `UUID` whose sixteen bytes are all one (non-v7). -/
def uuid1 : up_core.uuid.UUID := { bytes := Array.repeat 16#usize 1#u8 }
/-- A valid RFC 9562 UUIDv7 (version 7 in byte 6, variant 2 in byte 8). -/
def uuidV7 : up_core.uuid.UUID :=
  { bytes := Array.make 16#usize
      [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0x70#u8, 0#u8,
       0x80#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] (by decide) }
/-- The open code 5 (`NOT_FOUND`). -/
def code5 : up_core.status.UStatusCode := { raw := 5#i32 }
/-- An 18-byte `UUID` message: `msb` 1, then `lsb` 2. -/
def uuidMsg : Slice U8 := Slice.from [9#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
  17#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by scalar_tac)
/-- An `Any` envelope: type URL `"x"` (field 1). -/
def anyX : Slice U8 := Slice.from [10#u8, 1#u8, 120#u8] (by scalar_tac)
/-- A single-byte ASCII string `"m"`. -/
def strM : Str := Slice.from [109#u8] (by scalar_tac)
/-- A status message: code 5, message `"m"`, one detail `anyX`. -/
def statusMsg : Slice U8 := Slice.from [8#u8, 5#u8, 18#u8, 1#u8, 109#u8, 26#u8, 3#u8, 10#u8, 1#u8, 120#u8]
  (by scalar_tac)
/-- A zeroed eight-byte output buffer. -/
def out8 : Slice U8 := Slice.from (List.replicate 8 0#u8) (by scalar_tac)
/-- A zeroed 32-byte output buffer. -/
def out32 : Slice U8 := Slice.from (List.replicate 32 0#u8) (by scalar_tac)
/-- A single-element detail slice containing `anyX`. -/
def details1 : Slice (Slice U8) := Slice.from [anyX] (by scalar_tac)
/-- A borrowed `up_core::UStatus` carrying code 5, message `"m"`, and detail `anyX`. -/
def borrowedStatus5 : up_core.status.UStatus :=
  { status_code := code5, developer_message := some strM, detail_payloads := details1 }
/-- An `OwnedStatus 16` holding code 5 and no message. -/
def owned5 : codec.OwnedStatus 16#usize :=
  { code := code5, message_buf := Array.repeat 16#usize 0#u8, message_len := 0#usize,
    has_message := false }
/-- Freshly initialized decoder fields. -/
def fields0 : status.StatusFields :=
  { code_value := 0#i32, message_span := none, detail_total := 0#usize }
/-- The status that `statusMsg` encodes. -/
def status5 : UStatus :=
  { code := 5, message := some "m", details := [[10, 1, 120]] }
/-- The detail-free status that `owned5` represents. -/
def ownedStatus5 : UStatus :=
  { code := 5, message := none, details := [] }
/-- The decoded view of `statusMsg`. -/
def view5 : status.DecodedStatus :=
  { input := statusMsg,
    fields := { code_value := 5#i32, message_span := some (4#usize, 5#usize), detail_total := 1#usize } }
/-- The concrete detail cursor at the start of `view5`. -/
def cursor5 : status.StatusDetails :=
  { input := statusMsg, offset := 0#usize, remaining := 1#usize }
/-- A concrete empty `AuthorityName`. -/
def emptyAuth : up_core.uri.AuthorityName :=
  { octets := Array.repeat 128#usize 0#u8, byte_len := 0#u8 }
/-- A concrete packed `EntityId` (`type_id = 1`, `instance_id = 0`). -/
def entity1 : up_core.uri.EntityId := { packed := 1#u32 }
/-- A concrete `up_core::UUri` (`""`, `type_id = 1`, `instance_id = 0`, `major = 1`, `resource_id = 2`). -/
def uuri1 : up_core.uri.UUri :=
  { authority_field := emptyAuth, entity_field := entity1, major_field := 1#u8, resource_field := 2#u16 }
/-- The spec `UPProtocol.Basics.UUri` represented by `uuri1`. -/
def specUUri1 : UUri :=
  { authorityName := "", typeId := ⟨1, by decide⟩, instanceId := ⟨0, by decide⟩,
    major := ⟨1, by decide⟩, resourceId := ⟨2, by decide⟩ }
/-- A concrete canonical protobuf `UUri` message (`authority = "m"`, `type_id = 1`, `major = 1`, `resource_id = 2`). -/
def uuriMsg : Slice U8 :=
  Slice.from [10#u8, 1#u8, 109#u8, 16#u8, 1#u8, 32#u8, 1#u8, 40#u8, 2#u8] (by scalar_tac)
/-- A concrete Stage-5 packed `UUri` message (`authority = "m"`, `packed = 1`, `major = 1`, `resource_id = 2`). -/
def uuriStage5Msg : Slice U8 :=
  Slice.from [10#u8, 1#u8, 109#u8, 16#u8, 1#u8, 24#u8, 1#u8, 32#u8, 2#u8] (by scalar_tac)
/-- Freshly initialized `UriFields` accumulator. -/
def uriFields0 : uri.UriFields :=
  { host_span := none, entity := none, third := none, fourth := none, fifth := none }
/-- Concrete `ProtobufUUriCodec` for canonical current descriptor. -/
def uuriCodecCurrent : codec.ProtobufUUriCodec := { descriptor := .Current }
/-- Concrete `ProtobufUUriCodec` for Stage-5 `PackedAdapter`. -/
def uuriCodecPacked : codec.ProtobufUUriCodec := { descriptor := .PackedAdapter }

theorem emptyAuth_bytes :
    (absArr emptyAuth.octets).take emptyAuth.byte_len.val = "".toUTF8.toList := by
  simp only [emptyAuth, byteArray_toList_eq_data]
  decide

theorem uuri1_rel : UUriRel uuri1 specUUri1 where
  auth_bounds := by decide
  auth_bytes := emptyAuth_bytes
  type_id := by decide
  instance_id := by decide
  major := by decide
  resource_id := by decide

theorem uriFields0_rel (d : UPProtocol.Wires.Protobuf.Descriptor) (bs : Slice U8) :
    UriFieldsRel d bs uriFields0 {} :=
  ⟨rfl, (fun _ h => by cases h), rfl, rfl, rfl, rfl,
    (fun _ h => by cases h), (fun _ h => by cases h),
    (fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem uuriMsg_host_bytes : absRange uuriMsg 2 3 = "m".toUTF8.toList := by
  simp only [byteArray_toList_eq_data]
  decide

theorem fields0_rel (bs : Slice U8) : StatusRel bs fields0 { code := 0 } :=
  ⟨by simp [fields0, absI32], by simp [fields0], by simp [fields0], by simp [fields0]⟩

theorem owned5_rel : OwnedStatusRel owned5 ownedStatus5 :=
  ⟨by decide, rfl, by decide, by simp [owned5, ownedStatus5]⟩

private theorem strM_eq_m :
    (some strM).map absBytes = (some "m").map (fun s => s.toUTF8.toList) := by
  simp only [Option.map_some, byteArray_toList_eq_data]
  decide

/-- `view5` is what `decode_status` returns for `statusMsg`, so it represents `status5`. -/
theorem view5_rel : ViewRel view5 status5 where
  decoded := by decide
  fields :=
    { code := by decide
      message := by decide
      message_bounds := by
        intro p hp
        simp only [view5, Option.some.injEq] at hp
        subst hp
        exact ⟨by decide, by simp [view5, statusMsg]⟩
      count := by decide }

/-! ## `skip.rs` witnesses -/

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

/-! ## `tag.rs` witnesses -/

theorem low_three_bits_w : type_of% (low_three_bits_refines 18#u64) :=
  low_three_bits_refines 18#u64

theorem u32_to_u64_w : type_of% (u32_to_u64_refines 2#u32) :=
  u32_to_u64_refines 2#u32

theorem u8_to_u64_w : type_of% (u8_to_u64_refines 2#u8) :=
  u8_to_u64_refines 2#u8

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

/-! ## `varint.rs` witnesses -/

theorem varinterror_clone_w : type_of% (varinterror_clone_refines varint.VarintError.OutOfRange) :=
  varinterror_clone_refines varint.VarintError.OutOfRange

theorem low_u8_w : type_of% (low_u8_refines 42#u64) :=
  low_u8_refines 42#u64

theorem low_u32_w : type_of% (low_u32_refines 300#u64) :=
  low_u32_refines 300#u64

theorem read_bounded_varint_w : type_of% (read_bounded_varint_refines varint150 5#usize (by simp)) :=
  read_bounded_varint_refines varint150 5#usize (by simp)

theorem read_varint_w : type_of% (read_varint_refines varint150) :=
  read_varint_refines varint150

theorem read_canonical_varint_w : type_of% (read_canonical_varint_refines varint150) :=
  read_canonical_varint_refines varint150

theorem read_varint_at_most_five_bytes_w : type_of% (read_varint_at_most_five_bytes_refines varint150) :=
  read_varint_at_most_five_bytes_refines varint150

theorem store_byte_w : type_of% (store_byte_refines (N := 10#usize) zeros10 0#usize 150#u8) :=
  store_byte_refines (N := 10#usize) zeros10 0#usize 150#u8

theorem write_varint_w : type_of% (write_varint_refines 300#u64) :=
  write_varint_refines 300#u64

theorem read_uint32_w : type_of% (read_uint32_refines varint150) :=
  read_uint32_refines varint150

theorem read_canonical_uint32_w : type_of% (read_canonical_uint32_refines varint150) :=
  read_canonical_uint32_refines varint150

theorem read_length_delimited_w : type_of% (read_length_delimited_refines block2) :=
  read_length_delimited_refines block2

/-! ## `up-core` witnesses -/

theorem ucode_to_i32_w : type_of% (ucode_to_i32_refines up_core.status.UCode.InvalidArgument) :=
  ucode_to_i32_refines up_core.status.UCode.InvalidArgument

theorem ustatuscode_from_code_w : type_of% (ustatuscode_from_code_refines up_core.status.UCode.NotFound) :=
  ustatuscode_from_code_refines up_core.status.UCode.NotFound

theorem ustatuscode_ok_w : type_of% ustatuscode_ok_refines :=
  ustatuscode_ok_refines

theorem ustatuscode_invalid_argument_w : type_of% ustatuscode_invalid_argument_refines :=
  ustatuscode_invalid_argument_refines

theorem ustatuscode_resource_exhausted_w : type_of% ustatuscode_resource_exhausted_refines :=
  ustatuscode_resource_exhausted_refines

theorem ustatuscode_out_of_range_w : type_of% ustatuscode_out_of_range_refines :=
  ustatuscode_out_of_range_refines

theorem ustatuscode_unimplemented_w : type_of% ustatuscode_unimplemented_refines :=
  ustatuscode_unimplemented_refines

theorem ustatuscode_from_raw_w : type_of% (ustatuscode_from_raw_refines (-1)#i32) :=
  ustatuscode_from_raw_refines (-1)#i32

theorem ustatuscode_raw_code_w : type_of% (ustatuscode_raw_code_refines code5) :=
  ustatuscode_raw_code_refines code5

theorem ustatuscode_eq_w : type_of% (ustatuscode_eq_refines code5 code5) :=
  ustatuscode_eq_refines code5 code5

theorem ustatus_with_details_w :
    type_of% (ustatus_with_details_refines code5 (some strM) details1 (some "m") strM_eq_m) :=
  ustatus_with_details_refines code5 (some strM) details1 (some "m") strM_eq_m

theorem ustatus_code_w : type_of% (ustatus_code_refines borrowedStatus5) :=
  ustatus_code_refines borrowedStatus5

theorem ustatus_message_w :
    type_of% (ustatus_message_refines borrowedStatus5 (some "m") strM_eq_m) :=
  ustatus_message_refines borrowedStatus5 (some "m") strM_eq_m

theorem ustatus_details_w : type_of% (ustatus_details_refines borrowedStatus5) :=
  ustatus_details_refines borrowedStatus5

theorem from_words_w : type_of% (from_words_refines 1#u64 2#u64) :=
  from_words_refines 1#u64 2#u64

theorem msb_w : type_of% (msb_refines uuid1) :=
  msb_refines uuid1

theorem lsb_w : type_of% (lsb_refines uuid1) :=
  lsb_refines uuid1

theorem uuid_version_w : type_of% (uuid_version_refines uuidV7) :=
  uuid_version_refines uuidV7

theorem uuid_variant_w : type_of% (uuid_variant_refines uuidV7) :=
  uuid_variant_refines uuidV7

theorem uuid_is_uprotocol_w : type_of% (uuid_is_uprotocol_refines uuidV7) :=
  uuid_is_uprotocol_refines uuidV7

/-! ## `message.rs` witnesses -/

theorem decodeerror_clone_w : type_of% (decodeerror_clone_refines message.DecodeError.OutOfRange) :=
  decodeerror_clone_refines message.DecodeError.OutOfRange

theorem decodeerror_from_group_stack_limit_w :
    type_of% (decodeerror_from_group_stack_limit_refines skip.GroupStackLimit.GroupDepthExceeded) :=
  decodeerror_from_group_stack_limit_refines skip.GroupStackLimit.GroupDepthExceeded

theorem decodeerror_from_varint_error_w :
    type_of% (decodeerror_from_varint_error_refines varint.VarintError.OutOfRange) :=
  decodeerror_from_varint_error_refines varint.VarintError.OutOfRange

theorem decodeerror_to_status_code_w :
    type_of% (decodeerror_to_status_code_refines message.DecodeError.InvalidUuid) :=
  decodeerror_to_status_code_refines message.DecodeError.InvalidUuid

theorem encodeerror_clone_w : type_of% (encodeerror_clone_refines message.EncodeError.OutputTooSmall) :=
  encodeerror_clone_refines message.EncodeError.OutputTooSmall

theorem encodeerror_to_status_code_w :
    type_of% (encodeerror_to_status_code_refines message.EncodeError.OutputTooSmall) :=
  encodeerror_to_status_code_refines message.EncodeError.OutputTooSmall

theorem skip_error_w : type_of% (skip_error_refines skip.GroupStackLimit.GroupDepthExceeded) :=
  skip_error_refines skip.GroupStackLimit.GroupDepthExceeded

theorem skip_unknown_w : type_of% (skip_unknown_refines 1#u32 2#u8 block2 0#usize (by simp [block2])) :=
  skip_unknown_refines 1#u32 2#u8 block2 0#usize (by simp [block2])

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

theorem representable_len_u64_w : type_of% (representable_len_u64_refines 3#usize) :=
  representable_len_u64_refines 3#usize

theorem put_block_w : type_of% (put_block_refines out8 0#usize 18#u8 block2) :=
  put_block_refines out8 0#usize 18#u8 block2

theorem block_len_w : type_of% (block_len_refines block2) :=
  block_len_refines block2

theorem bytes_eq_w : type_of% (bytes_eq_refines block2 block2) :=
  bytes_eq_refines block2 block2

/-! ## `uuid.rs` witnesses -/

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

theorem decode_uprotocol_uuid_w : type_of% (decode_uprotocol_uuid_refines uuidMsg) :=
  decode_uprotocol_uuid_refines uuidMsg

/-! ## `status.rs` witnesses -/

theorem statusfields_clone_w : type_of% (statusfields_clone_refines fields0) :=
  statusfields_clone_refines fields0

theorem decodedstatus_clone_w : type_of% (decodedstatus_clone_refines view5) :=
  decodedstatus_clone_refines view5

theorem decodedstatus_code_w : type_of% (decodedstatus_code_refines view5 status5 view5_rel) :=
  decodedstatus_code_refines view5 status5 view5_rel

theorem decodedstatus_message_bytes_w : type_of% (decodedstatus_message_bytes_refines view5 status5 view5_rel) :=
  decodedstatus_message_bytes_refines view5 status5 view5_rel

theorem decodedstatus_message_w : type_of% (decodedstatus_message_refines view5 status5 view5_rel) :=
  decodedstatus_message_refines view5 status5 view5_rel

theorem decodedstatus_detail_count_w : type_of% (decodedstatus_detail_count_refines view5 status5 view5_rel) :=
  decodedstatus_detail_count_refines view5 status5 view5_rel

theorem decodedstatus_details_w : type_of% (decodedstatus_details_refines view5 status5 view5_rel) :=
  decodedstatus_details_refines view5 status5 view5_rel

theorem statusdetails_clone_w : type_of% (statusdetails_clone_refines cursor5) :=
  statusdetails_clone_refines cursor5

theorem statusdetails_remaining_w :
    type_of% (statusdetails_remaining_refines cursor5 status5 0 (by simp [cursor5, status5])) :=
  statusdetails_remaining_refines cursor5 status5 0 (by simp [cursor5, status5])

theorem statusdetails_size_hint_bounds_w :
    type_of% (statusdetails_size_hint_bounds_refines cursor5 status5 0 (by simp [cursor5, status5])) :=
  statusdetails_size_hint_bounds_refines cursor5 status5 0 (by simp [cursor5, status5])

theorem statusdetails_next_item_w :
    type_of% (statusdetails_next_item_refines cursor5 status5 0
      (by simpa [cursor5, view5] using cursor_start view5_rel) (by simp [cursor5, status5])) :=
  statusdetails_next_item_refines cursor5 status5 0
    (by simpa [cursor5, view5] using cursor_start view5_rel) (by simp [cursor5, status5])

theorem details_all_w : type_of% (details_all_refines view5 status5 view5_rel) :=
  details_all_refines view5 status5 view5_rel

theorem fill_slots_w :
    type_of% (fill_slots_refines view5 status5 view5_rel details1 1#usize
      (by simp [status5]) (by simp [details1])) :=
  fill_slots_refines view5 status5 view5_rel details1 1#usize
    (by simp [status5]) (by simp [details1])

theorem decodedstatus_to_status_w :
    type_of% (decodedstatus_to_status_refines view5 status5 view5_rel details1) :=
  decodedstatus_to_status_refines view5 status5 view5_rel details1

theorem opt_bytes_eq_w : type_of% (opt_bytes_eq_refines (some anyX) (some anyX)) :=
  opt_bytes_eq_refines (some anyX) (some anyX)

theorem details_iter_eq_w :
    type_of% (details_iter_eq_refines view5 view5 status5 status5 view5_rel view5_rel 1#usize
      (by simp [status5]) (by simp [status5])) :=
  details_iter_eq_refines view5 view5 status5 status5 view5_rel view5_rel 1#usize
    (by simp [status5]) (by simp [status5])

theorem decodedstatus_eq_w :
    type_of% (decodedstatus_eq_refines view5 view5 status5 status5 view5_rel view5_rel) :=
  decodedstatus_eq_refines view5 view5 status5 status5 view5_rel view5_rel

theorem find_detail_w : type_of% (find_detail_refines view5.input 0#usize status5 0 (cursor_start view5_rel)) :=
  find_detail_refines view5.input 0#usize status5 0 (cursor_start view5_rel)

theorem next_detail_w : type_of% (next_detail_refines view5.input 0#usize status5 0 (cursor_start view5_rel)) :=
  next_detail_refines view5.input 0#usize status5 0 (cursor_start view5_rel)

theorem detail_source_next_at_w :
    type_of% (detail_source_next_at_refines view5.input 0#usize status5 0 (cursor_start view5_rel)) :=
  detail_source_next_at_refines view5.input 0#usize status5 0 (cursor_start view5_rel)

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

theorem sign_extend_i32_w : type_of% (sign_extend_i32_refines (-1)#i32) :=
  sign_extend_i32_refines (-1)#i32

theorem head_len_w : type_of% (head_len_refines code5 none none rfl) :=
  head_len_refines code5 none none rfl

theorem detail_len_w : type_of% (detail_len_refines anyX 0#usize 5#usize) :=
  detail_len_refines anyX 0#usize 5#usize

theorem detail_slice_detail_len_at_w :
    type_of% (detail_slice_detail_len_at_refines details1 0#usize 5#usize) :=
  detail_slice_detail_len_at_refines details1 0#usize 5#usize

theorem detail_slice_write_detail_at_w :
    type_of% (detail_slice_write_detail_at_refines details1 0#usize out32 0#usize) :=
  detail_slice_write_detail_at_refines details1 0#usize out32 0#usize

theorem measure_details_w : type_of% (measure_details_refines details1 5#usize) :=
  measure_details_refines details1 5#usize

theorem write_head_w : type_of% (write_head_refines code5 (some anyX) out8) :=
  write_head_refines code5 (some anyX) out8

theorem write_detail_w : type_of% (write_detail_refines anyX out8 0#usize) :=
  write_detail_refines anyX out8 0#usize

theorem write_details_w :
    type_of% (write_details_refines details1 out32 0#usize (by decide) (by decide)) :=
  write_details_refines details1 out32 0#usize (by decide) (by decide)

theorem encode_status_w :
    type_of% (encode_status_refines borrowedStatus5 (some "m") strM_eq_m out32) :=
  encode_status_refines borrowedStatus5 (some "m") strM_eq_m out32

/-! ## `codec.rs` witnesses -/

theorem from_utf8_w : type_of% (from_utf8_refines strM) :=
  from_utf8_refines strM

theorem str_as_bytes_w : type_of% (str_as_bytes_refines strM) :=
  str_as_bytes_refines strM

theorem protobuf_wire_format_id_w : type_of% protobuf_wire_format_id_refines :=
  protobuf_wire_format_id_refines

theorem protobuf_uuid_codec_clone_w :
    type_of% (protobuf_uuid_codec_clone_refines (() : codec.ProtobufUuidCodec)) :=
  protobuf_uuid_codec_clone_refines (() : codec.ProtobufUuidCodec)

theorem protobuf_uuid_codec_eq_w :
    type_of% (protobuf_uuid_codec_eq_refines (() : codec.ProtobufUuidCodec) (() : codec.ProtobufUuidCodec)) :=
  protobuf_uuid_codec_eq_refines (() : codec.ProtobufUuidCodec) (() : codec.ProtobufUuidCodec)

theorem protobuf_uuid_codec_wire_format_w :
    type_of% (protobuf_uuid_codec_wire_format_refines (() : codec.ProtobufUuidCodec)) :=
  protobuf_uuid_codec_wire_format_refines (() : codec.ProtobufUuidCodec)

theorem protobuf_uuid_codec_encode_w :
    type_of% (protobuf_uuid_codec_encode_refines (() : codec.ProtobufUuidCodec) uuidV7 out32) :=
  protobuf_uuid_codec_encode_refines (() : codec.ProtobufUuidCodec) uuidV7 out32

theorem protobuf_uuid_codec_decode_into_w :
    type_of% (protobuf_uuid_codec_decode_into_refines (() : codec.ProtobufUuidCodec) uuidMsg uuidV7) :=
  protobuf_uuid_codec_decode_into_refines (() : codec.ProtobufUuidCodec) uuidMsg uuidV7

theorem owned_status_clone_w : type_of% (owned_status_clone_refines owned5) :=
  owned_status_clone_refines owned5

theorem owned_status_from_code_w : type_of% (owned_status_from_code_refines 16#usize code5) :=
  owned_status_from_code_refines 16#usize code5

theorem owned_status_empty_w : type_of% (owned_status_empty_refines 16#usize) :=
  owned_status_empty_refines 16#usize

theorem owned_status_with_message_w :
    type_of% (owned_status_with_message_refines 16#usize code5 (some strM) (some "m") strM_eq_m) :=
  owned_status_with_message_refines 16#usize code5 (some strM) (some "m") strM_eq_m

theorem owned_status_code_w : type_of% (owned_status_code_refines owned5 ownedStatus5 owned5_rel) :=
  owned_status_code_refines owned5 ownedStatus5 owned5_rel

theorem owned_status_message_bytes_w :
    type_of% (owned_status_message_bytes_refines owned5 ownedStatus5 owned5_rel) :=
  owned_status_message_bytes_refines owned5 ownedStatus5 owned5_rel

theorem owned_status_message_w :
    type_of% (owned_status_message_refines owned5 ownedStatus5 owned5_rel) :=
  owned_status_message_refines owned5 ownedStatus5 owned5_rel

theorem owned_status_as_status_w :
    type_of% (owned_status_as_status_refines owned5 ownedStatus5 owned5_rel) :=
  owned_status_as_status_refines owned5 ownedStatus5 owned5_rel

theorem owned_status_eq_w :
    type_of% (owned_status_eq_refines owned5 owned5 ownedStatus5 ownedStatus5 owned5_rel owned5_rel) :=
  owned_status_eq_refines owned5 owned5 ownedStatus5 ownedStatus5 owned5_rel owned5_rel

theorem protobuf_status_codec_clone_w :
    type_of% (protobuf_status_codec_clone_refines (CAP := 16#usize) (() : codec.ProtobufStatusCodec 16#usize)) :=
  protobuf_status_codec_clone_refines (CAP := 16#usize) (() : codec.ProtobufStatusCodec 16#usize)

theorem protobuf_status_codec_eq_w :
    type_of% (protobuf_status_codec_eq_refines (CAP := 16#usize)
      (() : codec.ProtobufStatusCodec 16#usize) (() : codec.ProtobufStatusCodec 16#usize)) :=
  protobuf_status_codec_eq_refines (CAP := 16#usize)
    (() : codec.ProtobufStatusCodec 16#usize) (() : codec.ProtobufStatusCodec 16#usize)

theorem protobuf_status_codec_wire_format_w :
    type_of% (protobuf_status_codec_wire_format_refines (CAP := 16#usize) (() : codec.ProtobufStatusCodec 16#usize)) :=
  protobuf_status_codec_wire_format_refines (CAP := 16#usize) (() : codec.ProtobufStatusCodec 16#usize)

theorem protobuf_status_codec_encode_w :
    type_of% (protobuf_status_codec_encode_refines (CAP := 16#usize)
      (() : codec.ProtobufStatusCodec 16#usize) owned5 ownedStatus5 owned5_rel out32) :=
  protobuf_status_codec_encode_refines (CAP := 16#usize)
    (() : codec.ProtobufStatusCodec 16#usize) owned5 ownedStatus5 owned5_rel out32

theorem protobuf_status_codec_decode_into_w :
    type_of% (protobuf_status_codec_decode_into_refines (CAP := 16#usize)
      (() : codec.ProtobufStatusCodec 16#usize) statusMsg owned5) :=
  protobuf_status_codec_decode_into_refines (CAP := 16#usize)
    (() : codec.ProtobufStatusCodec 16#usize) statusMsg owned5

/-! ## `up-core::uri` witnesses -/

theorem max_authority_len_w : type_of% max_authority_len_refines :=
  max_authority_len_refines

theorem byte_or_w : type_of% (byte_or_refines uuriMsg 0#usize 0#u8) :=
  byte_or_refines uuriMsg 0#usize 0#u8

theorem write_byte_w : type_of% (write_byte_refines (N := 10#usize) zeros10 0#usize 109#u8) :=
  write_byte_refines (N := 10#usize) zeros10 0#usize 109#u8

theorem up_core_is_utf8_cont_w : type_of% (up_core_is_utf8_cont_refines 128#u8) :=
  up_core_is_utf8_cont_refines 128#u8

theorem up_core_is_valid_utf8_range_w : type_of% (up_core_is_valid_utf8_range_refines uuriMsg 2#usize 3#usize) :=
  up_core_is_valid_utf8_range_refines uuriMsg 2#usize 3#usize

theorem up_core_is_valid_utf8_w : type_of% (up_core_is_valid_utf8_refines strM) :=
  up_core_is_valid_utf8_refines strM

theorem copy_authority_range_w : type_of% (copy_authority_range_refines uuriMsg 2#usize 3#usize) :=
  copy_authority_range_refines uuriMsg 2#usize 3#usize

theorem authority_empty_w : type_of% authority_empty_refines :=
  authority_empty_refines

theorem authority_from_utf8_bytes_w : type_of% (authority_from_utf8_bytes_refines strM) :=
  authority_from_utf8_bytes_refines strM

theorem authority_as_bytes_w : type_of% (authority_as_bytes_refines emptyAuth) :=
  authority_as_bytes_refines emptyAuth

theorem entity_id_from_packed_w : type_of% (entity_id_from_packed_refines 1#u32) :=
  entity_id_from_packed_refines 1#u32

theorem entity_id_from_parts_w : type_of% (entity_id_from_parts_refines 1#u16 0#u16) :=
  entity_id_from_parts_refines 1#u16 0#u16

theorem entity_id_type_id_w : type_of% (entity_id_type_id_refines entity1) :=
  entity_id_type_id_refines entity1

theorem entity_id_instance_id_w : type_of% (entity_id_instance_id_refines entity1) :=
  entity_id_instance_id_refines entity1

theorem uuri_from_packed_fields_w :
    type_of% (uuri_from_packed_fields_refines emptyAuth entity1 1#u8 2#u16 "" (by decide) emptyAuth_bytes) :=
  uuri_from_packed_fields_refines emptyAuth entity1 1#u8 2#u16 "" (by decide) emptyAuth_bytes

theorem uuri_authority_bytes_w : type_of% (uuri_authority_bytes_refines uuri1 specUUri1 uuri1_rel) :=
  uuri_authority_bytes_refines uuri1 specUUri1 uuri1_rel

theorem uuri_type_id_w : type_of% (uuri_type_id_refines uuri1 specUUri1 uuri1_rel) :=
  uuri_type_id_refines uuri1 specUUri1 uuri1_rel

theorem uuri_instance_id_w : type_of% (uuri_instance_id_refines uuri1 specUUri1 uuri1_rel) :=
  uuri_instance_id_refines uuri1 specUUri1 uuri1_rel

theorem uuri_major_version_w : type_of% (uuri_major_version_refines uuri1 specUUri1 uuri1_rel) :=
  uuri_major_version_refines uuri1 specUUri1 uuri1_rel

theorem uuri_resource_id_w : type_of% (uuri_resource_id_refines uuri1 specUUri1 uuri1_rel) :=
  uuri_resource_id_refines uuri1 specUUri1 uuri1_rel

/-! ## `uri.rs` witnesses -/

theorem max_uuri_len_w : type_of% max_uuri_len_refines :=
  max_uuri_len_refines

theorem authority_key_w : type_of% authority_key_refines :=
  authority_key_refines

theorem type_id_key_w : type_of% type_id_key_refines :=
  type_id_key_refines

theorem instance_id_key_w : type_of% instance_id_key_refines :=
  instance_id_key_refines

theorem major_version_key_w : type_of% major_version_key_refines :=
  major_version_key_refines

theorem resource_id_key_w : type_of% resource_id_key_refines :=
  resource_id_key_refines

theorem uri_descriptor_clone_w : type_of% (uri_descriptor_clone_refines .PackedAdapter) :=
  uri_descriptor_clone_refines .PackedAdapter

theorem uri_descriptor_eq_w : type_of% (uri_descriptor_eq_refines .Current .PackedAdapter) :=
  uri_descriptor_eq_refines .Current .PackedAdapter

theorem is_known_numeric_field_w : type_of% (is_known_numeric_field_refines .PackedAdapter 2#u32) :=
  is_known_numeric_field_refines .PackedAdapter 2#u32

theorem numeric_limit_w : type_of% (numeric_limit_refines .PackedAdapter 2#u32) :=
  numeric_limit_refines .PackedAdapter 2#u32

theorem uri_fields_clone_w : type_of% (uri_fields_clone_refines uriFields0) :=
  uri_fields_clone_refines uriFields0

theorem low_u16_w : type_of% (low_u16_refines 100#u32) :=
  low_u16_refines 100#u32

theorem low_u8_of_u32_w : type_of% (low_u8_of_u32_refines 1#u32) :=
  low_u8_of_u32_refines 1#u32

theorem scalar_len_w : type_of% (scalar_len_refines 1#u64 (by decide)) :=
  scalar_len_refines 1#u64 (by decide)

theorem put_scalar_w : type_of% (put_scalar_refines out32 0#usize 16#u8 1#u64 (by simp) (by decide)) :=
  put_scalar_refines out32 0#usize 16#u8 1#u64 (by simp) (by decide)

theorem encoded_uuri_len_w : type_of% (encoded_uuri_len_refines uuri1 specUUri1 uuri1_rel) :=
  encoded_uuri_len_refines uuri1 specUUri1 uuri1_rel

theorem write_uuri_w : type_of% (write_uuri_refines uuri1 specUUri1 uuri1_rel out32) :=
  write_uuri_refines uuri1 specUUri1 uuri1_rel out32

theorem encode_uuri_w : type_of% (encode_uuri_refines uuri1 specUUri1 uuri1_rel out32) :=
  encode_uuri_refines uuri1 specUUri1 uuri1_rel out32

theorem read_uri_scalar_w :
    type_of% (read_uri_scalar_refines .Current 2#u32 0#u8 uuriMsg 4#usize (by simp [uuriMsg])) :=
  read_uri_scalar_refines .Current 2#u32 0#u8 uuriMsg 4#usize (by simp [uuriMsg])

theorem read_uri_field_w :
    type_of% (read_uri_field_refines .Current uriFields0 1#u32 2#u8 uuriMsg 1#usize {}
      (by simp [uuriMsg]) (uriFields0_rel .current uuriMsg)) :=
  read_uri_field_refines .Current uriFields0 1#u32 2#u8 uuriMsg 1#usize {}
    (by simp [uuriMsg]) (uriFields0_rel .current uuriMsg)

theorem read_uri_fields_w : type_of% (read_uri_fields_refines .Current uuriMsg) :=
  read_uri_fields_refines .Current uuriMsg

theorem build_authority_w :
    type_of% (build_authority_refines uuriMsg (2#usize, 3#usize) "m"
      ⟨by decide, by simp [uuriMsg]⟩ uuriMsg_host_bytes) :=
  build_authority_refines uuriMsg (2#usize, 3#usize) "m"
    ⟨by decide, by simp [uuriMsg]⟩ uuriMsg_host_bytes

theorem convert_uri_fields_w :
    type_of% (convert_uri_fields_refines .Current uuriMsg uriFields0 {} (uriFields0_rel .current uuriMsg)) :=
  convert_uri_fields_refines .Current uuriMsg uriFields0 {} (uriFields0_rel .current uuriMsg)

theorem decode_uuri_w : type_of% (decode_uuri_refines .Current uuriMsg) :=
  decode_uuri_refines .Current uuriMsg

theorem decode_uuri_packed_w : type_of% (decode_uuri_refines .PackedAdapter uuriStage5Msg) :=
  decode_uuri_refines .PackedAdapter uuriStage5Msg

/-! ## `codec.rs` (`ProtobufUUriCodec`) witnesses -/

theorem protobuf_uuri_codec_clone_w :
    type_of% (protobuf_uuri_codec_clone_refines uuriCodecCurrent) :=
  protobuf_uuri_codec_clone_refines uuriCodecCurrent

theorem protobuf_uuri_codec_new_w :
    type_of% (protobuf_uuri_codec_new_refines .PackedAdapter) :=
  protobuf_uuri_codec_new_refines .PackedAdapter

theorem protobuf_uuri_codec_current_w : type_of% protobuf_uuri_codec_current_refines :=
  protobuf_uuri_codec_current_refines

theorem protobuf_uuri_codec_packed_adapter_w : type_of% protobuf_uuri_codec_packed_adapter_refines :=
  protobuf_uuri_codec_packed_adapter_refines

theorem protobuf_uuri_codec_descriptor_w :
    type_of% (protobuf_uuri_codec_descriptor_refines uuriCodecPacked) :=
  protobuf_uuri_codec_descriptor_refines uuriCodecPacked

theorem protobuf_uuri_codec_eq_w :
    type_of% (protobuf_uuri_codec_eq_refines uuriCodecCurrent uuriCodecPacked) :=
  protobuf_uuri_codec_eq_refines uuriCodecCurrent uuriCodecPacked

theorem protobuf_uuri_codec_wire_format_w :
    type_of% (protobuf_uuri_codec_wire_format_refines uuriCodecCurrent) :=
  protobuf_uuri_codec_wire_format_refines uuriCodecCurrent

theorem protobuf_uuri_codec_encode_w :
    type_of% (protobuf_uuri_codec_encode_refines uuriCodecCurrent uuri1 specUUri1 uuri1_rel out32) :=
  protobuf_uuri_codec_encode_refines uuriCodecCurrent uuri1 specUUri1 uuri1_rel out32

theorem protobuf_uuri_codec_encode_packed_w :
    type_of% (protobuf_uuri_codec_encode_refines uuriCodecPacked uuri1 specUUri1 uuri1_rel out32) :=
  protobuf_uuri_codec_encode_refines uuriCodecPacked uuri1 specUUri1 uuri1_rel out32

theorem protobuf_uuri_codec_decode_into_w :
    type_of% (protobuf_uuri_codec_decode_into_refines uuriCodecCurrent uuriMsg uuri1) :=
  protobuf_uuri_codec_decode_into_refines uuriCodecCurrent uuriMsg uuri1

theorem protobuf_uuri_codec_decode_into_packed_w :
    type_of% (protobuf_uuri_codec_decode_into_refines uuriCodecPacked uuriStage5Msg uuri1) :=
  protobuf_uuri_codec_decode_into_refines uuriCodecPacked uuriStage5Msg uuri1

end UpWireProtobufCore.Witness

-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.StatusView
import UpWireProtobufCore.Writer

/-!
# Atomic `UStatus` encoding

`head_len`, `detail_len`, and `measure_details` measure and validate. `write_head`, `write_detail`,
and `write_details` write exactly the measured chunks. `status_chunks` states that those chunks in
order are `Protobuf.status`, representable exactly when `Messages.writeStatusGD` (the pinned
`Protobuf.writeStatus?` with GD-1 envelopes) is.

`encode_status_spec` proves directly on the extracted Rust `status.encode_status` that every refusal
leaves the output unchanged and that a success writes the specification's encoding at offset 0.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Basics UPProtocol.Wires.Protobuf
open UpWireProtobufCore.Messages

namespace UpWireProtobufCore

/-- A detail is a valid `GD-1` envelope with a representable length. -/
def detailValid (d : Bytes) : Bool := succeeded (anyValidGD d) && decide (d.length < 2 ^ 31)

/-- The bytes written for one detail. -/
def detailChunk (d : Bytes) : Bytes := UInt8.ofNat 26 :: varint 10 d.length ++ d

/-- The code field of `Protobuf.status`: elided when zero. -/
def codeChunk (c : Int32) : Bytes := if c = 0 then [] else 8 :: int32Bytes c

/-- The message field for UTF-8 bytes `m`. -/
def textChunk : Option Bytes → Bytes
  | none => []
  | some m => UInt8.ofNat 18 :: varint 10 m.length ++ m

/-- Whether the message length is representable. -/
def textValid : Option Bytes → Bool
  | none => true
  | some m => decide (m.length < 2 ^ 31)

theorem i32_toInt (x : I32) : (absI32 x).toInt = x.val := by
  unfold absI32
  have := x.hBounds
  apply Int32.toInt_ofInt_of_le <;> scalar_tac

/-- `sign_extend_i32` produces the 64-bit two's-complement extension whose 10-byte varint is
`int32Bytes (absI32 raw)`. -/
@[step]
theorem sign_extend_i32_spec (raw : I32) :
    status.sign_extend_i32 raw ⦃ r =>
      r.val = (if 0 ≤ (absI32 raw).toInt then (absI32 raw).toInt.toNat
               else (2 ^ 64 + (absI32 raw).toInt).toNat) ∧
      varint 10 r.val = int32Bytes (absI32 raw) ⦄ := by
  unfold status.sign_extend_i32
  have hlit := i32_to_le_bytes_little raw
  have hlen : (core.num.I32.to_le_bytes raw).val.length = 4 := by simp
  rcases hbytes : (core.num.I32.to_le_bytes raw).val with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩ <;>
    simp [hbytes] at hlen
  rw [hbytes] at hlit
  simp only [List.map_cons, List.map_nil, UPProtocol.Wires.Protobuf.little, List.cons.injEq] at hlit
  obtain ⟨e0, e1, e2, e3, _⟩ := hlit
  have hbv : ∀ (b : U8) (n : Nat), UInt8.ofNat b.val = UInt8.ofNat n → b.val = n % 256 := by
    intro b n h
    have hb := b.hBounds
    have ht := congrArg UInt8.toNat h
    simp only [UInt8.toNat_ofNat'] at ht
    rw [Nat.mod_eq_of_lt (by simpa [u8_size] using hb)] at ht
    simpa using ht
  have hb0 := hbv b0 raw.bv.toNat e0
  have hb1 := hbv b1 (raw.bv.toNat / 256) e1
  have hb2 := hbv b2 (raw.bv.toNat / 256 / 256) e2
  have hb3 := hbv b3 (raw.bv.toNat / 256 / 256 / 256) e3
  have hnatlt : raw.bv.toNat < 2 ^ 32 := raw.bv.isLt
  have hlow : b0.val + 256 * (b1.val + 256 * (b2.val + 256 * b3.val)) = raw.bv.toNat := by
    rw [hb0, hb1, hb2, hb3]; omega
  have ht := i32_toInt raw
  have hval_def : raw.val = raw.bv.toInt := rfl
  simp only [lift, bind_ok, Array.index_usize, Array.getElem?_Usize_eq, hbytes,
    show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  by_cases hneg : raw < 0#i32
  · have hnv : raw.val < 0 := by scalar_tac
    have hge : 2 ^ 31 ≤ raw.bv.toNat := by
      rw [hval_def, BitVec.toInt] at hnv
      split at hnv <;> omega
    have hraw_eq : raw.val = (raw.bv.toNat : Int) - 2 ^ 32 := by
      rw [hval_def, BitVec.toInt]
      have : ¬ 2 * raw.bv.toNat < 2 ^ 32 := by omega
      simp only [this, ↓reduceIte]
      rfl
    simp only [hneg, ↓reduceIte, bind_ok, WP.spec_ok]
    have hr : (core.num.U64.from_le_bytes (Array.make 8#usize [b0, b1, b2, b3, 255#u8, 255#u8, 255#u8, 255#u8])).val =
        (if 0 ≤ (absI32 raw).toInt then (absI32 raw).toInt.toNat
         else (2 ^ 64 + (absI32 raw).toInt).toNat) := by
      rw [u64_from_le_bytes_val, ht]
      have h255 : (255#u8).val = 255 := rfl
      rw [h255]
      have hnot : ¬ (0 : Int) ≤ raw.val := by omega
      simp only [hnot, ↓reduceIte]
      omega
    exact ⟨hr, by rw [hr]; rfl⟩
  · have hnv : 0 ≤ raw.val := by scalar_tac
    have hlt31 : raw.bv.toNat < 2 ^ 31 := by
      rw [hval_def, BitVec.toInt] at hnv
      split at hnv <;> omega
    have hraw_eq : raw.val = (raw.bv.toNat : Int) := by
      rw [hval_def, BitVec.toInt]
      have : 2 * raw.bv.toNat < 2 ^ 32 := by omega
      simp only [this, ↓reduceIte]
    simp only [hneg, ↓reduceIte, bind_ok, WP.spec_ok]
    have hr : (core.num.U64.from_le_bytes (Array.make 8#usize [b0, b1, b2, b3, 0#u8, 0#u8, 0#u8, 0#u8])).val =
        (if 0 ≤ (absI32 raw).toInt then (absI32 raw).toInt.toNat
         else (2 ^ 64 + (absI32 raw).toInt).toNat) := by
      rw [u64_from_le_bytes_val, ht]
      have h0 : (0#u8).val = 0 := rfl
      rw [h0]
      simp only [hnv, ↓reduceIte]
      omega
    exact ⟨hr, by rw [hr]; rfl⟩

theorem varint_mono : ∀ (k m n : Nat), n < 128 ^ (k + 1) → k ≤ m →
    varint (m + 1) n = varint (k + 1) n
  | 0, m, n, h, _ => by
    have h' : n < 128 := by simpa using h
    rw [varint_succ, varint_succ]
    simp [h']
  | k + 1, m, n, h, hkm => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [varint_succ, varint_succ (k + 1)]
    split
    · rfl
    · rw [varint_mono k m' (n / 128) (by rw [pow_succ] at h; omega) (by omega)]

theorem varint_ten_eq_five (n : Nat) (h : n < 2 ^ 35) : varint 10 n = varint 5 n :=
  varint_mono 4 9 n (by simpa using h) (by omega)

theorem block_eq (key : Nat) (xs : List UInt8) (h : xs.length < 2 ^ 31) :
    UInt8.ofNat key :: varint 10 xs.length ++ xs = block (UInt8.ofNat key) xs := by
  rw [varint_ten_eq_five xs.length (by omega)]
  simp [block]

theorem details_eq (ds : List Bytes) (h : ds.all detailValid = true) :
    ds.flatMap detailChunk = ds.flatMap (block 26) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hl : d.length < 2 ^ 31 := by
      have := h.1; simp [detailValid] at this; exact this.2
    simp only [List.flatMap_cons, ih h.2, detailChunk]
    rw [block_eq 26 d hl]; rfl

private theorem absCode_eq (c : up_core.status.UStatusCode) : absCode c = absI32 c.raw := rfl

theorem varint_length_le : ∀ (k n : Nat), (varint k n).length ≤ k
  | 0, _ => by simp [varint]
  | k + 1, n => by
    rw [varint_succ]
    split
    · simp
    · have := varint_length_le k (n / 128)
      simp only [List.length_cons]; omega

/-! ## Measuring -/

theorem block_len_spec (src : Slice U8) :
    message.block_len src ⦃ r =>
      match r with
      | none => 2 ^ 31 ≤ src.length
      | some n => src.length < 2 ^ 31 ∧ n.val = 1 + (varint 10 src.length).length + src.length ⦄ := by
  unfold message.block_len
  step with representable_len_u64_spec as ⟨o, ho⟩
  by_cases hbig : src.length ≥ 2 ^ 31
  · have hnlt : ¬ (Slice.len src).val < 2 ^ 31 := by
      simp only [Slice.len, Usize.ofNatCore_val_eq]; simp only [Slice.length] at hbig; omega
    simp only [hnlt, ↓reduceIte] at ho
    cases o with
    | some _ => simp at ho
    | none => simp only [WP.spec_ok]; exact hbig
  · have hlt : (Slice.len src).val < 2 ^ 31 := by
      simp only [Slice.len, Usize.ofNatCore_val_eq]; simp only [Slice.length] at hbig; omega
    simp only [hlt, ↓reduceIte] at ho
    cases o with
    | none => simp at ho
    | some len64 =>
      simp only [Option.map_some, Option.some.injEq, Slice.len, Usize.ofNatCore_val_eq] at ho
      have hlen64 : len64.val = src.length := by simpa [Slice.length] using ho
      have h31 : src.length < 2 ^ 31 := by omega
      step with write_varint_spec as ⟨arr, len, _, _, _, h10, hlen⟩
      rw [hlen64] at hlen
      have hl : (Slice.len src).val = src.length := by simp [Slice.len, Slice.length]
      have hw1 : (core.num.Usize.wrapping_add (Slice.len src) len).val = src.length + len.val := by
        rw [usize_wadd_small _ _ (by rw [hl]; omega), hl]
      have hw2 : (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add (Slice.len src) len)
          1#usize).val = src.length + len.val + 1 := by
        have h1 : (1#usize : Usize).val = 1 := rfl
        rw [usize_wadd_small _ _ (by rw [hw1, h1]; omega), hw1]; rfl
      simp only [lift, bind_ok, WP.spec_ok]
      refine ⟨h31, ?_⟩
      rw [hw2, ← hlen]; omega

/-- `head_len`: the length of the code and message chunks, or `MessageTooLong` exactly when the
message length is not representable. -/
theorem head_len_spec (code : up_core.status.UStatusCode) (msg : Option (Slice U8)) :
    status.head_len code msg ⦃ r =>
      match r with
      | .Ok n => textValid (msg.map absBytes) = true ∧
          n.val = (codeChunk (absCode code) ++ textChunk (msg.map absBytes)).length
      | .Err e => e = .MessageTooLong ∧ textValid (msg.map absBytes) = false ⦄ := by
  unfold status.head_len
  simp only [up_core.status.UStatusCode.impl.raw_code, bind_ok]
  have hcode : (if (code.raw != 0#i32) = true then (do
        let i ← status.sign_extend_i32 code.raw
        let (_, size) ← varint.write_varint i
        ok (core.num.Usize.wrapping_add size 1#usize)) else ok 0#usize) ⦃ n =>
      n.val = (codeChunk (absCode code)).length ∧ n.val ≤ 11 ⦄ := by
    by_cases hraw : code.raw = 0#i32
    · have hc : absCode code = 0 := by rw [absCode_eq, hraw]; rfl
      simp [hraw, codeChunk, hc]
    · have hc : absI32 code.raw ≠ 0 := by
        intro h; apply hraw; apply IScalar.eq_of_val_eq
        have := i32_toInt code.raw; rw [h] at this; simp at this; simp [← this]
      have hne : (code.raw != 0#i32) = true := by simp [hraw]
      simp only [hne, ↓reduceIte]
      step with sign_extend_i32_spec as ⟨ext, _, hvar⟩
      step with write_varint_spec as ⟨arr, len, _, _, _, h10, hlen⟩
      have hw : (core.num.Usize.wrapping_add len 1#usize).val = len.val + 1 :=
        usize_wadd_small _ _ (by simp; omega)
      rw [hvar] at hlen
      rw [hw]
      refine ⟨?_, by omega⟩
      simp only [codeChunk, absCode_eq, hc, ↓reduceIte, List.length_cons, hlen]
  step with hcode as ⟨n, hn, hn11⟩
  cases msg with
  | none => simp [textValid, textChunk, hn]
  | some m =>
    simp only
    step with block_len_spec as ⟨o, ho⟩
    cases o with
    | none =>
      simp only at ho
      simp [textValid, absBytes_length]; exact ho
    | some size =>
      obtain ⟨h31, hs⟩ := ho
      have h10 := varint_length_le 10 m.length
      have hw : (core.num.Usize.wrapping_add n size).val = n.val + size.val :=
        usize_wadd_small _ _ (by omega)
      simp only [lift, bind_ok, WP.spec_ok, hw, Option.map_some, textValid, textChunk,
        absBytes_length, decide_eq_true_eq]
      refine ⟨h31, ?_⟩
      simp only [List.length_append, List.length_cons, absBytes_length, hn, hs]; omega

/-- `detail_len`: `total` plus the length of the detail chunk for a valid detail. Each refusal names
its cause: a length that is not representable, the reason the envelope does not decode, or a total
that no `usize` holds. -/
theorem detail_len_spec (detail : Slice U8) (index total : Usize) :
    status.detail_len detail index total ⦃ r =>
      match r with
      | .Ok n => detailValid (absBytes detail) = true ∧
          n.val = total.val + (detailChunk (absBytes detail)).length
      | .Err .OutputTooSmall => detailValid (absBytes detail) = true ∧
          Usize.max < total.val + (detailChunk (absBytes detail)).length
      | .Err .MessageTooLong => False
      | .Err (.DetailTooLong i) => i = index ∧ 2 ^ 31 ≤ detail.length
      | .Err (.InvalidDetail i e) => i = index ∧
          anyValidGD (absBytes detail) = .error (absErr e)
      | .Err .InvalidUtf8 => False ⦄ := by
  unfold status.detail_len
  step with block_len_spec as ⟨o, ho⟩
  cases o with
  | none => simpa using ho
  | some size =>
    obtain ⟨h31, hs⟩ := ho
    simp only
    step with check_any_spec as ⟨r, hr⟩
    have hlen : (detailChunk (absBytes detail)).length = size.val := by
      simp only [detailChunk, List.length_append, List.length_cons, absBytes_length, hs]; omega
    cases r with
    | Err e => simp only [WP.spec_ok]; exact ⟨trivial, by rw [← hr]; rfl⟩
    | Ok u =>
      have hv : detailValid (absBytes detail) = true := by
        simp [detailValid, ← hr, unitOut, succeeded, absBytes_length]; exact h31
      simp only [lift, bind_ok]
      have hadd := Usize.checked_add_bv_spec total size
      cases hc : Usize.checked_add total size with
      | none =>
        rw [hc] at hadd; simp only at hadd
        simp only [WP.spec_ok]
        exact ⟨hv, by rw [hlen]; scalar_tac⟩
      | some sum =>
        rw [hc] at hadd; simp only at hadd
        simp only [WP.spec_ok]
        exact ⟨hv, by rw [hlen]; scalar_tac⟩

/-! ## Writing -/

theorem write_detail_spec (detail out : Slice U8) (offset : Usize) :
    status.write_detail detail out offset ⦃ r =>
      Emit (decide (detail.length < 2 ^ 31)) out offset.val (detailChunk (absBytes detail)) r ⦄ := by
  unfold status.write_detail
  simpa [detailChunk, absBytes_length] using put_block_spec out offset 26#u8 detail

/-- `write_head` writes the code and message chunks at offset 0 exactly when the message length is
representable and they fit. -/
theorem write_head_spec (code : up_core.status.UStatusCode) (msg : Option (Slice U8))
    (out : Slice U8) :
    status.write_head code msg out ⦃ r =>
      Emit (textValid (msg.map absBytes)) out 0
        (codeChunk (absCode code) ++ textChunk (msg.map absBytes)) r ⦄ := by
  unfold status.write_head
  simp only [up_core.status.UStatusCode.impl.raw_code, bind_ok]
  by_cases hraw : code.raw = 0#i32
  · have hc : absCode code = 0 := by rw [absCode_eq, hraw]; rfl
    have hne : ¬ (code.raw != 0#i32) = true := by simp [hraw]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, codeChunk, hc, List.nil_append]
    cases msg with
    | none =>
      simp only [WP.spec_ok, Option.map_none, textValid, textChunk]
      exact emit_empty out 0#usize (by simp)
    | some m =>
      simp only
      step with put_block_spec as ⟨o, out1, he⟩
      cases o <;> simpa [textChunk, textValid, absBytes_length] using he
  · have hc' : absI32 code.raw ≠ 0 := by
      intro h; apply hraw; apply IScalar.eq_of_val_eq
      have := i32_toInt code.raw; rw [h] at this; simp at this; simp [← this]
    have hne : (code.raw != 0#i32) = true := by simp [hraw]
    simp only [hne, ↓reduceIte]
    step with put_byte_spec as ⟨o, out1, hr1⟩
    have e1 := emit_of_wrote hr1
    cases o with
    | none =>
      simp only [WP.spec_ok]
      have hcc : codeChunk (absCode code) ++ textChunk (msg.map absBytes) =
          [UInt8.ofNat 8] ++ (int32Bytes (absI32 code.raw) ++ textChunk (msg.map absBytes)) := by
        simp only [codeChunk, absCode_eq, hc', ↓reduceIte, List.cons_append]
        rfl
      rw [hcc]
      simpa using emit_stop (textValid (msg.map absBytes))
        (int32Bytes (absI32 code.raw) ++ textChunk (msg.map absBytes)) e1
    | some next =>
      have hnext : next.val ≤ out1.length := by
        obtain ⟨hl, h1⟩ := hr1
        simp only at hl h1
        by_cases hcf : 0 + 1 ≤ out.length
        · rw [ite_eq_left (by simpa using hcf)] at h1
          obtain ⟨⟨n, hn, hnv⟩, _⟩ := h1
          simp only [Option.some.injEq] at hn; subst hn; simp at hnv; omega
        · rw [ite_eq_right (by simpa using hcf)] at h1; cases h1
      step with sign_extend_i32_spec as ⟨ext, _, hvar⟩
      have hcc : codeChunk (absCode code) ++ textChunk (msg.map absBytes) =
          [UInt8.ofNat 8] ++ (varint 10 ext.val ++ textChunk (msg.map absBytes)) := by
        simp only [codeChunk, absCode_eq, hc', ↓reduceIte, hvar, List.cons_append]
        rfl
      rw [hcc]
      step with put_varint_spec out1 next ext hnext as ⟨o1, out2, hr2⟩
      have e2 := emit_of_wrote hr2
      cases o1 with
      | none =>
        simp only [WP.spec_ok]
        simpa using emit_seq e1 (emit_stop (textValid (msg.map absBytes))
          (textChunk (msg.map absBytes)) e2)
      | some stop =>
        cases msg with
        | none =>
          simp only [WP.spec_ok, Option.map_none, textValid, textChunk]
          simpa using emit_seq e1 e2
        | some m =>
          simp only
          step with put_block_spec as ⟨o2, out3, he3⟩
          have := emit_seq e1 (emit_seq e2 he3)
          cases o2 <;> simpa [textChunk, textValid, absBytes_length] using this

/-! ## The chunks are `Protobuf.status` -/

/-- The code and message chunks followed by the detail chunks are exactly `Protobuf.status`,
representable exactly when `Messages.writeStatusGD` is. -/
theorem status_chunks (c : Int32) (t : Option String) (ds : List Bytes) :
    writeStatusGD { code := c, message := t, details := ds } =
      if textValid (t.map (fun s => s.toUTF8.toList)) && ds.all detailValid then
        some (codeChunk c ++ textChunk (t.map (fun s => s.toUTF8.toList)) ++ ds.flatMap detailChunk)
      else none := by
  unfold writeStatusGD statusRepresentableGD
  have hdv : ds.all (fun d => succeeded (anyValidGD d) && decide (d.length < 2 ^ 31)) =
      ds.all detailValid := rfl
  cases t with
  | none =>
    simp only [Option.map_none, textValid, Option.all_none, Bool.true_and, hdv]
    by_cases hd : ds.all detailValid = true
    · simp only [hd, ↓reduceIte, status, codeChunk, textChunk, details_eq ds hd]
      simp
    · simp [hd]
  | some s =>
    have hsz : s.toUTF8.toList.length = s.toUTF8.size := by
      rw [byteArray_toList_eq_data, Array.length_toList]; rfl
    simp only [Option.map_some, textValid, Option.all_some, hdv, hsz]
    by_cases hl : s.toUTF8.size < 2 ^ 31
    · by_cases hd : ds.all detailValid = true
      · have hb := block_eq 18 s.toUTF8.toList (by rw [hsz]; exact hl)
        simp only [hl, decide_true, ↓reduceIte, hd, Bool.and_self, status, codeChunk, textChunk,
          details_eq ds hd, Option.map_some, Option.getD_some, hb]
        rfl
      · simp [hd]
    · simp only [hl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-! ## Extracted `measure_details`, `write_details`, and `encode_status` -/

theorem measure_details_loop_unfold (details : Slice (Slice U8)) (count total idx : Usize) :
    status.measure_details_loop
      Shared0SliceShared1SliceU8.Insts.Up_wire_protobuf_coreStatusDetailSlice
      details count total idx =
      (do let r ← status.measure_details_loop.body
            Shared0SliceShared1SliceU8.Insts.Up_wire_protobuf_coreStatusDetailSlice
            details count total idx
          match r with
          | ControlFlow.cont (tot, i) =>
            status.measure_details_loop
              Shared0SliceShared1SliceU8.Insts.Up_wire_protobuf_coreStatusDetailSlice
              details count tot i
          | ControlFlow.done x => ok x) := by
  rw [status.measure_details_loop, loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨tot, i⟩ | x <;> rfl

theorem measure_details_loop_spec (details : Slice (Slice U8)) (count : Usize)
    (hcnt : count.val = details.length) :
    ∀ (t : Nat) (idx total : Usize),
      count.val - idx.val = t → idx.val ≤ count.val →
      status.measure_details_loop
        Shared0SliceShared1SliceU8.Insts.Up_wire_protobuf_coreStatusDetailSlice
        details count total idx ⦃ r =>
          match r with
          | .Ok n => ((details.val.drop idx.val).map absBytes).all detailValid = true ∧
              n.val = total.val + (((details.val.drop idx.val).map absBytes).flatMap detailChunk).length
          | .Err e => e ≠ .MessageTooLong ∧
              (e = .OutputTooSmall → Usize.max <
                total.val + (((details.val.drop idx.val).map absBytes).flatMap detailChunk).length) ∧
              (e ≠ .OutputTooSmall → ((details.val.drop idx.val).map absBytes).all detailValid = false) ⦄ := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro idx total ht hle
  rw [measure_details_loop_unfold]
  unfold status.measure_details_loop.body
  by_cases hlt : idx < count
  · have hlt_cnt : idx.val < count.val := by scalar_tac
    have hltv : idx.val < details.val.length := by simp only [Slice.length] at hcnt; omega
    simp only [hlt, ↓reduceIte,
      Shared0SliceShared1SliceU8.Insts.Up_wire_protobuf_coreStatusDetailSlice,
      Shared0SliceShared1SliceU8.Insts.Up_wire_protobuf_coreStatusDetailSlice.detail_len_at,
      core.slice.Slice.get, core.slice.index.Usize.get, bind_ok, Slice.getElem?_Usize_eq]
    rw [List.getElem?_eq_getElem hltv]
    have hdrop : details.val.drop idx.val = details.val[idx.val]'hltv :: details.val.drop (idx.val + 1) :=
      List.drop_eq_getElem_cons hltv
    step with detail_len_spec (details.val[idx.val]'hltv) idx total as ⟨r, hr⟩
    cases r with
    | Ok sum =>
      obtain ⟨hv, hn⟩ := hr
      have hw : (core.num.Usize.wrapping_add idx 1#usize).val = idx.val + 1 :=
        usize_wadd _ _ (by have := slice_len_le_max details; have h1u : (1#usize).val = 1 := rfl; omega)
      simp only [lift, bind_ok]
      have hrec := ih (count.val - (idx.val + 1)) (by omega)
        (core.num.Usize.wrapping_add idx 1#usize) sum (by rw [hw]) (by rw [hw]; omega)
      rw [hw] at hrec
      apply WP.spec_mono hrec
      intro r hr
      rw [hdrop]
      cases r with
      | Ok n =>
        obtain ⟨h1, h2⟩ := hr
        refine ⟨by simp only [List.map_cons, List.all_cons, hv, Bool.true_and]; exact h1, ?_⟩
        rw [h2, hn]; simp only [List.map_cons, List.flatMap_cons, List.length_append]; omega
      | Err e =>
        obtain ⟨h1, h2, h3⟩ := hr
        refine ⟨h1, fun he => ?_, fun he => ?_⟩
        · have := h2 he
          simp only [List.map_cons, List.flatMap_cons, List.length_append]; omega
        · simp only [List.map_cons, List.all_cons, h3 he, Bool.and_false]
    | Err e =>
      rw [hdrop]
      cases e with
      | OutputTooSmall =>
        obtain ⟨_, hn⟩ := hr
        simp only [bind_ok, WP.spec_ok]
        refine ⟨by simp, fun _ => ?_, by simp⟩
        simp only [List.map_cons, List.flatMap_cons, List.length_append]; omega
      | MessageTooLong => exact absurd hr id
      | DetailTooLong i =>
        obtain ⟨_, h31⟩ := hr
        have : detailValid (absBytes (details.val[idx.val]'hltv)) = false := by
          simp [detailValid, absBytes_length]; intro _; exact h31
        simp only [bind_ok, WP.spec_ok]
        exact ⟨by simp, by simp, fun _ => by simp only [List.map_cons, List.all_cons, this, Bool.false_and]⟩
      | InvalidDetail i e =>
        obtain ⟨_, ha⟩ := hr
        have : detailValid (absBytes (details.val[idx.val]'hltv)) = false := by
          simp [detailValid, ha, succeeded]
        simp only [bind_ok, WP.spec_ok]
        exact ⟨by simp, by simp, fun _ => by simp only [List.map_cons, List.all_cons, this, Bool.false_and]⟩
      | InvalidUtf8 => exact absurd hr id
  · have hge : details.val.length ≤ idx.val := by
      have : count.val ≤ idx.val := by scalar_tac
      simp only [Slice.length] at hcnt; omega
    simp [hlt, List.drop_eq_nil_of_le hge]

theorem measure_details_spec (details : Slice (Slice U8)) (initial_total : Usize) :
    status.measure_details
      Shared0SliceShared1SliceU8.Insts.Up_wire_protobuf_coreStatusDetailSlice
      details (Slice.len details) initial_total ⦃ r =>
        match r with
        | .Ok n => (details.val.map absBytes).all detailValid = true ∧
            n.val = initial_total.val + ((details.val.map absBytes).flatMap detailChunk).length
        | .Err e => e ≠ .MessageTooLong ∧
            (e = .OutputTooSmall → Usize.max <
              initial_total.val + ((details.val.map absBytes).flatMap detailChunk).length) ∧
            (e ≠ .OutputTooSmall → (details.val.map absBytes).all detailValid = false) ⦄ := by
  unfold status.measure_details
  have h := measure_details_loop_spec details (Slice.len details) (by simp [Slice.len, Slice.length])
    details.length 0#usize initial_total (by simp [Slice.len, Slice.length]) (by simp)
  simpa using h

theorem write_details_loop_unfold (details : Slice (Slice U8)) (count : Usize)
    (out : Slice U8) (offset idx : Usize) :
    status.write_details_loop
      Shared0SliceShared1SliceU8.Insts.Up_wire_protobuf_coreStatusDetailSlice
      details count out offset idx =
      (do let r ← status.write_details_loop.body
            Shared0SliceShared1SliceU8.Insts.Up_wire_protobuf_coreStatusDetailSlice
            details count out offset idx
          match r with
          | ControlFlow.cont (o, off, i) =>
            status.write_details_loop
              Shared0SliceShared1SliceU8.Insts.Up_wire_protobuf_coreStatusDetailSlice
              details count o off i
          | ControlFlow.done x => ok x) := by
  rw [status.write_details_loop, loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨o, off, i⟩ | x <;> rfl

theorem write_details_loop_spec (details : Slice (Slice U8)) (count : Usize)
    (hcnt : count.val = details.length) :
    ∀ (t : Nat) (idx : Usize) (out : Slice U8) (offset : Usize),
      count.val - idx.val = t → idx.val ≤ count.val →
      ((details.val.drop idx.val).map absBytes).all detailValid = true →
      offset.val + (((details.val.drop idx.val).map absBytes).flatMap detailChunk).length ≤ out.length →
      status.write_details_loop
        Shared0SliceShared1SliceU8.Insts.Up_wire_protobuf_coreStatusDetailSlice
        details count out offset idx ⦃ r =>
          Emit true out offset.val (((details.val.drop idx.val).map absBytes).flatMap detailChunk) r ∧
          r.1 ≠ none ⦄ := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro idx out offset ht hle hv hfit
  rw [write_details_loop_unfold]
  unfold status.write_details_loop.body
  by_cases hlt : idx < count
  · have hlt_cnt : idx.val < count.val := by scalar_tac
    have hltv : idx.val < details.val.length := by simp only [Slice.length] at hcnt; omega
    have hdrop : details.val.drop idx.val = details.val[idx.val]'hltv :: details.val.drop (idx.val + 1) :=
      List.drop_eq_getElem_cons hltv
    rw [hdrop] at hv hfit ⊢
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hv
    simp only [List.map_cons, List.flatMap_cons, List.length_append] at hfit
    simp only [hlt, ↓reduceIte,
      Shared0SliceShared1SliceU8.Insts.Up_wire_protobuf_coreStatusDetailSlice,
      Shared0SliceShared1SliceU8.Insts.Up_wire_protobuf_coreStatusDetailSlice.write_detail_at,
      core.slice.Slice.get, core.slice.index.Usize.get, bind_ok, Slice.getElem?_Usize_eq]
    rw [List.getElem?_eq_getElem hltv]
    simp only
    obtain ⟨⟨o, out1⟩, hwd, he⟩ :=
      ok_of_spec (write_detail_spec (details.val[idx.val]'hltv) out offset)
    rw [hwd]
    simp only [bind_ok]
    have hd : decide ((details.val[idx.val]'hltv).length < 2 ^ 31) = true := by
      have := hv.1; simp only [detailValid, Bool.and_eq_true, absBytes_length] at this; exact this.2
    rw [hd] at he
    have he' := he
    obtain ⟨hl, hc⟩ := he'
    rw [ite_eq_left ⟨rfl, by omega⟩] at hc
    obtain ⟨⟨n, hn, hnv⟩, _⟩ := hc
    simp only at hn hl
    subst hn
    have hw : (core.num.Usize.wrapping_add idx 1#usize).val = idx.val + 1 :=
      usize_wadd _ _ (by have := slice_len_le_max details; have h1u : (1#usize).val = 1 := rfl; omega)
    simp only [lift, bind_ok]
    have hrec := ih (count.val - (idx.val + 1)) (by omega)
      (core.num.Usize.wrapping_add idx 1#usize) out1 n (by rw [hw]) (by rw [hw]; omega)
      (by rw [hw]; exact hv.2) (by rw [hw]; omega)
    rw [hw] at hrec
    simp only [uncurry_apply_pair, bind_ok]
    exact WP.spec_mono hrec fun r ⟨hr, hne⟩ =>
      ⟨by simpa only [List.map_cons, List.flatMap_cons, Bool.and_self] using emit_seq he hr, hne⟩
  · have hge : details.val.length ≤ idx.val := by
      have : count.val ≤ idx.val := by scalar_tac
      simp only [Slice.length] at hcnt; omega
    simp only [hlt, ↓reduceIte, bind_ok, WP.spec_ok, List.drop_eq_nil_of_le hge, List.map_nil,
      List.flatMap_nil]
    rw [List.drop_eq_nil_of_le hge] at hfit
    exact ⟨emit_empty out offset (by simpa using hfit), by simp⟩

theorem write_details_spec (details : Slice (Slice U8)) (out : Slice U8) (offset : Usize)
    (hv : (details.val.map absBytes).all detailValid = true)
    (hfit : offset.val + ((details.val.map absBytes).flatMap detailChunk).length ≤ out.length) :
    status.write_details
      Shared0SliceShared1SliceU8.Insts.Up_wire_protobuf_coreStatusDetailSlice
      details (Slice.len details) out offset ⦃ r =>
        Emit true out offset.val ((details.val.map absBytes).flatMap detailChunk) r ∧ r.1 ≠ none ⦄ := by
  unfold status.write_details
  have h := write_details_loop_spec details (Slice.len details) (by simp [Slice.len, Slice.length])
    details.length 0#usize out offset (by simp [Slice.len, Slice.length]) (by simp)
    (by simpa using hv) (by simpa using hfit)
  simpa using h

/-- The status that `encode_status` receives. -/
def specStatus (code : up_core.status.UStatusCode) (t : Option String) (ds : List (Slice U8)) :
    UStatus :=
  { code := absCode code, message := t, details := ds.map absBytes }

/-- An atomic encoder outcome. Success writes the specification's encoding at the start of `out` and
keeps every other byte. Every refusal returns `out` unchanged. `OutputTooSmall` means that any
encoding is longer than `out`; any other refusal means that there is no encoding. -/
def AtomicOut (s : UStatus) (out : Slice U8) :
    core.result.Result Usize message.EncodeError × Slice U8 → Prop
  | (.Ok n, out') => ∃ bs, writeStatusGD s = some bs ∧ writeStatus? s = some bs ∧
      n.val = bs.length ∧ out'.length = out.length ∧ Splice out out' 0 bs
  | (.Err e, out') => out' = out ∧
      (e = .OutputTooSmall → ∀ bs, writeStatusGD s = some bs → out.length < bs.length) ∧
      (e ≠ .OutputTooSmall → writeStatusGD s = none)

private theorem encode_status_body_spec (code : up_core.status.UStatusCode)
    (text : Option (Slice U8)) (t : Option String)
    (ht : text.map absBytes = t.map (fun s => s.toUTF8.toList))
    (details : Slice (Slice U8)) (out : Slice U8) :
    (do let r ← status.head_len code text
        match r with
        | core.result.Result.Ok len =>
          let r1 ← status.measure_details
            Shared0SliceShared1SliceU8.Insts.Up_wire_protobuf_coreStatusDetailSlice
            details (Slice.len details) len
          match r1 with
          | core.result.Result.Ok len1 =>
            if len1 > Slice.len out then ok (core.result.Result.Err message.EncodeError.OutputTooSmall, out)
            else
              let (o1, out1) ← status.write_head code text out
              match o1 with
              | none => ok (core.result.Result.Err message.EncodeError.OutputTooSmall, out1)
              | some offset =>
                let (o2, out2) ← status.write_details
                  Shared0SliceShared1SliceU8.Insts.Up_wire_protobuf_coreStatusDetailSlice
                  details (Slice.len details) out1 offset
                match o2 with
                | none => ok (core.result.Result.Err message.EncodeError.OutputTooSmall, out2)
                | some written => ok (core.result.Result.Ok written, out2)
          | core.result.Result.Err _ => ok (r1, out)
        | core.result.Result.Err _ => ok (r, out))
      ⦃ r => AtomicOut (specStatus code t details.val) out r ⦄ := by
  have hspec := status_chunks (absCode code) t (details.val.map absBytes)
  rw [← ht] at hspec
  have hmax := slice_len_le_max out
  step with head_len_spec as ⟨r, hr⟩
  cases r with
  | Err e =>
    obtain ⟨rfl, hv⟩ := hr
    simp only [WP.spec_ok, AtomicOut, specStatus]
    refine ⟨trivial, by simp, fun _ => ?_⟩
    rw [hspec]; simp [hv]
  | Ok head =>
    obtain ⟨hv, hhead⟩ := hr
    simp only
    step with measure_details_spec details head as ⟨r1, hr1⟩
    cases r1 with
    | Err e =>
      obtain ⟨_, h2, h3⟩ := hr1
      simp only [WP.spec_ok, AtomicOut, specStatus]
      refine ⟨trivial, fun he bs hbs => ?_, fun he => ?_⟩
      · have hbig := h2 he
        rw [hspec] at hbs
        split at hbs
        · simp only [Option.some.injEq] at hbs
          rw [← hbs, List.length_append, ← hhead]; omega
        · cases hbs
      · rw [hspec, h3 he]; simp
    | Ok total =>
      obtain ⟨hd, htotal⟩ := hr1
      have hsome : writeStatusGD (specStatus code t details.val) =
          some (codeChunk (absCode code) ++ textChunk (text.map absBytes) ++
            (details.val.map absBytes).flatMap detailChunk) := by
        unfold specStatus; rw [hspec, hv, hd]; rfl
      have hlen : (codeChunk (absCode code) ++ textChunk (text.map absBytes) ++
          (details.val.map absBytes).flatMap detailChunk).length = total.val := by
        rw [List.length_append, ← hhead, htotal]
      simp only
      by_cases hfit : total.val ≤ out.length
      · have hng : ¬ total > Slice.len out := by scalar_tac
        simp only [hng, ↓reduceIte]
        obtain ⟨⟨o, out1⟩, hwh, he⟩ := ok_of_spec (write_head_spec code text out)
        rw [hwh]; simp only [bind_ok, uncurry_apply_pair]
        rw [hv] at he
        have he' := he
        obtain ⟨hl, hc⟩ := he'
        rw [ite_eq_left ⟨rfl, by omega⟩] at hc
        obtain ⟨⟨n, hn, hnv⟩, _⟩ := hc
        simp only at hn hl
        subst hn
        simp only
        obtain ⟨⟨o1, out2⟩, hwd, he2, hne⟩ := ok_of_spec (write_details_spec details out1 n hd (by omega))
        rw [hwd]; simp only [bind_ok, uncurry_apply_pair]
        cases o1 with
        | none => exact absurd rfl hne
        | some m =>
          obtain ⟨hl2, hc2⟩ := emit_seq he he2
          rw [ite_eq_left ⟨rfl, by rw [Nat.zero_add, hlen]; exact hfit⟩] at hc2
          obtain ⟨⟨m', hm, hmv⟩, hs⟩ := hc2
          simp only [Option.some.injEq] at hm
          subst hm
          simp only [WP.spec_ok, AtomicOut]
          exact ⟨_, hsome, writeStatusGD_frozen hsome, by simpa using hmv, hl2, hs⟩
      · have hg : total > Slice.len out := by scalar_tac
        simp only [hg, ↓reduceIte, WP.spec_ok, AtomicOut]
        refine ⟨trivial, fun _ bs hbs => ?_, by simp⟩
        rw [hsome] at hbs
        simp only [Option.some.injEq] at hbs
        rw [← hbs, hlen]; omega

@[step]
theorem str_as_bytes_spec (s : Str) : core.str.Str.impl.as_bytes s ⦃ b => b = (s : Slice U8) ⦄ := by
  show WP.spec (ok (s : Slice U8)) (fun b => b = (s : Slice U8))
  rw [WP.spec_ok]

/-- The extracted Rust `status.encode_status` is atomic and matches `writeStatusGD` / `writeStatus?`. -/
theorem encode_status_spec (value : up_core.status.UStatus) (t : Option String)
    (ht : value.developer_message.map absBytes = t.map (fun s => s.toUTF8.toList))
    (out : Slice U8) :
    status.encode_status value out ⦃ r =>
      AtomicOut (specStatus value.status_code t value.detail_payloads.val) out r ⦄ := by
  unfold status.encode_status
  simp only [up_core.status.UStatus.impl.code, up_core.status.UStatus.impl.message,
    up_core.status.UStatus.impl.details, bind_ok]
  cases hm : value.developer_message with
  | none =>
    rw [hm] at ht
    exact encode_status_body_spec value.status_code none t ht value.detail_payloads out
  | some s =>
    rw [hm] at ht
    step with str_as_bytes_spec s as ⟨s1, hs1⟩
    rw [hs1]
    exact encode_status_body_spec value.status_code (some s) t ht value.detail_payloads out

end UpWireProtobufCore

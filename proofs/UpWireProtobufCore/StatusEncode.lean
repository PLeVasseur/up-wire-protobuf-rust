-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.StatusView
import UpWireProtobufCore.Writer

/-!
# Atomic `UStatus` encoding

`head_len` and `detail_len` measure and validate. `write_head` and `write_detail` write exactly the
measured chunks. `status_chunks` states that those chunks in order are `Proto.status`, representable
exactly when `Messages.writeStatusGD` (the pinned `Proto.writeStatus?` with GD-1 envelopes) is.

Aeneas cannot extract the Rust `encode_status`, a loop over `&[&[u8]]`. `encodeStatus` below is a hand
transcription of it over the extracted steps, and `encodeStatus_atomic` proves for that
transcription that every refusal leaves the output unchanged and that a success is the
specification's encoding.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Basics UPProtocol.Basics.Proto
open UpWireProtobufCore.Messages

namespace UpWireProtobufCore

set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.style.multiGoal false

/-- A detail is a valid `GD-1` envelope with a representable length. -/
def detailValid (d : Bytes) : Bool := succeeded (anyValidGD d) && decide (d.length < 2 ^ 31)

/-- The bytes written for one detail. -/
def detailChunk (d : Bytes) : Bytes := UInt8.ofNat 26 :: varint 10 d.length ++ d

/-- The code field of `Proto.status`: elided when zero. -/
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

/-- The sign-extended code is the varint value of `int32Bytes`, and it is zero exactly for a
zero code. -/
theorem code_varint (c : I32) :
    ((IScalar.hcast .U64 (IScalar.cast .I64 c)).val = 0 ↔ absI32 c = 0) ∧
      varint 10 (IScalar.hcast .U64 (IScalar.cast .I64 c)).val = int32Bytes (absI32 c) := by
  have hb : -2^31 ≤ c.val ∧ c.val < 2^31 := by scalar_tac
  have hval : (IScalar.hcast .U64 (IScalar.cast .I64 c)).val =
      (if 0 ≤ (absI32 c).toInt then (absI32 c).toInt.toNat
       else (2^64 + (absI32 c).toInt).toNat) := by
    rw [IScalar.hcast_val_eq, IScalar.val_mod_pow_greater_numBits _ _ (by simp), i32_toInt]
    simp only [UScalarTy.numBits]
    split <;> omega
  refine ⟨?_, by rw [hval]; rfl⟩
  rw [hval]
  have ht := i32_toInt c
  constructor
  · intro h
    have : (absI32 c).toInt = 0 := by split at h <;> omega
    exact Int32.toInt_inj.mp (by simpa using this)
  · intro h
    have : (absI32 c).toInt = 0 := by rw [h]; rfl
    simp [this]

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

theorem absCode_eq (c : up_core.status.UStatusCode) : absCode c = absI32 c.raw := rfl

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
  by_cases hbig : src.length ≥ 2 ^ 31
  · have h' : Slice.len src ≥ 2147483648#usize := by scalar_tac
    simp only [h', ↓reduceIte, WP.spec_ok]; exact hbig
  · have h' : ¬ Slice.len src ≥ 2147483648#usize := by scalar_tac
    have h31 : src.length < 2 ^ 31 := by omega
    simp only [h', ↓reduceIte, lift, bind_ok]
    have hcast : (UScalar.cast .U64 (Slice.len src)).val = src.length := by
      rw [UScalar.cast_val_eq]; simp only [Slice.len, Slice.length] at *
      simp only [Usize.ofNatCore_val_eq, UScalarTy.numBits] at *
      apply Nat.mod_eq_of_lt; simp; omega
    step with write_varint_spec as ⟨arr, len, _, _, _, h10, hlen⟩
    rw [hcast] at hlen
    have hl : (Slice.len src).val = src.length := by simp [Slice.len, Slice.length]
    have hw1 : (core.num.Usize.wrapping_add (Slice.len src) len).val = src.length + len.val := by
      rw [usize_wadd_small _ _ (by rw [hl]; omega), hl]
    have hw2 : (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add (Slice.len src) len)
        1#usize).val = src.length + len.val + 1 := by
      have h1 : (1#usize : Usize).val = 1 := rfl
      rw [usize_wadd_small _ _ (by rw [hw1, h1]; omega), hw1]; rfl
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
  obtain ⟨hz, hvar⟩ := code_varint code.raw
  have hcode : (if (code.raw != 0#i32) = true then (do
        let i ← lift (IScalar.cast .I64 code.raw)
        let i1 ← lift (IScalar.hcast .U64 i)
        let (_, size) ← varint.write_varint i1
        ok (core.num.Usize.wrapping_add size 1#usize)) else ok 0#usize) ⦃ n =>
      n.val = (codeChunk (absCode code)).length ∧ n.val ≤ 11 ⦄ := by
    by_cases hraw : code.raw = 0#i32
    · have hc : absCode code = 0 := by rw [absCode_eq, hraw]; rfl
      simp [hraw, codeChunk, hc]
    · have hc : absI32 code.raw ≠ 0 := by
        intro h; apply hraw; apply IScalar.eq_of_val_eq
        have := i32_toInt code.raw; rw [h] at this; simp at this; simp [← this]
      have hne : (code.raw != 0#i32) = true := by simp [hraw]
      simp only [hne, ↓reduceIte, lift, bind_ok]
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
          anyValidGD (absBytes detail) = .error (absErr e) ⦄ := by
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
  obtain ⟨hz, hvar⟩ := code_varint code.raw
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
    have hcc : codeChunk (absCode code) =
        [UInt8.ofNat 8] ++ varint 10 (IScalar.hcast .U64 (IScalar.cast .I64 code.raw)).val := by
      simp only [codeChunk, absCode_eq, hc', ↓reduceIte, hvar]; rfl
    simp only [hne, ↓reduceIte, hcc, List.append_assoc]
    step with put_byte_spec as ⟨o, out1, hr1⟩
    have e1 := emit_of_wrote hr1
    cases o with
    | none =>
      simp only [WP.spec_ok]
      simpa using emit_stop (textValid (msg.map absBytes))
        (varint 10 (IScalar.hcast .U64 (IScalar.cast .I64 code.raw)).val ++
          textChunk (msg.map absBytes)) e1
    | some next =>
      simp only [lift, bind_ok]
      have hnext : next.val ≤ out1.length := by
        obtain ⟨hl, h1⟩ := hr1
        simp only at hl h1
        by_cases hcf : 0 + 1 ≤ out.length
        · rw [ite_eq_left (by simpa using hcf)] at h1
          obtain ⟨⟨n, hn, hnv⟩, _⟩ := h1
          simp only [Option.some.injEq] at hn; subst hn; simp at hnv; omega
        · rw [ite_eq_right (by simpa using hcf)] at h1; cases h1
      step with put_varint_spec out1 next _ hnext as ⟨o1, out2, hr2⟩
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

/-! ## The chunks are `Proto.status` -/

/-- The code and message chunks followed by the detail chunks are exactly `Proto.status`,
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

/-! ## The composition -/

/-- The first loop of `encode_status`: validate and measure every detail. -/
def measureDetails : List (Slice U8) → Usize → Usize →
    Result (core.result.Result Usize message.EncodeError)
  | [], _, total => ok (.Ok total)
  | d :: ds, index, total => do
    let r ← status.detail_len d index total
    match r with
    | .Ok sum => measureDetails ds (core.num.Usize.wrapping_add index 1#usize) sum
    | .Err e => ok (.Err e)

/-- The second loop of `encode_status`: write every detail. -/
def writeDetails : List (Slice U8) → Slice U8 → Usize → Result (Option Usize × Slice U8)
  | [], out, offset => ok (some offset, out)
  | d :: ds, out, offset => do
    let (o, out1) ← status.write_detail d out offset
    match o with
    | some next => writeDetails ds out1 next
    | none => ok (none, out1)

/-- A hand transcription of the Rust `encode_status` (`cfg(not(charon))`) over the extracted steps. -/
def encodeStatus (code : up_core.status.UStatusCode) (text : Option (Slice U8))
    (details : List (Slice U8)) (out : Slice U8) :
    Result (core.result.Result Usize message.EncodeError × Slice U8) := do
  let r ← status.head_len code text
  match r with
  | .Err e => ok (.Err e, out)
  | .Ok head => do
    let r1 ← measureDetails details 0#usize head
    match r1 with
    | .Err e => ok (.Err e, out)
    | .Ok total =>
      if total > Slice.len out then ok (.Err .OutputTooSmall, out)
      else do
        let (o, out1) ← status.write_head code text out
        match o with
        | none => ok (.Err .OutputTooSmall, out1)
        | some offset => do
          let (o1, out2) ← writeDetails details out1 offset
          match o1 with
          | none => ok (.Err .OutputTooSmall, out2)
          | some n => ok (.Ok n, out2)

theorem measureDetails_spec : ∀ (ds : List (Slice U8)) (index total : Usize),
    measureDetails ds index total ⦃ r =>
      match r with
      | .Ok n => (ds.map absBytes).all detailValid = true ∧
          n.val = total.val + ((ds.map absBytes).flatMap detailChunk).length
      | .Err e => e ≠ .MessageTooLong ∧
          (e = .OutputTooSmall → Usize.max <
            total.val + ((ds.map absBytes).flatMap detailChunk).length) ∧
          (e ≠ .OutputTooSmall → (ds.map absBytes).all detailValid = false) ⦄
  | [], _, _ => by simp [measureDetails]
  | d :: ds, index, total => by
    unfold measureDetails
    step with detail_len_spec as ⟨r, hr⟩
    cases r with
    | Ok sum =>
      obtain ⟨hv, hn⟩ := hr
      simp only
      apply WP.spec_mono (measureDetails_spec ds _ sum)
      intro r hr
      cases r with
      | Ok n =>
        obtain ⟨h1, h2⟩ := hr
        refine ⟨by simpa [hv] using h1, ?_⟩
        rw [h2, hn]; simp only [List.map_cons, List.flatMap_cons, List.length_append]; omega
      | Err e =>
        obtain ⟨h1, h2, h3⟩ := hr
        refine ⟨h1, fun he => ?_, fun he => ?_⟩
        · have := h2 he
          simp only [List.map_cons, List.flatMap_cons, List.length_append]; omega
        · simp only [List.map_cons, List.all_cons, h3 he, Bool.and_false]
    | Err e =>
      cases e with
      | OutputTooSmall =>
        obtain ⟨hv, hn⟩ := hr
        simp only [WP.spec_ok]
        refine ⟨by simp, fun _ => ?_, by simp⟩
        simp only [List.map_cons, List.flatMap_cons, List.length_append]; omega
      | MessageTooLong => exact absurd hr id
      | DetailTooLong i =>
        obtain ⟨_, h31⟩ := hr
        have : detailValid (absBytes d) = false := by
          simp [detailValid, absBytes_length]; intro _; exact h31
        simp [this]
      | InvalidDetail i e =>
        obtain ⟨_, ha⟩ := hr
        have : detailValid (absBytes d) = false := by simp [detailValid, ha, succeeded]
        simp [this]

theorem writeDetails_spec : ∀ (ds : List (Slice U8)) (out : Slice U8) (offset : Usize),
    (ds.map absBytes).all detailValid = true →
    offset.val + ((ds.map absBytes).flatMap detailChunk).length ≤ out.length →
    writeDetails ds out offset ⦃ r =>
      Emit true out offset.val ((ds.map absBytes).flatMap detailChunk) r ∧ r.1 ≠ none ⦄
  | [], out, offset, _, hfit => by
    simp only [writeDetails, WP.spec_ok, List.map_nil, List.flatMap_nil]
    exact ⟨emit_empty out offset (by simpa using hfit), by simp⟩
  | d :: ds, out, offset, hv, hfit => by
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hv
    simp only [List.map_cons, List.flatMap_cons, List.length_append] at hfit
    unfold writeDetails
    step with write_detail_spec as ⟨o, out1, he⟩
    have hd : decide (d.length < 2 ^ 31) = true := by
      have := hv.1; simp only [detailValid, Bool.and_eq_true, absBytes_length] at this; exact this.2
    rw [hd] at he
    have he' := he
    obtain ⟨hl, hc⟩ := he'
    rw [ite_eq_left ⟨rfl, by omega⟩] at hc
    obtain ⟨⟨n, hn, hnv⟩, _⟩ := hc
    simp only at hn hl
    subst hn
    simp only
    apply WP.spec_mono (writeDetails_spec ds out1 n hv.2 (by omega))
    intro r ⟨hr, hne⟩
    exact ⟨by simpa using emit_seq he hr, hne⟩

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

/-- `encode_status` is atomic. `text` is the UTF-8 encoding of the message `t`, which Rust's `&str`
guarantees. -/
theorem encodeStatus_atomic (code : up_core.status.UStatusCode) (text : Option (Slice U8))
    (t : Option String) (ht : text.map absBytes = t.map (fun s => s.toUTF8.toList))
    (ds : List (Slice U8)) (out : Slice U8) :
    encodeStatus code text ds out ⦃ r => AtomicOut (specStatus code t ds) out r ⦄ := by
  have hspec := status_chunks (absCode code) t (ds.map absBytes)
  rw [← ht] at hspec
  have hmax := slice_len_le_max out
  unfold encodeStatus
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
    step with measureDetails_spec as ⟨r1, hr1⟩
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
      have hsome : writeStatusGD (specStatus code t ds) =
          some (codeChunk (absCode code) ++ textChunk (text.map absBytes) ++
            (ds.map absBytes).flatMap detailChunk) := by
        unfold specStatus; rw [hspec, hv, hd]; rfl
      have hlen : (codeChunk (absCode code) ++ textChunk (text.map absBytes) ++
          (ds.map absBytes).flatMap detailChunk).length = total.val := by
        rw [List.length_append, ← hhead, htotal]
      simp only
      by_cases hfit : total.val ≤ out.length
      · have hng : ¬ total > Slice.len out := by scalar_tac
        simp only [hng, ↓reduceIte]
        step with write_head_spec as ⟨o, out1, he⟩
        rw [hv] at he
        have he' := he
        obtain ⟨hl, hc⟩ := he'
        rw [ite_eq_left ⟨rfl, by omega⟩] at hc
        obtain ⟨⟨n, hn, hnv⟩, _⟩ := hc
        simp only at hn hl
        subst hn
        simp only
        step with writeDetails_spec ds out1 n hd (by omega) as ⟨o1, out2, he2, hne⟩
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

end UpWireProtobufCore

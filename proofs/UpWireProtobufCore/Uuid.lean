-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Message
import UpWireProtobufCore.UpCore
import UpWireProtobufCore.UuidSpec

/-!
# `UUID` protobuf codec (`uuid.rs`)

`uuid_message` holds `Proto.uuid` (0, 9 or 18 bytes, zero tail); `UuidEncode` covers the writer. `decode_uuid` is `GD1.uuid?`,
the pinned `Proto.uuid?` with GD-1 skipping; `uuidRes` reads its result as a GD-1 outcome.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Basics UPProtocol.Wires
open UPProtocol.Wires.Protobuf (little takeWord readVar keyValid)

namespace UpWireProtobufCore

/-- Rust bytes as spec bytes, element by element. -/
abbrev toByte (x : U8) : UInt8 := UInt8.ofNat x.val

theorem toByte_inj : ∀ (l1 l2 : List U8), l1.map toByte = l2.map toByte → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: l1, y :: l2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hx : x = y := by
      apply UScalar.eq_of_val_eq
      have := congrArg UInt8.toNat h.1
      have hx := x.hBounds; have hy := y.hBounds
      simp at this hx hy
      omega
    rw [hx, toByte_inj l1 l2 h.2]

theorem u64_from_le_to_le (v : U64) :
    core.num.U64.from_le_bytes (core.num.U64.to_le_bytes v) = v := by
  apply UScalar.eq_of_val_eq
  have hval : (core.num.U64.to_le_bytes v).val.map U8.bv = v.bv.toLEBytes := by
    simp only [core.num.U64.to_le_bytes, Array.from_val, List.map_map]
    exact u8_bv_mk _
  have key : (BitVec.fromLEBytes v.bv.toLEBytes).toNat = v.bv.toNat := by
    rw [BitVec.fromLEBytes_toLEBytes (by decide)]; simp
  simp only [core.num.U64.from_le_bytes, UScalar.val, BitVec.toNat_cast]
  rw [fromLE_toNat_congr hval, key]

/-- The low-order-first value of eight bytes (`takeWord 8`). -/
def leValue (xs : List UInt8) : Nat := xs.foldr (fun x n => x.toNat + 256 * n) 0

/-- `from_le_bytes` of an array is the `takeWord 8` value of its bytes. -/
theorem u64_from_le_value (w : Array U8 8#usize) :
    (core.num.U64.from_le_bytes w).val = leValue (w.val.map toByte) := by
  have hlen : (w.val.map toByte).length = 8 := by simp
  have hlt := foldr_lt (w.val.map toByte)
  rw [hlen] at hlt
  set n := leValue (w.val.map toByte) with hn
  let v : U64 := ⟨BitVec.ofNat 64 n⟩
  have hv : v.val = n := by
    show (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by rw [hn]; unfold leValue; simpa using hlt)
  have hb : (core.num.U64.to_le_bytes v).val.map toByte = w.val.map toByte := by
    have := little_foldr (w.val.map toByte)
    rw [hlen] at this
    rw [u64_to_le_bytes_little, hv]; exact this
  have hw : core.num.U64.to_le_bytes v = w := (Array.eq_iff _ _).mpr (toByte_inj _ _ hb)
  rw [← hw, u64_from_le_to_le, hv]

theorem list9 {α : Type} (l : List α) (h : l.length = 9) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8, l = [x0, x1, x2, x3, x4, x5, x6, x7, x8] := by
  rcases l with _ | ⟨x0, l⟩
  · simp at h
  · obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, rfl⟩ := list8 l (by simpa using h)
    exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, rfl⟩

/-- `fixed64_field`: the key byte, then `little 8` of the word (`Proto.word` when nonzero). -/
theorem fixed64_field_spec (key : U8) (word : U64) :
    uuid.fixed64_field key word ⦃ a => a.val.map toByte = toByte key :: little 8 word.val ⦄ := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, hx⟩ := list8 (core.num.U64.to_le_bytes word).val (by simp)
  have hl := u64_to_le_bytes_little word
  rw [hx] at hl
  simp [uuid.fixed64_field, lift, Array.index_usize, hx]
  simpa using hl

theorem msb_key_eq : uuid.MSB_KEY = 9#u8 := by unfold uuid.MSB_KEY; rfl
theorem lsb_key_eq : uuid.LSB_KEY = 17#u8 := by unfold uuid.LSB_KEY; rfl

theorem u64_eq_zero_iff (x : U64) : x = 0#u64 ↔ x.val = 0 := by
  constructor
  · intro h; subst h; rfl
  · intro h; apply UScalar.eq_of_val_eq; simpa using h

/-- `Protobuf.word` of a nonzero word is the 9-byte field. -/
theorem word_nonzero (tag : UInt8) (w : Fin (2 ^ 64)) (h : w.val ≠ 0) :
    Protobuf.word tag w = tag :: little 8 w.val := by simp [Protobuf.word, h]

theorem word_zero (tag : UInt8) (w : Fin (2 ^ 64)) (h : w.val = 0) : Protobuf.word tag w = [] := by
  simp [Protobuf.word, h]

/-- `uuid_message` holds `Protobuf.uuid`: 0, 9 or 18 bytes, then a zero tail. -/
theorem uuid_message_spec (id : up_core.uuid.UUID) :
    uuid.uuid_message id ⦃ r =>
      (r.1.val.take r.2.val).map toByte = Protobuf.uuid (absUuid id) ∧
      (∀ x ∈ r.1.val.drop r.2.val, x.val = 0) ∧
      (r.2.val = 0 ∨ r.2.val = 9 ∨ r.2.val = 18) ∧ r.2.val = (Protobuf.uuid (absUuid id)).length ⦄ := by
  unfold uuid.uuid_message
  obtain ⟨mw, hmw, hm1, hm2⟩ := ok_of_spec (msb_spec id)
  obtain ⟨lw, hlw, hl1, hl2⟩ := ok_of_spec (lsb_spec id)
  obtain ⟨m, hm, hmv⟩ := ok_of_spec (fixed64_field_spec uuid.MSB_KEY mw)
  obtain ⟨l, hl, hlv⟩ := ok_of_spec (fixed64_field_spec uuid.LSB_KEY lw)
  rw [msb_key_eq] at hmv hm; rw [lsb_key_eq] at hlv hl
  rw [msb_key_eq, lsb_key_eq]
  simp only [hmw, hlw, hm, hl, bind_ok]
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, ha⟩ := list9 m.val (by simp)
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, hb⟩ := list9 l.val (by simp)
  rw [ha] at hmv; rw [hb] at hlv
  have hlit := little_length 8
  simp only [Protobuf.uuid]
  by_cases hz : mw = 0#u64
  · have hz' : (absUuid id).msb.val = 0 := by rw [← hm2, (u64_eq_zero_iff mw).mp hz]
    rw [word_zero _ _ hz']
    simp only [hz, ↓reduceIte]
    by_cases hz2 : lw = 0#u64
    · have hz2' : (absUuid id).lsb.val = 0 := by rw [← hl2, (u64_eq_zero_iff lw).mp hz2]
      rw [word_zero _ _ hz2']
      simp [hz2]
    · have hz2' : (absUuid id).lsb.val ≠ 0 := by rw [← hl2]; exact fun h => hz2 ((u64_eq_zero_iff lw).mpr h)
      rw [word_nonzero _ _ hz2', ← hl2]
      simp only [hz2, ↓reduceIte, Array.index_usize, hb, Array.getElem?_Usize_eq]
      simp_all
  · have hz' : (absUuid id).msb.val ≠ 0 := by rw [← hm2]; exact fun h => hz ((u64_eq_zero_iff mw).mpr h)
    rw [word_nonzero _ _ hz', ← hm2]
    simp only [hz, ↓reduceIte]
    by_cases hz2 : lw = 0#u64
    · have hz2' : (absUuid id).lsb.val = 0 := by rw [← hl2, (u64_eq_zero_iff lw).mp hz2]
      rw [word_zero _ _ hz2']
      simp only [hz2, ↓reduceIte, Array.index_usize, ha, Array.getElem?_Usize_eq]
      simp_all
    · have hz2' : (absUuid id).lsb.val ≠ 0 := by rw [← hl2]; exact fun h => hz2 ((u64_eq_zero_iff lw).mpr h)
      rw [word_nonzero _ _ hz2', ← hl2]
      simp only [hz2, ↓reduceIte, Array.index_usize, ha, hb, Array.getElem?_Usize_eq]
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at hmv hlv
      subst hm1 hl1
      rw [← hmv.2, ← hlv.2]
      simp [hmv.1, hlv.1]

/-- `read_word`: on wire type 1, `takeWord 8` of the body at `start` (`Proto.readWords`). -/
theorem read_word_spec (wt : U8) (bs : Slice U8) (start : Usize) (hs : start.val ≤ bs.length) :
    uuid.read_word wt bs start ⦃ o =>
      o.map (fun w => (w.val, (absBytes bs).drop (start.val + 8))) =
        (if wt.val = 1 then takeWord 8 ((absBytes bs).drop start.val) else none) ∧
      ∀ w ∈ o, start.val + 8 ≤ bs.length ⦄ := by
  unfold uuid.read_word
  by_cases hw : wt = 1#u8
  · subst hw
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, show (1#u8 : U8).val = 1 from rfl]
    rw [get_from bs start hs]
    simp only [bind_ok, core.slice.Slice.get,
      core.slice.index.SliceIndexRangeToUsizeSlice.get, takeWord_spec, List.length_drop,
      absBytes_length, slice_drop_length]
    by_cases h8 : 8 ≤ bs.length - start.val
    · have h8' : (8#usize : Usize).val ≤ bs.length - start.val := by simpa using h8
      simp only [h8', h8, ↓reduceIte, bind_ok, core.array.TryFromArrayCopySlice.try_from]
      simp [Slice.length, lift, Slice.drop, absBytes, List.slice]
      rw [dite_eq_left_of_eq_true (eq_true (by simpa [Slice.length] using h8))]
      simp only [bind_ok, WP.spec_ok]
      refine ⟨⟨_, rfl, ?_⟩, fun w hw => by simp [Slice.length] at *; omega⟩
      rw [u64_from_le_value]
      simp [leValue, List.map_take, List.map_drop]
    · have h8' : ¬ (8#usize : Usize).val ≤ bs.length - start.val := by simpa using h8
      simp [h8]
  · have hv : wt.val ≠ 1 := u8_val_ne rfl hw
    simp [hw, hv]

/-- The spec `UUID` holding two Rust words. -/
def wordsUuid (m l : U64) : UUID :=
  ⟨⟨m.val, by have := m.hBounds; simpa [u64_size] using this⟩,
   ⟨l.val, by have := l.hBounds; simpa [u64_size] using this⟩⟩

/-- A `decode_uuid` result as a GD-1 outcome: malformed is `none`, the depth refusal `some none`. -/
def uuidRes : core.result.Result up_core.uuid.UUID message.DecodeError → Option (Option UUID)
  | .Ok u => some (some (absUuid u))
  | .Err .Malformed => none
  | .Err .OutOfRange => none
  | .Err .GroupDepthExceeded => some none
  | .Err .InvalidUuid => none
  | .Err .AuthorityTooLong => none

theorem decode_uuid_loop_unfold (bs : Slice U8) (msb lsb : U64) (off : Usize) :
    uuid.decode_uuid_loop bs msb lsb off =
      (do let r ← uuid.decode_uuid_loop.body bs msb lsb off
          match r with
          | ControlFlow.cont (m, l, o) => uuid.decode_uuid_loop bs m l o
          | ControlFlow.done x => ok x) := by
  rw [uuid.decode_uuid_loop, loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨m, l, o⟩ | x <;> rfl

theorem fin_ofNat_u64 (w : U64) : (Fin.ofNat (2 ^ 64) w.val : Fin (2 ^ 64)) = ⟨w.val, by
    have := w.hBounds; simpa [u64_size] using this⟩ := by
  apply Fin.ext; simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by scalar_tac)

theorem uuid_eq_of (u v : UUID) (h1 : u.msb.val = v.msb.val) (h2 : u.lsb.val = v.lsb.val) :
    u = v := by
  cases u; cases v; simp only at h1 h2; congr 1 <;> exact Fin.ext (by assumption)

/-- The `decode_uuid` loop is `GD1.readWords` from the current words and offset. -/
theorem decode_uuid_loop_spec (bs : Slice U8) :
    ∀ (t : Nat) (msb lsb : U64) (off : Usize) (F : Nat),
      bs.length - off.val = t → off.val ≤ bs.length → bs.length - off.val ≤ F →
      uuid.decode_uuid_loop bs msb lsb off ⦃ r =>
        uuidRes r = GD1.readWords F (wordsUuid msb lsb) ((absBytes bs).drop off.val) ∧
        r ≠ .Err .OutOfRange ∧ r ≠ .Err .InvalidUuid ∧ r ≠ .Err .AuthorityTooLong ⦄ := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro msb lsb off F ht hoff hF
  rw [decode_uuid_loop_unfold]
  unfold uuid.decode_uuid_loop.body
  rw [get_from bs off hoff]
  simp only [bind_ok, core.slice.Slice.is_empty, slice_drop_length]
  set L := absBytes bs with hL
  by_cases he : bs.length - off.val = 0
  · have hnil : L.drop off.val = [] := by
      apply List.drop_eq_nil_of_le; rw [hL, absBytes_length]; omega
    simp only [he, decide_true, ↓reduceIte, hnil]
    obtain ⟨u, hu, hm, hl⟩ := ok_of_spec (from_words_spec msb lsb)
    rw [hu]
    simp only [bind_ok, WP.spec_ok, uuidRes]
    cases F <;> refine ⟨?_, by simp, by simp, by simp⟩ <;> simp only [GD1.readWords] <;>
      (congr 2; exact uuid_eq_of _ _ (by simp [wordsUuid, hm]) (by simp [wordsUuid, hl]))
  · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨x, xs, hxs⟩ : ∃ x xs, L.drop off.val = x :: xs := by
      cases h : L.drop off.val with
      | nil =>
        exfalso; have := congrArg List.length h
        simp only [List.length_drop, hL, absBytes_length, List.length_nil] at this; omega
      | cons x xs => exact ⟨x, xs, rfl⟩
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [hxs, GD1.readWords_step]
    step with read_tag_spec as ⟨o1, ho1, hb1⟩
    rw [absBytes_drop, ← hL, hxs] at ho1
    rw [← ho1]
    cases o1 with
    | none => simp [uuidRes]
    | some p =>
      obtain ⟨kt, kl⟩ := p
      obtain ⟨hwt8, hf1, hfmax, _, hkl0, hkll⟩ := hb1 (kt, kl) rfl
      simp only at hwt8 hf1 hfmax hkl0 hkll
      rw [slice_drop_length] at hkll
      simp only [Option.map_some, Option.bind_some]
      have hdiv : (kt.field_num.val * 8 + kt.kind.val) / 8 = kt.field_num.val := by omega
      have hmod : (kt.field_num.val * 8 + kt.kind.val) % 8 = kt.kind.val := by omega
      rw [hdiv, hmod]
      have hwadd : (core.num.Usize.wrapping_add off kl).val = off.val + kl.val :=
        usize_wadd _ _ (by have := slice_len_le_max bs; omega)
      have hrest : List.drop kl.val (x :: xs) = L.drop (off.val + kl.val) := by
        rw [← hxs, List.drop_drop, Nat.add_comm]
      rw [hrest]
      simp only [lift, bind_ok, tag.WireTag.impl.field_number, tag.WireTag.impl.wire_type]
      simp only [uncurry_apply_pair]
      set start := core.num.Usize.wrapping_add off kl with hstart
      have hsl : start.val ≤ bs.length := by rw [hwadd]; omega
      have hdropst : List.drop (off.val + kl.val) L = L.drop start.val := by rw [hwadd]
      rw [hdropst]
      have hcont : ∀ (m l : U64) (o : Usize), off.val < o.val → o.val ≤ bs.length →
          uuid.decode_uuid_loop bs m l o ⦃ r =>
            uuidRes r = GD1.readWords F' (wordsUuid m l) (L.drop o.val) ∧
            r ≠ .Err .OutOfRange ∧ r ≠ .Err .InvalidUuid ∧ r ≠ .Err .AuthorityTooLong ⦄ :=
        fun m l o h1 h2 => ih (bs.length - o.val) (by omega) m l o F' rfl h2 (by omega)
      have h8w : ∀ w : U64, start.val + 8 ≤ bs.length →
          (core.num.Usize.wrapping_add start 8#usize).val = start.val + 8 := fun w h =>
        usize_wadd _ _ (by have := slice_len_le_max bs; simp; omega)
      simp only [GD1.rwStep]
      by_cases h1 : kt.field_num = 1#u32
      · have h1v : kt.field_num.val = 1 := by rw [h1]; rfl
        simp only [h1v, ↓reduceIte]
        simp only [h1, ↓reduceIte]
        obtain ⟨o2, ho2, hm2, hb2⟩ := ok_of_spec (read_word_spec kt.kind bs start hsl)
        rw [ho2]
        simp only [bind_ok]
        cases o2 with
        | none =>
          simp only [bind_ok, WP.spec_ok, uuidRes]
          refine ⟨?_, by simp, by simp, by simp⟩
          split
          · rename_i hk; rw [ite_eq_left hk] at hm2; rw [← hm2]; rfl
          · rfl
        | some w =>
          have hk : kt.kind.val = 1 := by
            by_contra hk; rw [ite_eq_right hk] at hm2; simp at hm2
          rw [ite_eq_left hk] at hm2
          have hlen := hb2 w rfl
          simp only [hk, ↓reduceIte, bind_ok,
            uncurry_apply_pair]
          have := hcont w lsb (core.num.Usize.wrapping_add start 8#usize) (by rw [h8w w hlen]; omega)
            (by rw [h8w w hlen]; omega)
          rw [h8w w hlen] at this
          apply WP.spec_mono this
          intro r hr
          refine ⟨?_, hr.2⟩
          rw [← hL] at hm2
          rw [hr.1, ← hm2, Option.map_some, Option.bind_some]; simp only [fin_ofNat_u64]; rfl
      · have h1v : kt.field_num.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by simp [h]))
        simp only [h1v, ↓reduceIte]
        simp only [h1, ↓reduceIte]
        by_cases h2 : kt.field_num = 2#u32
        · have h2v : kt.field_num.val = 2 := by rw [h2]; rfl
          simp only [h2v, ↓reduceIte]
          simp only [h2, ↓reduceIte]
          obtain ⟨o2, ho2, hm2, hb2⟩ := ok_of_spec (read_word_spec kt.kind bs start hsl)
          rw [ho2]
          simp only [bind_ok]
          cases o2 with
          | none =>
            simp only [bind_ok, WP.spec_ok, uuidRes]
            refine ⟨?_, by simp, by simp, by simp⟩
            split
            · rename_i hk; rw [ite_eq_left hk] at hm2; rw [← hm2]; rfl
            · rfl
          | some w =>
            have hk : kt.kind.val = 1 := by
              by_contra hk; rw [ite_eq_right hk] at hm2; simp at hm2
            rw [ite_eq_left hk] at hm2
            have hlen := hb2 w rfl
            have hne : ¬ (2#u32 : U32) = 1#u32 := by decide
            simp only [hk, ↓reduceIte, bind_ok,
              uncurry_apply_pair]
            have := hcont msb w (core.num.Usize.wrapping_add start 8#usize) (by rw [h8w w hlen]; omega)
              (by rw [h8w w hlen]; omega)
            rw [h8w w hlen] at this
            apply WP.spec_mono this
            intro r hr
            refine ⟨?_, hr.2⟩
            rw [← hL] at hm2
            rw [hr.1, ← hm2, Option.map_some, Option.bind_some]; simp only [fin_ofNat_u64]; rfl
        · have h2v : kt.field_num.val ≠ 2 := fun h => h2 (UScalar.eq_of_val_eq (by simp [h]))
          simp only [h2v, ↓reduceIte]
          simp only [h2, ↓reduceIte]
          obtain ⟨r2, hr2, hs2, hne2, hniu2, hnal2, hb2⟩ :=
            ok_of_spec (skip_unknown_spec kt.field_num kt.kind bs start hsl)
          rw [hr2, ← hs2]
          simp only [bind_ok]
          cases r2 with
          | Ok stop =>
            obtain ⟨hst1, hst2⟩ := hb2 stop rfl
            simp only [offScan, bind_ok]
            exact hcont msb lsb stop (by omega) hst2
          | Err e =>
            cases e with
            | Malformed => simp [uuidRes, offScan, errScan]
            | OutOfRange => exact absurd rfl hne2
            | GroupDepthExceeded => simp [uuidRes, offScan, errScan]
            | InvalidUuid => exact absurd rfl hniu2
            | AuthorityTooLong => exact absurd rfl hnal2
/-- `decode_uuid` is `GD1.uuid?` and never reports `OutOfRange`, `InvalidUuid`, or `AuthorityTooLong`. -/
theorem decode_uuid_spec (bs : Slice U8) :
    uuid.decode_uuid bs ⦃ r => uuidRes r = GD1.uuid? (absBytes bs) ∧
      r ≠ .Err .OutOfRange ∧ r ≠ .Err .InvalidUuid ∧ r ≠ .Err .AuthorityTooLong ⦄ := by
  unfold uuid.decode_uuid GD1.uuid?
  have h := decode_uuid_loop_spec bs bs.length 0#u64 0#u64 0#usize bs.length
    (by simp) (by simp) (by simp)
  have hw : wordsUuid 0#u64 0#u64 = ⟨0, 0⟩ := uuid_eq_of _ _ rfl rfl
  rw [hw] at h
  simpa using h

/-- `decode_uprotocol_uuid` enforces `UUID.isV7` (RFC 9562 UUIDv7) on top of `decode_uuid`. -/
theorem decode_uprotocol_uuid_spec (bs : Slice U8) :
    uuid.decode_uprotocol_uuid bs ⦃ r =>
      (∀ u, r = .Ok u → Protobuf.uuid? (absBytes bs) = some (absUuid u) ∧ (absUuid u).isV7 = true) ∧
      (r = .Err .InvalidUuid →
        ∃ u, Protobuf.uuid? (absBytes bs) = some u ∧ u.isV7 = false) ∧
      (r = .Err .Malformed → Protobuf.uuid? (absBytes bs) = none) ∧
      (r = .Err .GroupDepthExceeded → GD1.uuid? (absBytes bs) = some none) ∧
      r ≠ .Err .OutOfRange ∧ r ≠ .Err .AuthorityTooLong ⦄ := by
  unfold uuid.decode_uprotocol_uuid
  step with decode_uuid_spec as ⟨r0, hr0, hne, hniu, hnal⟩
  have hfrz := GD1.readWords_sound (absBytes bs).length ⟨0, 0⟩ (absBytes bs)
  cases r0 with
  | Ok id =>
    have hgd : GD1.uuid? (absBytes bs) = some (some (absUuid id)) := by
      rw [← hr0]; rfl
    have hproto : Protobuf.uuid? (absBytes bs) = some (absUuid id) :=
      hfrz.1 (absUuid id) hgd
    step with uuid_is_uprotocol_spec as ⟨b, hb⟩
    split
    · rename_i hbt
      have hv7 : (absUuid id).isV7 = true := by rw [← hb]; exact hbt
      simp [hproto, hv7]
    · rename_i hbf
      have hv7 : (absUuid id).isV7 = false := by
        cases h : (absUuid id).isV7 <;> simp_all
      simp only [WP.spec_ok]
      refine ⟨by simp, fun _ => ⟨absUuid id, hproto, hv7⟩, by simp, by simp, by simp, by simp⟩
  | Err e =>
    cases e with
    | Malformed =>
      have hnone : Protobuf.uuid? (absBytes bs) = none := by
        unfold GD1.uuid? at hr0
        exact hfrz.2 (by rw [← hr0]; rfl)
      simp [hnone]
    | OutOfRange => exact absurd rfl hne
    | GroupDepthExceeded =>
      have hgd : GD1.uuid? (absBytes bs) = some none := by rw [← hr0]; rfl
      simp [hgd]
    | InvalidUuid => exact absurd rfl hniu
    | AuthorityTooLong => exact absurd rfl hnal

/-- The GD-1 outcome of `decode_uuid` anchored to the frozen `Protobuf.uuid?`: a decoded `UUID` is
the frozen value and a malformed refusal is a frozen refusal. -/
theorem uuidRes_frozen (L : List UInt8) (r : core.result.Result up_core.uuid.UUID message.DecodeError)
    (h : uuidRes r = GD1.uuid? L) :
    (∀ u, r = .Ok u → Protobuf.uuid? L = some (absUuid u)) ∧
    (r = .Err .Malformed → Protobuf.uuid? L = none) := by
  have hs := GD1.readWords_sound L.length ⟨0, 0⟩ L
  refine ⟨fun u hu => ?_, fun hm => ?_⟩
  · subst hu; exact hs.1 _ (by unfold GD1.uuid? at h; rw [← h]; rfl)
  · subst hm; exact hs.2 (by unfold GD1.uuid? at h; rw [← h]; rfl)

end UpWireProtobufCore

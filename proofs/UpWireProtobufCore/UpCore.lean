-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Bytes8
import UPProtocol.Spec.Basics.UUID

/-!
# The `up-core` items used by the codecs, extracted from the pinned commit

Charon translates the `up-core` items this crate uses (`[package.metadata.charon] include =
["up_core"]`) with their bodies from `PLeVasseur/up-rust` C6 (`bb4a7fd0`). These are
their specifications: `UStatusCode::{from_raw, raw_code}` are the identity on the signed code, and
`UUID::{from_words, msb, lsb}` round-trip the two words. `absUuid` is the spec `UUID` of a Rust
`UUID`: its two words as read by its own public getters.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Basics

namespace UpWireProtobufCore

set_option linter.unnecessarySimpa false

theorem list8 {α : Type} (l : List α) (h : l.length = 8) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7, l = [x0, x1, x2, x3, x4, x5, x6, x7] := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8, l⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩

theorem list16 {α : Type} (l : List α) (h : l.length = 16) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7,
      l = [x0, x1, x2, x3, x4, x5, x6, x7, y0, y1, y2, y3, y4, y5, y6, y7] := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, hx⟩ := list8 (l.take 8) (by simp [h])
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, hy⟩ := list8 (l.drop 8) (by simp [h])
  refine ⟨x0, x1, x2, x3, x4, x5, x6, x7, y0, y1, y2, y3, y4, y5, y6, y7, ?_⟩
  rw [← List.take_append_drop 8 l, hx, hy]; rfl

theorem u8_bv_mk (l : List (BitVec 8)) : List.map (U8.bv ∘ UScalar.mk) l = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, Function.comp_apply, ih]

theorem fromLE_toNat_congr {l l' : List Byte} (h : l = l') :
    (BitVec.fromLEBytes l).toNat = (BitVec.fromLEBytes l').toNat := by subst h; rfl

/-- `from_be_bytes ∘ to_be_bytes` is the identity on `u64`. -/
theorem u64_from_be_to_be (v : U64) :
    core.num.U64.from_be_bytes (core.num.U64.to_be_bytes v) = v := by
  apply UScalar.eq_of_val_eq
  have hval : (core.num.U64.to_be_bytes v).val.map U8.bv = v.bv.toBEBytes := by
    simp only [core.num.U64.to_be_bytes, Array.from_val, List.map_map]
    exact u8_bv_mk _
  have key : (BitVec.fromLEBytes v.bv.toLEBytes).toNat = v.bv.toNat := by
    rw [BitVec.fromLEBytes_toLEBytes (by decide)]; simp
  simp only [core.num.U64.from_be_bytes, UScalar.val, BitVec.toNat_cast, BitVec.fromBEBytes]
  rw [fromLE_toNat_congr (show ((core.num.U64.to_be_bytes v).val.map U8.bv).reverse = v.bv.toLEBytes by
    rw [hval]; simp [BitVec.toBEBytes]), key]

/-- The spec code (`Proto.UStatus.code`, a Lean `Int32`) of an up-core `UStatusCode`. -/
def absCode (c : up_core.status.UStatusCode) : Int32 := Int32.ofInt c.raw.val

/-- `UStatusCode::from_raw` keeps the signed code. -/
theorem ustatuscode_from_raw_spec (raw : I32) :
    up_core.status.UStatusCode.impl.from_raw raw ⦃ c => c.raw = raw ⦄ := by
  simp [up_core.status.UStatusCode.impl.from_raw]

/-- `UStatusCode::raw_code` returns the signed code. -/
theorem ustatuscode_raw_code_spec (c : up_core.status.UStatusCode) :
    up_core.status.UStatusCode.impl.raw_code c ⦃ r => r = c.raw ⦄ := by
  simp [up_core.status.UStatusCode.impl.raw_code]

/-- The big-endian word in the first (`msb`) or last (`lsb`) eight bytes of an up-core `UUID`,
as `up_core::uuid::UUID::{msb, lsb}` read it. -/
def msbWord (u : up_core.uuid.UUID) : U64 :=
  core.num.U64.from_be_bytes (Array.make 8#usize (u.bytes.val.take 8))

def lsbWord (u : up_core.uuid.UUID) : U64 :=
  core.num.U64.from_be_bytes (Array.make 8#usize (u.bytes.val.drop 8))

/-- The spec `UUID` of an up-core `UUID`: its two big-endian words. -/
def absUuid (u : up_core.uuid.UUID) : UUID :=
  ⟨⟨(msbWord u).val, by have := (msbWord u).hBounds; simpa [u64_size] using this⟩,
   ⟨(lsbWord u).val, by have := (lsbWord u).hBounds; simpa [u64_size] using this⟩⟩

/-- `UUID::msb` returns the spec `UUID.msb` word of `absUuid`. -/
theorem msb_spec (u : up_core.uuid.UUID) :
    up_core.uuid.UUID.impl.msb u ⦃ r => r = msbWord u ∧ r.val = (absUuid u).msb.val ⦄ := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, y0, y1, y2, y3, y4, y5, y6, y7, h⟩ :=
    list16 u.bytes.val (by simp)
  simp [up_core.uuid.UUID.impl.msb, Array.index_usize, h, absUuid, msbWord]

/-- `UUID::lsb` returns the spec `UUID.lsb` word of `absUuid`. -/
theorem lsb_spec (u : up_core.uuid.UUID) :
    up_core.uuid.UUID.impl.lsb u ⦃ r => r = lsbWord u ∧ r.val = (absUuid u).lsb.val ⦄ := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, y0, y1, y2, y3, y4, y5, y6, y7, h⟩ :=
    list16 u.bytes.val (by simp)
  simp [up_core.uuid.UUID.impl.lsb, Array.index_usize, h, absUuid, lsbWord]

/-- `UUID::from_words` stores the two words big-endian, and `msb()` / `lsb()` return them. -/
theorem from_words_words (m l : U64) :
    ∃ u, up_core.uuid.UUID.impl.from_words m l = ok u ∧
      up_core.uuid.UUID.impl.msb u = ok m ∧ up_core.uuid.UUID.impl.lsb u = ok l := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, hx⟩ := list8 (core.num.U64.to_be_bytes m).val (by simp)
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, hy⟩ := list8 (core.num.U64.to_be_bytes l).val (by simp)
  have em : Array.make 8#usize [x0, x1, x2, x3, x4, x5, x6, x7] = core.num.U64.to_be_bytes m :=
    (Array.eq_iff _ _).mpr (by simp [hx])
  have el : Array.make 8#usize [y0, y1, y2, y3, y4, y5, y6, y7] = core.num.U64.to_be_bytes l :=
    (Array.eq_iff _ _).mpr (by simp [hy])
  simp only [up_core.uuid.UUID.impl.from_words, lift, bind_ok, Array.index_usize, hx, hy,
    Array.getElem?_Usize_eq]
  simp [up_core.uuid.UUID.impl.msb, up_core.uuid.UUID.impl.lsb, Array.index_usize, em, el,
    u64_from_be_to_be]

/-- `UUID::from_words m l` is the spec `UUID` with words `m` and `l`. -/
theorem from_words_spec (m l : U64) :
    up_core.uuid.UUID.impl.from_words m l ⦃ u =>
      (absUuid u).msb.val = m.val ∧ (absUuid u).lsb.val = l.val ⦄ := by
  obtain ⟨u, h, hm, hl⟩ := from_words_words m l
  have hm' := msb_spec u; have hl' := lsb_spec u
  rw [hm, WP.spec_ok] at hm'; rw [hl, WP.spec_ok] at hl'
  simp only [h, WP.spec_ok, ← hm'.2, ← hl'.2, and_self]

end UpWireProtobufCore

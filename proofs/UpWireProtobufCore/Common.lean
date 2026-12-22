-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Funs

/-!
# Shared refinement vocabulary

`ok_of_spec` turns Aeneas's total-correctness triple `m ⦃ r => P r ⦄` into the plain statement
`∃ r, m = ok r ∧ P r`: the extracted Rust function terminates without panic, overflow or
divergence, and its result satisfies `P`.
-/

open Aeneas Aeneas.Std Result

namespace UpWireProtobufCore

theorem ok_of_spec {α} {m : Result α} {p : α → Prop} (h : WP.spec m p) : ∃ r, m = ok r ∧ p r := by
  revert h
  refine Result.cases (motive := fun m => WP.spec m p → ∃ r, m = ok r ∧ p r) m ?_ ?_ ?_
  · intro r h; exact ⟨r, rfl, by simpa using h⟩
  · intro i k h; simp at h
  · intro h; simp at h

/-- Rust `&[u8]` as the spec's `Bytes` (`List UInt8`). -/
def absBytes (s : Slice U8) : List UInt8 := s.val.map fun x => UInt8.ofNat x.val

/-- A Rust `[u8; N]` as the spec's `Bytes`. -/
def absArr {n : Usize} (a : Array U8 n) : List UInt8 := a.val.map fun x => UInt8.ofNat x.val

@[simp] theorem absBytes_length (s : Slice U8) : (absBytes s).length = s.length := by
  simp [absBytes, Slice.length]

theorem absBytes_getElem_toNat (s : Slice U8) (i : Nat) (h : i < s.length) :
    ((absBytes s)[i]'(by simpa using h)).toNat = (s.val[i]'h).val := by
  simp only [absBytes, List.getElem_map, UInt8.toNat_ofNat']
  have := (s.val[i]'h).hBounds
  simp at this; omega

theorem u64_size : U64.size = 2 ^ 64 := by rw [U64.size_def, U64.numBits_def]; rfl
theorem u32_size : U32.size = 2 ^ 32 := by rw [U32.size_def, U32.numBits_def]; rfl
theorem u16_size : U16.size = 2 ^ 16 := by rw [U16.size_def, U16.numBits_def]; rfl
theorem u8_size : U8.size = 2 ^ 8 := by rw [U8.size_def, U8.numBits_def]; rfl

theorem usize_size_ge : 2 ^ 32 ≤ UScalar.size .Usize := by
  rw [UScalar.size_def]
  cases System.Platform.numBits_eq <;> simp [*]

theorem usize_max_eq : Usize.max + 1 = UScalar.size .Usize := by
  rw [Usize.max_def, Usize.numBits_def, UScalar.size_def]
  have : 0 < 2 ^ UScalarTy.Usize.numBits := by simp
  omega

/-- A `usize` wrapping addition that provably stays in range is an exact addition. -/
theorem usize_wadd (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    (core.num.Usize.wrapping_add a b).val = a.val + b.val := by
  rw [core.num.Usize.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  have := usize_max_eq
  omega

theorem usize_wadd_small (a b : Usize) (h : a.val + b.val < 2 ^ 32) :
    (core.num.Usize.wrapping_add a b).val = a.val + b.val := by
  rw [core.num.Usize.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  have := usize_size_ge
  omega

theorem slice_len_le_max {α} (s : Slice α) : s.length ≤ Usize.max := by
  have := s.property; simp [Slice.length] at *

end UpWireProtobufCore

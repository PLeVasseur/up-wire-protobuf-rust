-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Common
import UPProtocol.Spec.Wires.Protobuf

/-!
# Little- and big-endian 64-bit words

`core::num::u64::{to,from}_{le,be}_bytes` against the pinned `Proto.little` / `Proto.takeWord`:
the little-endian bytes of a word are `little 8` of its value, `takeWord 8` reads them back, and
the big-endian round trip used by `up_core::uuid::UUID::{from_words, msb, lsb}` is the identity.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Wires.Protobuf (little takeWord)

namespace UpWireProtobufCore

/-- The low-order-first bytes of a bit vector of width `8 * k` are `little k` of its value. -/
theorem toLEBytes_little : ∀ (k w : Nat) (b : BitVec w), w = 8 * k →
    b.toLEBytes.map (fun x => UInt8.ofNat x.toNat) = little k b.toNat
  | 0, w, b, hw => by subst hw; simp [BitVec.toLEBytes, little]
  | k + 1, w, b, hw => by
    unfold BitVec.toLEBytes
    simp only [show w > 0 by omega, ↓reduceIte, List.map_cons, little]
    rw [toLEBytes_little k (w - 8) ((b >>> 8).setWidth (w - 8)) (by omega)]
    congr 1
    · apply UInt8.toNat_inj.mp
      simp [BitVec.toNat_setWidth]
    · congr 1
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
      have hb := b.isLt
      rw [Nat.shiftRight_eq_div_pow]
      apply Nat.mod_eq_of_lt
      have : 2 ^ w = 2 ^ (w - 8) * 2 ^ 8 := by rw [← Nat.pow_add]; congr 1; omega
      rw [this] at hb
      exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hb)

/-- `little k n` has `k` bytes. -/
theorem little_length : ∀ (k n : Nat), (little k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [little, little_length k]

/-- `takeWord k` reads back `little k` (for values below `256 ^ k`). -/
theorem takeWord_little : ∀ (k n : Nat) (rest : List UInt8), n < 256 ^ k →
    takeWord k (little k n ++ rest) = some (n, rest)
  | 0, n, rest, h => by simp at h; subst h; rfl
  | k + 1, n, rest, h => by
    simp only [little, List.cons_append, takeWord]
    rw [takeWord_little k (n / 256) rest (by rw [Nat.pow_succ] at h; omega)]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    simp
    omega

/-- `takeWord k` either fails on a short input or splits off exactly `k` bytes, which are
`little k` of the value it returns. -/
theorem takeWord_spec : ∀ (k : Nat) (xs : List UInt8),
    takeWord k xs = if k ≤ xs.length then
      some ((xs.take k).foldr (fun x n => x.toNat + 256 * n) 0, xs.drop k) else none
  | 0, xs => by simp [takeWord]
  | k + 1, [] => by simp [takeWord]
  | k + 1, x :: xs => by
    simp only [takeWord, takeWord_spec k xs, List.length_cons, Nat.add_le_add_iff_right]
    split <;> simp

/-- The value folded from `k` bytes is below `256 ^ k`. -/
theorem foldr_lt : ∀ (xs : List UInt8), xs.foldr (fun x n => x.toNat + 256 * n) 0 < 256 ^ xs.length
  | [] => by simp
  | x :: xs => by
    have := foldr_lt xs
    have hx := x.toNat_lt
    simp only [List.foldr_cons, List.length_cons, Nat.pow_succ]
    omega

/-- The folded value of `k` bytes is the one whose `little k` bytes they are. -/
theorem little_foldr : ∀ (xs : List UInt8),
    little xs.length (xs.foldr (fun x n => x.toNat + 256 * n) 0) = xs
  | [] => rfl
  | x :: xs => by
    simp only [List.length_cons, little, List.foldr_cons]
    have hx := x.toNat_lt
    congr 1
    · apply UInt8.toNat_inj.mp; simp
    · rw [show (x.toNat + 256 * xs.foldr (fun x n => x.toNat + 256 * n) 0) / 256 =
        xs.foldr (fun x n => x.toNat + 256 * n) 0 by omega]
      exact little_foldr xs

/-- `to_le_bytes` of a `u64` as spec bytes is `little 8` of its value. -/
theorem u64_to_le_bytes_little (v : U64) :
    (core.num.U64.to_le_bytes v).val.map (fun x => UInt8.ofNat x.val) = little 8 v.val := by
  have h := toLEBytes_little 8 64 v.bv rfl
  simp only [core.num.U64.to_le_bytes, Array.from_val, List.map_map]
  exact h

/-- `to_le_bytes` of a `u32` as spec bytes is `little 4` of its value. -/
theorem u32_to_le_bytes_little (v : U32) :
    (core.num.U32.to_le_bytes v).val.map (fun x => UInt8.ofNat x.val) = little 4 v.val := by
  have h := toLEBytes_little 4 32 v.bv rfl
  simp only [core.num.U32.to_le_bytes, Array.from_val, List.map_map]
  exact h

/-- `to_le_bytes` of an `i32` as spec bytes is `little 4` of its unsigned two's-complement bit vector. -/
theorem i32_to_le_bytes_little (v : I32) :
    (core.num.I32.to_le_bytes v).val.map (fun x => UInt8.ofNat x.val) = little 4 v.bv.toNat := by
  have h := toLEBytes_little 4 32 v.bv rfl
  simp only [core.num.I32.to_le_bytes, Array.from_val, List.map_map]
  exact h

theorem fromLEBytes_toNat : ∀ (l : List (BitVec 8)),
    (BitVec.fromLEBytes l).toNat = l.foldr (fun b n => b.toNat + 256 * n) 0
  | [] => rfl
  | b :: l => by
    unfold BitVec.fromLEBytes
    have ih := fromLEBytes_toNat l
    have hb : b.toNat < 2 ^ 8 := b.isLt
    have hl : (BitVec.fromLEBytes l).toNat < 2 ^ (8 * l.length) := (BitVec.fromLEBytes l).isLt
    simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      List.length_cons, Nat.mul_add, Nat.shiftLeft_eq, List.foldr_cons]
    have hpow : 2 ^ (8 * l.length + 8) = 256 * 2 ^ (8 * l.length) := by rw [Nat.pow_add]; ring
    have h1 : b.toNat < 2 ^ (8 * l.length + 8) := by
      have : 1 ≤ 2 ^ (8 * l.length) := Nat.one_le_two_pow; omega
    have h2 : (BitVec.fromLEBytes l).toNat < 2 ^ (8 * l.length + 8) := by omega
    have h3 : (BitVec.fromLEBytes l).toNat * 2 ^ 8 < 2 ^ (8 * l.length + 8) := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3,
      Nat.lor_comm, Nat.mul_comm _ (2 ^ 8), ← Nat.two_pow_add_eq_or_of_lt (i := 8) hb, ih]
    ring

theorem fromLEBytes_4 (b0 b1 b2 b3 : U8) :
    (BitVec.fromLEBytes [b0.bv, b1.bv, b2.bv, b3.bv]).toNat =
      b0.val + 256 * (b1.val + 256 * (b2.val + 256 * b3.val)) := by
  rw [fromLEBytes_toNat]
  simp only [List.foldr_cons, List.foldr_nil, Nat.mul_zero, Nat.add_zero]
  rfl

theorem fromLEBytes_8 (b0 b1 b2 b3 b4 b5 b6 b7 : U8) :
    (BitVec.fromLEBytes [b0.bv, b1.bv, b2.bv, b3.bv, b4.bv, b5.bv, b6.bv, b7.bv]).toNat =
      b0.val + 256 * (b1.val + 256 * (b2.val + 256 * (b3.val +
        256 * (b4.val + 256 * (b5.val + 256 * (b6.val + 256 * b7.val)))))) := by
  rw [fromLEBytes_toNat]
  simp only [List.foldr_cons, List.foldr_nil, Nat.mul_zero, Nat.add_zero]
  rfl

theorem u32_from_le_bytes_val (b0 b1 b2 b3 : U8) (h : [b0, b1, b2, b3].length = (4#usize).val) :
    (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3] h)).val =
      b0.val + 256 * (b1.val + 256 * (b2.val + 256 * b3.val)) := by
  simp only [core.num.U32.from_le_bytes, UScalar.val, BitVec.toNat_cast]
  have hmap : (Array.make 4#usize [b0, b1, b2, b3] h).val.map U8.bv = [b0.bv, b1.bv, b2.bv, b3.bv] := rfl
  rw [hmap]
  exact fromLEBytes_4 b0 b1 b2 b3

theorem u64_from_le_bytes_val (b0 b1 b2 b3 b4 b5 b6 b7 : U8)
    (h : [b0, b1, b2, b3, b4, b5, b6, b7].length = (8#usize).val) :
    (core.num.U64.from_le_bytes (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7] h)).val =
      b0.val + 256 * (b1.val + 256 * (b2.val + 256 * (b3.val +
        256 * (b4.val + 256 * (b5.val + 256 * (b6.val + 256 * b7.val)))))) := by
  simp only [core.num.U64.from_le_bytes, UScalar.val, BitVec.toNat_cast]
  have hmap : (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7] h).val.map U8.bv =
      [b0.bv, b1.bv, b2.bv, b3.bv, b4.bv, b5.bv, b6.bv, b7.bv] := rfl
  rw [hmap]
  exact fromLEBytes_8 b0 b1 b2 b3 b4 b5 b6 b7

theorem i32_from_le_bytes_bv_toNat (b0 b1 b2 b3 : U8)
    (h : [b0, b1, b2, b3].length = (4#usize).val) :
    (core.num.I32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3] h)).bv.toNat =
      b0.val + 256 * (b1.val + 256 * (b2.val + 256 * b3.val)) := by
  have hcast : (core.num.I32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3] h)).bv.toNat =
      (BitVec.fromLEBytes ((Array.make 4#usize [b0, b1, b2, b3] h).val.map U8.bv)).toNat := by
    unfold core.num.I32.from_le_bytes
    exact BitVec.toNat_cast (by simp) _
  rw [hcast]
  have hmap : (Array.make 4#usize [b0, b1, b2, b3] h).val.map U8.bv = [b0.bv, b1.bv, b2.bv, b3.bv] := rfl
  rw [hmap]
  exact fromLEBytes_4 b0 b1 b2 b3

end UpWireProtobufCore

-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Common
import UPProtocol.Spec.Basics.Proto

/-!
# Byte, range and string bridges for the message codecs

`absRange s a b` is `s[a..b]` as spec bytes. `toByteArray` is the representation used by
`string?`. The string lemmas connect a validated byte range with `String.toUTF8`.
-/

open Aeneas Aeneas.Std Result

namespace UpWireProtobufCore

set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.style.multiGoal false

def toUInt8 (x : U8) : UInt8 := UInt8.ofNat x.val

theorem absBytes_eq_map (s : Slice U8) : absBytes s = s.val.map toUInt8 := rfl

@[simp] theorem toUInt8_toNat (x : U8) : (toUInt8 x).toNat = x.val := by
  simp only [toUInt8, UInt8.toNat_ofNat']
  have := x.hBounds
  simp at this
  omega

@[simp] theorem toUInt8_toBitVec (x : U8) : (toUInt8 x).toBitVec = x.bv := by
  apply BitVec.eq_of_toNat_eq
  rw [← UInt8.toNat, toUInt8_toNat]; rfl

theorem toUInt8_inj {x y : U8} (h : toUInt8 x = toUInt8 y) : x = y := by
  have h1 : x.val = y.val := by
    have := congrArg UInt8.toNat h
    simpa using this
  exact UScalar.eq_of_val_eq h1


theorem absBytes_getElem (s : Slice U8) (i : Nat) (h : i < s.length) :
    (absBytes s)[i]'(by simpa using h) = toUInt8 (s.val[i]'h) := by
  simp [absBytes, toUInt8]

/-- Slice subrange `[start..stop)` as `List UInt8`. -/
def absRange (s : Slice U8) (start stop : Nat) : List UInt8 :=
  ((absBytes s).drop start).take (stop - start)

theorem absRange_full (s : Slice U8) : absRange s 0 s.length = absBytes s := by
  simp [absRange]

theorem absRange_length (s : Slice U8) (start stop : Nat) (h1 : start ≤ stop) (h2 : stop ≤ s.length) :
    (absRange s start stop).length = stop - start := by
  simp only [absRange, List.length_take, List.length_drop, absBytes_length]
  omega

theorem absRange_getElem (s : Slice U8) (start stop k : Nat)
    (h1 : start + k < stop) (h2 : stop ≤ s.length) :
    (absRange s start stop)[k]'(by rw [absRange_length s start stop (by omega) h2]; omega) =
      toUInt8 (s.val[start + k]'(by simp only [Slice.length] at h2; omega)) := by
  have hsk : start + k < s.length := by omega
  simp only [absRange, List.getElem_take, List.getElem_drop]
  exact absBytes_getElem s (start + k) hsk


/-- `ByteArray` built from a `List UInt8`. -/
def toByteArray (bs : List UInt8) : ByteArray := ⟨bs.toArray⟩

@[simp] theorem toByteArray_size (bs : List UInt8) : (toByteArray bs).size = bs.length := by
  simp [toByteArray, ByteArray.size]

theorem toByteArray_getElem (bs : List UInt8) (i : Nat) (h : i < bs.length) :
    (toByteArray bs)[i]'(by simpa using h) = bs[i]'h := by
  rfl

theorem list_toByteArray_loop_eq (bs : List UInt8) (acc : ByteArray) :
    (List.toByteArray.loop bs acc).data.toList = acc.data.toList ++ bs := by
  induction bs generalizing acc with
  | nil => simp [List.toByteArray.loop]
  | cons x xs ih =>
    simp only [List.toByteArray.loop, ih, ByteArray.push, _root_.Array.toList_push, List.append_assoc,
      List.singleton_append]

theorem list_toByteArray_eq (bs : List UInt8) : bs.toByteArray = toByteArray bs := by
  cases h : bs.toByteArray with | mk arr =>
  have h1 : arr.toList = bs := by
    have := list_toByteArray_loop_eq bs ByteArray.empty
    change (bs.toByteArray).data.toList = ByteArray.empty.data.toList ++ bs at this
    rw [h] at this
    have hempty : ByteArray.empty.data.toList = [] := rfl
    rw [hempty, List.nil_append] at this
    exact this
  simp only [toByteArray]
  congr 1
  exact _root_.Array.ext' (by simpa using h1)

theorem byteArray_toList_eq_data (b : ByteArray) : b.toList = b.data.toList := by
  have hloop : ∀ (i : Nat) (r : List UInt8), i ≤ b.size →
      ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    intro i r hi
    induction hn : b.size - i generalizing i r with
    | zero =>
      rw [ByteArray.toList.loop.eq_def]
      have hge : ¬ (i < b.size) := by omega
      simp only [hge, ↓reduceIte]
      have hlen : b.data.toList.length ≤ i := by
        have : b.size = b.data.toList.length := by cases b; simp [ByteArray.size]
        omega
      rw [List.drop_eq_nil_of_le hlen, List.append_nil]
    | succ k ih =>
      rw [ByteArray.toList.loop.eq_def]
      have hlt : i < b.size := by omega
      simp only [hlt, ↓reduceIte]
      rw [ih (i + 1) (b.get! i :: r) (by omega) (by omega)]
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      have hlen : i < b.data.toList.length := by cases b; simpa [ByteArray.size] using hlt
      have hget : b.get! i = b.data.toList[i]'hlen := by
        cases b with | mk a =>
        have ha : i < a.size := by simpa [ByteArray.size] using hlt
        simp [ByteArray.get!, ha]
      rw [hget, ← List.drop_eq_getElem_cons hlen]
  unfold ByteArray.toList
  simpa using hloop 0 [] (Nat.zero_le _)

theorem toUTF8_toList_eq_bytes (s : String) (bs : List UInt8)
    (h : String.fromUTF8? (toByteArray bs) = some s) :
    s.toUTF8.toList = bs := by
  simp only [String.fromUTF8?] at h
  split at h
  · cases h
    rw [byteArray_toList_eq_data]
    simp [String.toUTF8, toByteArray]
  · cases h

theorem string_toByteArray_eq_toByteArray (s : String) :
    s.toByteArray = toByteArray s.toUTF8.toList := by
  rw [byteArray_toList_eq_data]
  cases hb : s.toByteArray
  simp [toByteArray, String.toUTF8, hb]

theorem fromUTF8?_toUTF8_toList (s : String) :
    String.fromUTF8? (toByteArray s.toUTF8.toList) = some s := by
  rw [← string_toByteArray_eq_toByteArray]
  simp [String.fromUTF8?, s.isValidUTF8, String.fromUTF8]


theorem string?_eq (bs : List UInt8) : UPProtocol.Basics.Proto.string? bs = String.fromUTF8? (toByteArray bs) := rfl

/-- A decoded string re-encodes to exactly the validated bytes. -/
theorem string?_toUTF8 {bs : List UInt8} {s : String}
    (h : UPProtocol.Basics.Proto.string? bs = some s) : s.toUTF8.toList = bs :=
  toUTF8_toList_eq_bytes s bs h

theorem string?_isSome_iff (bs : List UInt8) :
    (UPProtocol.Basics.Proto.string? bs).isSome = (toByteArray bs).validateUTF8 := by
  simp only [string?_eq, String.fromUTF8?]
  split <;> rename_i hv
  · simp [ByteArray.validateUTF8_eq_true_iff.mpr hv]
  · cases h : (toByteArray bs).validateUTF8
    · rfl
    · exact absurd (ByteArray.validateUTF8_eq_true_iff.mp h) hv

theorem wrapping_add_usize_val (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    (core.num.Usize.wrapping_add a b).val = a.val + b.val := usize_wadd a b h

theorem wrapping_sub_usize_val (a b : Usize) (h : b.val ≤ a.val) :
    (core.num.Usize.wrapping_sub a b).val = a.val - b.val := by
  have ha : a.bv.toNat < 2 ^ UScalarTy.Usize.numBits := a.bv.isLt
  have hb : b.bv.toNat < 2 ^ UScalarTy.Usize.numBits := b.bv.isLt
  have hle : b.bv.toNat ≤ a.bv.toNat := h
  simp only [core.num.Usize.wrapping_sub, UScalar.wrapping_sub, UScalar.val, BitVec.toNat_sub]
  have : 2 ^ UScalarTy.Usize.numBits - b.bv.toNat + a.bv.toNat =
      (a.bv.toNat - b.bv.toNat) + 2 ^ UScalarTy.Usize.numBits := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem is_utf8_continuation_spec (b : U8) :
    message.is_utf8_continuation b ⦃ r => r = (toUInt8 b).isUTF8ContinuationByte ⦄ := by
  unfold message.is_utf8_continuation
  simp only [lift, bind_ok, WP.spec_ok]
  cases b with | mk bv =>
  revert bv; change ∀ bv : BitVec 8, _; decide

end UpWireProtobufCore

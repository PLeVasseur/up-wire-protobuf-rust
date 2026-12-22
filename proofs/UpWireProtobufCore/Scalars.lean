-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Wire

/-! The typed wire codes and the unsigned scalar width constraint.
Both conversions preserve the raw protobuf values. A malformed varint
and a complete but oversized occurrence remain distinguishable. -/
open Aeneas Aeneas.Std Result
open UPProtocol.Basics.Proto (readVar)

namespace UpWireProtobufCore

def wireCode : tag.WireType → Nat
  | .Varint => 0
  | .Fixed64 => 1
  | .LengthDelimited => 2
  | .StartGroup => 3
  | .EndGroup => 4
  | .Fixed32 => 5

theorem as_raw_spec (kind : tag.WireType) :
    tag.WireType.impl.as_raw kind ⦃ r => r.val = wireCode kind ⦄ := by
  cases kind <;> simp [tag.WireType.impl.as_raw, wireCode]

theorem from_raw_spec (code : U8) :
    tag.WireType.impl.from_raw code ⦃ r =>
      r.map wireCode = if code.val < 6 then some code.val else none ⦄ := by
  unfold tag.WireType.impl.from_raw
  split
  · simp [wireCode]
    decide
  · simp [wireCode]
    decide
  · simp [wireCode]
    decide
  · simp [wireCode]
    decide
  · simp [wireCode]
    decide
  · simp [wireCode]
    decide
  · rename_i _ h0 h1 h2 h3 h4 h5
    have h : ¬ code.val < 6 := by
      simp only [UScalar.eq_equiv] at h0 h1 h2 h3 h4 h5
      simp only [UScalar.val] at h0 h1 h2 h3 h4 h5 ⊢
      simp at h0 h1 h2 h3 h4 h5 ⊢
      omega
    simp [h]

def uint32Result (xs : List UInt8) :
    core.result.Result (U32 × Usize) varint.VarintError → Option (Option (Nat × List UInt8))
  | .Err .Malformed => none
  | .Err .OutOfRange => some none
  | .Ok (v, n) => some (some (v.val, xs.drop n.val))

theorem read_uint32_spec (bs : Slice U8) :
    varint.read_uint32 bs ⦃ r =>
      uint32Result (absBytes bs) r = (readVar 5 (absBytes bs)).map
        (fun p => if p.1 < 2 ^ 32 then some p else none) ∧
      ∀ v n, r = .Ok (v, n) → 0 < n.val ∧ n.val ≤ bs.length ⦄ := by
  unfold varint.read_uint32
  step with read_varint_at_most_five_bytes_spec as ⟨o, ho, hb⟩
  rw [← ho]
  cases o with
  | none => simp [uint32Result]
  | some p =>
    obtain ⟨v, n⟩ := p
    obtain ⟨hn, hlen, _⟩ := hb (v, n) rfl
    simp only [Option.map_some, uncurry_apply_pair]
    split
    · have h : ¬ v.val < 4294967296 := by scalar_tac
      simp [uint32Result, h]
    · have h : v.val < 4294967296 := by scalar_tac
      have hc : (UScalar.cast .U32 v).val = v.val := by
        rw [UScalar.cast_val_eq]
        apply Nat.mod_eq_of_lt
        simpa using h
      simp [lift, uint32Result, h, hc, hn, hlen]

theorem groupstacklimit_clone_spec (x : skip.GroupStackLimit) :
    skip.GroupStackLimit.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  simp [skip.GroupStackLimit.Insts.CoreCloneClone.clone]

theorem wiretag_clone_spec (x : tag.WireTag) :
    tag.WireTag.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  simp [tag.WireTag.Insts.CoreCloneClone.clone]

theorem wiretype_clone_spec (x : tag.WireType) :
    tag.WireType.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  simp [tag.WireType.Insts.CoreCloneClone.clone]

theorem varinterror_clone_spec (x : varint.VarintError) :
    varint.VarintError.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  simp [varint.VarintError.Insts.CoreCloneClone.clone]

end UpWireProtobufCore

namespace UpWireProtobufCore

/-- The unmodified spec determines every in-profile outcome. On an excess
start key the extracted implementation must return the specific GD-1 error,
even when the frozen decoder would subsequently encounter malformed input. -/
theorem field_frozen (field : U32) (wt : U8) (bs : Slice U8) :
    ∃ r, skip.skip_field field wt bs = ok r ∧
      (if wt.val = 3 ∧ GD1.fits bs.length [field.val] (absBytes bs) = false
       then r = .Err .GroupDepthExceeded
       else scanResult (absBytes bs) r =
         (UPProtocol.Basics.Proto.skipFieldValue field.val wt.val (absBytes bs)).map
           GD1.Scan.remainder) := by
  obtain ⟨r, hr, hs, _⟩ := ok_of_spec (skip_field_spec field wt bs)
  refine ⟨r, hr, ?_⟩
  rw [GD1.skipFieldValue_eq, absBytes_length] at hs
  split
  · rename_i h
    rw [ite_eq_left h] at hs
    cases r with
    | Ok n => simp [scanResult] at hs
    | Err e => cases e <;> simp_all [scanResult]
  · rename_i h
    rwa [ite_eq_right h] at hs

end UpWireProtobufCore

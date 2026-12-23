-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Anchors

/-!
# Message-level helpers (`message.rs`)

Decoders hold absolute offsets into the whole input `bs`; `offScan` reads a Rust offset result as a
GD-1 scan outcome over `L = absBytes bs` (the remainder after the offset, the depth refusal, or
malformed input).
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Basics.Proto (readBlock)

namespace UpWireProtobufCore

set_option linter.unnecessarySimpa false
set_option linter.style.multiGoal false

/-- A decode error as a GD-1 outcome: malformed input is `none`. `OutOfRange` is also a frozen
refusal (an `int32?` failure), so it is `none` as well; specs that cannot produce it say so. -/
def errScan : message.DecodeError → Option GD1.Scan
  | .Malformed => none
  | .OutOfRange => none
  | .GroupDepthExceeded => some .GroupDepthExceeded

/-- An absolute end offset over the whole input `L` as a GD-1 outcome. -/
def offScan (L : List UInt8) : core.result.Result Usize message.DecodeError → Option GD1.Scan
  | .Ok p => some (.remainder (L.drop p.val))
  | .Err e => errScan e

theorem decodeerror_clone_spec (x : message.DecodeError) :
    message.DecodeError.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  simp [message.DecodeError.Insts.CoreCloneClone.clone]

theorem skip_error_spec (e : skip.GroupStackLimit) :
    message.skip_error e ⦃ r => (r = .Malformed ∨ r = .GroupDepthExceeded) ∧
      ∀ L p, offScan L (.Err r) = scanResult L (.Err e) ∧ scanResult L (.Err e) ≠ some (.remainder p) ⦄ := by
  cases e <;> simp [message.skip_error, offScan, errScan, scanResult]

/-- `skip_unknown`: the GD-1 `skipFieldValue` of the body at `start`, as an absolute offset. -/
theorem skip_unknown_spec (field : U32) (wt : U8) (bs : Slice U8) (start : Usize)
    (hs : start.val ≤ bs.length) :
    message.skip_unknown field wt bs start ⦃ r =>
      offScan (absBytes bs) r = GD1.skipFieldValue field.val wt.val ((absBytes bs).drop start.val) ∧
      r ≠ .Err .OutOfRange ∧ ∀ p, r = .Ok p → start.val ≤ p.val ∧ p.val ≤ bs.length ⦄ := by
  unfold message.skip_unknown
  rw [get_from bs start hs]
  simp only [bind_ok]
  obtain ⟨r, hr, hs1, hb⟩ := ok_of_spec (skip_field_spec field wt (bs.drop start))
  rw [hr]
  simp only [bind_ok]
  rw [absBytes_drop] at hs1
  rw [← hs1]
  cases r with
  | Ok n =>
    have hn := hb n rfl
    rw [slice_drop_length] at hn
    have hw : (core.num.Usize.wrapping_add start n).val = start.val + n.val :=
      usize_wadd _ _ (by have := slice_len_le_max bs; omega)
    simp only [lift, bind_ok, WP.spec_ok, offScan, scanResult, hw, List.drop_drop]
    refine ⟨by simp, by simp, fun p hp => ?_⟩
    simp only [core.result.Result.Ok.injEq] at hp
    subst hp; rw [hw]; omega
  | Err e =>
    cases e <;> simp [message.skip_error, offScan, errScan, scanResult]

end UpWireProtobufCore

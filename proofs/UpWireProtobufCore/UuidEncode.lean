-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Uuid
import UpWireProtobufCore.Writer

/-!
# Atomic `UUID` encoding

`encode_uuid` writes `Proto.uuid` at the start of the output when it fits. Otherwise it returns
`OutputTooSmall` and the output is unchanged.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Basics

namespace UpWireProtobufCore

set_option linter.unnecessarySimpa false

/-- An atomic encoder outcome for the bytes `chunk`: written at the start of `out` with every other
byte kept, or `OutputTooSmall` with `out` unchanged exactly when they do not fit. -/
def UuidOut (chunk : List UInt8) (out : Slice U8) :
    core.result.Result Usize message.EncodeError × Slice U8 → Prop
  | (.Ok n, out') => n.val = chunk.length ∧ chunk.length ≤ out.length ∧
      out'.length = out.length ∧ Splice out out' 0 chunk
  | (.Err e, out') => e = .OutputTooSmall ∧ out' = out ∧ out.length < chunk.length

theorem encode_uuid_spec (id : up_core.uuid.UUID) (out : Slice U8) :
    uuid.encode_uuid id out ⦃ r => UuidOut (Proto.uuid (absUuid id)) out r ⦄ := by
  unfold uuid.encode_uuid
  obtain ⟨⟨buf, len⟩, hr, h1, _, h3, h4⟩ := ok_of_spec (uuid_message_spec id)
  simp only at h1 h3 h4
  rw [hr]
  simp only [bind_ok, uncurry_apply_pair]
  by_cases hfit : len.val ≤ out.length
  · have hng : ¬ len > Slice.len out := by scalar_tac
    simp only [hng, ↓reduceIte, lift, bind_ok, core.slice.Slice.get,
      core.slice.index.SliceIndexRangeToUsizeSlice.get]
    have hn : len.val ≤ (Array.to_slice buf).length := by
      simp [Array.to_slice, Slice.length]; omega
    simp only [hn, ↓reduceIte, bind_ok]
    have hw := put_bytes_spec out 0#usize
      (Slice.from ((Array.to_slice buf).val.slice 0 len.val) (by scalar_tac)) (by simp)
    have habs : absBytes (Slice.from ((Array.to_slice buf).val.slice 0 len.val) (by scalar_tac)) =
        Proto.uuid (absUuid id) := by
      rw [← h1]
      simp [absBytes, Array.to_slice, List.slice, List.map_take]
    rw [habs] at hw
    step with hw as ⟨o, out1, hr1⟩
    obtain ⟨hl, hc⟩ := hr1
    rw [ite_eq_left (by omega)] at hc
    obtain ⟨⟨n, hn1, hn2⟩, hs⟩ := hc
    simp only at hn1
    subst hn1
    simp only [WP.spec_ok, UuidOut]
    exact ⟨by simpa using hn2, by omega, hl, by simpa using hs⟩
  · have hg : len > Slice.len out := by scalar_tac
    simp only [hg, ↓reduceIte, WP.spec_ok, UuidOut]
    exact ⟨trivial, trivial, by omega⟩

end UpWireProtobufCore

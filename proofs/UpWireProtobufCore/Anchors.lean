-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Scalars

/-!
# Spec anchors for the headline theorems

The headline theorems in `UpWireProtobufCoreAllProofs` state every result in terms of a definition
from the pinned `UPProtocol.Spec.Basics.Proto` module (`readVar`, `readU64`, `readBlock`, `varint`,
`keyValid`, `maxField`, `skipGroups`, `skipFieldValue`, `Bytes`). This file holds the bridge lemmas
from the local vocabulary (`valueRest`, the `GD-1` scanner, the open-group stack) to those
definitions.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Basics.Proto (readU64 readBlock keyValid maxField)

namespace UpWireProtobufCore

/-- Outside start-group, `valueRest` is the pinned `Proto.skipFieldValue`. -/
theorem valueRest_eq_proto (f wt : Nat) (xs : List UInt8) (h3 : wt ≠ 3) :
    valueRest wt xs = UPProtocol.Basics.Proto.skipFieldValue f wt xs := by
  match wt with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => exact absurd rfl h3
  | 4 => rfl
  | 5 => rfl
  | n + 6 => rfl

/-- `valueRest` never consumes a start-group: groups are `skip_group`'s job. -/
theorem valueRest_three (xs : List UInt8) : valueRest 3 xs = none := rfl

/-- The anchored contract shared by `skip_fixed` and `skip_value`. -/
theorem valueRest_anchor {body : Slice U8} {wt : U8} {o : Option Usize}
    (h : o.map (fun n => (absBytes body).drop n.val) = valueRest wt.val (absBytes body)) :
    (∀ field, wt.val ≠ 3 → o.map (fun n => (absBytes body).drop n.val) =
      UPProtocol.Basics.Proto.skipFieldValue field wt.val (absBytes body)) ∧
    (wt.val = 3 → o = none) := by
  refine ⟨fun field h3 => by rw [h, valueRest_eq_proto field _ _ h3], fun h3 => ?_⟩
  rw [h3, valueRest_three] at h
  exact Option.map_eq_none_iff.mp h

/-- Writing slot `d` and keeping the first `d + 1` slots pushes the new value on the stack. -/
theorem push_set {α β : Type} (l : List α) (g : α → β) (d : Nat) (x : α) (h : d < l.length) :
    ((l.set d x).take (d + 1)).reverse.map g = g x :: (l.take d).reverse.map g := by
  have hl : d < (l.set d x).length := by simpa using h
  rw [List.take_succ_eq_append_getElem hl]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.map_cons, List.getElem_set_self, List.take_set_of_le (le_refl d)]

/-- Appending one slot to the taken prefix appends one spec byte. -/
theorem append_set {N : Usize} (buf : Array U8 N) (i : Usize) (b : U8) (h : i.val < N.val) :
    ((buf.val.set i.val b).take (i.val + 1)).map (fun x => UInt8.ofNat x.val) =
      (buf.val.take i.val).map (fun x => UInt8.ofNat x.val) ++ [UInt8.ofNat b.val] := by
  have hl : i.val < (buf.val.set i.val b).length := by simpa using h
  rw [List.take_succ_eq_append_getElem hl]
  simp only [List.map_append, List.getElem_set_self, List.take_set_of_le (le_refl _), List.map_cons,
    List.map_nil]

/-- An error never reports a spec remainder. -/
theorem scanResult_err (L : List UInt8) (e : skip.GroupStackLimit) (rest : List UInt8) :
    scanResult L (.Err e) ≠ some (.remainder rest) := by
  cases e <;> simp [scanResult]

/-- A reserved wire code is undecodable for the pinned spec. -/
theorem skipFieldValue_reserved (f wt : Nat) (xs : List UInt8) (h : 6 ≤ wt) :
    UPProtocol.Basics.Proto.skipFieldValue f wt xs = none := by
  obtain ⟨k, rfl⟩ : ∃ k, wt = k + 6 := ⟨wt - 6, by omega⟩
  rfl

/-- A field number in range and a code below eight form a valid key (`keyValid`). -/
theorem keyValid_of_parts (f c : Nat) (h1 : 1 ≤ f) (h2 : f ≤ maxField) (hc : c < 8) :
    keyValid (f * 8 + c) = true ∧ (f * 8 + c) / 8 = f ∧ (f * 8 + c) % 8 = c := by
  have hd : (f * 8 + c) / 8 = f := by omega
  refine ⟨?_, hd, by omega⟩
  simp only [keyValid, hd, decide_eq_true_eq]
  exact ⟨h1, h2⟩

theorem wireCode_lt (kind : tag.WireType) : wireCode kind < 6 := by
  cases kind <;> simp [wireCode]

end UpWireProtobufCore

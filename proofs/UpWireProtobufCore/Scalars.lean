-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Wire

/-! The typed wire codes and the unsigned scalar width constraint.
Both conversions preserve the raw protobuf values. A malformed varint
and a complete but oversized occurrence remain distinguishable. -/
open Aeneas Aeneas.Std Result
open UPProtocol.Wires.Protobuf (readVar varint)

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
      step with low_u32_spec as ⟨v32, hv32⟩
      have hc : v32.val = v.val := by
        rw [hv32]
        exact Nat.mod_eq_of_lt (by omega)
      simp [uint32Result, h, hc, hn, hlen]

/-- `read_canonical_uint32` rejects overlong/non-canonical encodings as `Malformed`
and canonical values ≥ `2^32` as `OutOfRange`. -/
theorem read_canonical_uint32_spec (bs : Slice U8) :
    varint.read_canonical_uint32 bs ⦃ r =>
      uint32Result (absBytes bs) r =
        ((readVar 5 (absBytes bs)).filter (fun q =>
          (absBytes bs).length - q.2.length = (varint 10 q.1).length)).map
          (fun p => if p.1 < 2 ^ 32 then some p else none) ∧
      ∀ v n, r = .Ok (v, n) →
        0 < n.val ∧ n.val ≤ bs.length ∧ n.val = (varint 10 v.val).length ⦄ := by
  unfold varint.read_canonical_uint32
  step with read_varint_at_most_five_bytes_spec as ⟨o, ho, hb⟩
  rw [← ho]
  cases o with
  | none => simp [uint32Result]
  | some p =>
    obtain ⟨v, n⟩ := p
    obtain ⟨hn, hlen, _⟩ := hb (v, n) rfl
    simp only at hn hlen
    have hdrop : (absBytes bs).length - ((absBytes bs).drop n.val).length = n.val := by
      simp only [List.length_drop, absBytes_length]; omega
    step with write_varint_spec as ⟨arr, minLen, _, _, _, _, hwlen⟩
    simp only [Option.map_some, Option.filter, hdrop]
    by_cases hne : (n != minLen) = true
    · have hneq : n.val ≠ (varint 10 v.val).length := by
        rw [← hwlen]
        intro heq
        have : n = minLen := UScalar.eq_of_val_eq heq
        simp [this] at hne
      simp [hne, hneq, uint32Result]
    · have heq : n.val = (varint 10 v.val).length := by
        rw [← hwlen]; simpa using hne
      simp only [hne, Bool.false_eq_true, ↓reduceIte, heq, decide_true, Option.map_some]
      split
      · have h : ¬ v.val < 4294967296 := by scalar_tac
        simp [uint32Result, h]
      · have h : v.val < 4294967296 := by scalar_tac
        step with low_u32_spec as ⟨v32, hv32⟩
        have hc : v32.val = v.val := by
          rw [hv32]
          exact Nat.mod_eq_of_lt (by omega)
        refine ⟨by simp [uint32Result, hc, heq, h], ?_⟩
        · intro v' n' hvn
          simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hvn
          obtain ⟨rfl, rfl⟩ := hvn
          exact ⟨hn, hlen, by rw [hc, heq]⟩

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
         (UPProtocol.Wires.Protobuf.skipFieldValue field.val wt.val (absBytes bs)).map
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

/-! ## Spec bridge lemmas -/

/-- Outside start-group, `valueRest` is the pinned `Protobuf.skipFieldValue`. -/
theorem valueRest_eq_proto (f wt : Nat) (xs : List UInt8) (h3 : wt ≠ 3) :
    valueRest wt xs = UPProtocol.Wires.Protobuf.skipFieldValue f wt xs := by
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
      UPProtocol.Wires.Protobuf.skipFieldValue field wt.val (absBytes body)) ∧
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
    UPProtocol.Wires.Protobuf.skipFieldValue f wt xs = none := by
  obtain ⟨k, rfl⟩ : ∃ k, wt = k + 6 := ⟨wt - 6, by omega⟩
  rfl

/-- A field number in range and a code below eight form a valid key (`keyValid`). -/
theorem keyValid_of_parts (f c : Nat) (h1 : 1 ≤ f) (h2 : f ≤ UPProtocol.Wires.Protobuf.maxField)
    (hc : c < 8) :
    UPProtocol.Wires.Protobuf.keyValid (f * 8 + c) = true ∧
      (f * 8 + c) / 8 = f ∧ (f * 8 + c) % 8 = c := by
  have hd : (f * 8 + c) / 8 = f := by omega
  refine ⟨?_, hd, by omega⟩
  simp only [UPProtocol.Wires.Protobuf.keyValid, hd, decide_eq_true_eq]
  exact ⟨h1, h2⟩

theorem wireCode_lt (kind : tag.WireType) : wireCode kind < 6 := by
  cases kind <;> simp [wireCode]

end UpWireProtobufCore

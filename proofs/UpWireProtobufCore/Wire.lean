-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Varint
import UpWireProtobufCore.GD1

/-!
# Protobuf wire primitives: keys, length-delimited headers and field
skipping (with the `GD-1` group scanner as a real loop induction)
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Wires.Protobuf (readVar readU64 readBlock keyValid maxField)

namespace UpWireProtobufCore

/-! ## Keys and length-delimited headers -/

@[step]
theorem low_three_bits_spec (v : U64) : tag.low_three_bits v ⦃ r => r.val = v.val % 8 ⦄ := by
  unfold tag.low_three_bits
  have hm : (v &&& 7#u64).val = v.val % 8 := by
    rw [UScalar.val_and, show (7#u64).val = 2 ^ 3 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hlit := u64_to_le_bytes_little (v &&& 7#u64)
  have hlen : (core.num.U64.to_le_bytes (v &&& 7#u64)).val.length = 8 := by simp
  rcases hbytes : (core.num.U64.to_le_bytes (v &&& 7#u64)).val with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [hbytes] at hlen
  rw [hbytes] at hlit
  simp only [List.map_cons, UPProtocol.Wires.Protobuf.little, List.cons.injEq] at hlit
  have hb0 : b0.val = v.val % 8 := by
    have hb := b0.hBounds
    have ht := congrArg UInt8.toNat hlit.1
    simp only [UInt8.toNat_ofNat', hm] at ht
    rw [Nat.mod_eq_of_lt (by simpa [u8_size] using hb)] at ht
    have hlt8 : v.val % 8 < 2 ^ 8 := by omega
    rw [Nat.mod_eq_of_lt hlt8] at ht
    exact ht
  simp only [lift, bind_ok, Array.index_usize, Array.getElem?_Usize_eq, hbytes,
    show (0#usize).val = 0 from rfl, List.getElem?_cons_zero, WP.spec_ok, hb0]

@[step]
theorem u32_to_u64_spec (v : U32) : tag.u32_to_u64 v ⦃ r => r.val = v.val ⦄ := by
  unfold tag.u32_to_u64
  have hlit := u32_to_le_bytes_little v
  have hlen : (core.num.U32.to_le_bytes v).val.length = 4 := by simp
  rcases hbytes : (core.num.U32.to_le_bytes v).val with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩ <;>
    simp [hbytes] at hlen
  rw [hbytes] at hlit
  simp only [List.map_cons, List.map_nil, UPProtocol.Wires.Protobuf.little, List.cons.injEq] at hlit
  obtain ⟨e0, e1, e2, e3, _⟩ := hlit
  have hbv : ∀ (b : U8) (n : Nat), UInt8.ofNat b.val = UInt8.ofNat n → b.val = n % 256 := by
    intro b n h
    have hb := b.hBounds
    have ht := congrArg UInt8.toNat h
    simp only [UInt8.toNat_ofNat'] at ht
    rw [Nat.mod_eq_of_lt (by simpa [u8_size] using hb)] at ht
    simpa using ht
  have hb0 := hbv b0 v.val e0
  have hb1 := hbv b1 (v.val / 256) e1
  have hb2 := hbv b2 (v.val / 256 / 256) e2
  have hb3 := hbv b3 (v.val / 256 / 256 / 256) e3
  simp only [lift, bind_ok, Array.index_usize, Array.getElem?_Usize_eq, hbytes,
    show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
    List.getElem?_cons_zero, List.getElem?_cons_succ, WP.spec_ok]
  rw [u64_from_le_bytes_val, hb0, hb1, hb2, hb3]
  have hvlt : v.val < 2 ^ 32 := by have := v.hBounds; simpa [u32_size] using this
  simp only [show (0#u8).val = 0 from rfl]
  omega

@[step]
theorem u8_to_u64_spec (v : U8) : tag.u8_to_u64 v ⦃ r => r.val = v.val ⦄ := by
  unfold tag.u8_to_u64
  simp only [WP.spec_ok]
  rw [u64_from_le_bytes_val]
  simp only [show (0#u8).val = 0 from rfl]
  omega

theorem max_field_spec : tag.MAX_FIELD ⦃ m => m.val = maxField ⦄ := by
  unfold tag.MAX_FIELD
  step*
  simp [maxField, *, u64_size]

theorem is_valid_field_key_spec (key : U64) : tag.is_valid_field_key key ⦃ b => b = keyValid key.val ⦄ := by
  unfold tag.is_valid_field_key keyValid
  step as ⟨f, hf, _⟩
  have hf' : f.val = key.val / 8 := by rw [hf, Nat.shiftRight_eq_div_pow]
  split
  · rename_i h1
    step with max_field_spec as ⟨m, hm⟩
    have h1' : 1 ≤ key.val / 8 := by rw [← hf']; scalar_tac
    simp only [decide_eq_decide]
    constructor
    · intro h; exact ⟨h1', by rw [← hf', ← hm]; scalar_tac⟩
    · intro ⟨_, h⟩; rw [← hf', ← hm] at h; scalar_tac
  · rename_i h1
    have h1' : ¬ 1 ≤ key.val / 8 := by rw [← hf']; scalar_tac
    simp [h1']

/-- The constructor checks the full key before narrowing either component. -/
theorem from_raw_key_spec (key : U64) :
    tag.WireTag.impl.from_raw_key key ⦃ o =>
      o.map (fun k => (k.field_num.val, k.kind.val, k.raw.val)) =
        if keyValid key.val then some (key.val / 8, key.val % 8, key.val) else none ⦄ := by
  unfold tag.WireTag.impl.from_raw_key
  step with is_valid_field_key_spec as ⟨b, hb⟩
  split
  · rename_i hbt
    have hkv : keyValid key.val = true := by rw [← hb]; exact hbt
    step as ⟨f, hf, _⟩
    have hf' : f.val = key.val / 8 := by rw [hf, Nat.shiftRight_eq_div_pow]
    have hkv' : 1 ≤ key.val / 8 ∧ key.val / 8 ≤ maxField := by simpa [keyValid] using hkv
    step with low_u32_spec as ⟨f32, hf32⟩
    step with low_three_bits_spec as ⟨wt, hwt⟩
    have hfv : f32.val = key.val / 8 := by
      rw [hf32, hf']
      apply Nat.mod_eq_of_lt
      simp only [maxField] at hkv'; omega
    simp [hkv, hfv, hwt]
  · rename_i hbt
    simp [← hb, hbt]

/-- Every valid pair is accepted, including both reserved codes. -/
theorem new_spec (field : U32) (wt : U8) :
    tag.WireTag.impl.new field wt ⦃ o =>
      o.map (fun k => (k.field_num.val, k.kind.val, k.raw.val)) =
        if 1 ≤ field.val ∧ field.val ≤ maxField ∧ wt.val < 8
        then some (field.val, wt.val, field.val * 8 + wt.val) else none ⦄ := by
  unfold tag.WireTag.impl.new
  split
  · have h : ¬ wt.val < 8 := by scalar_tac
    simp [h]
  · have h : wt.val < 8 := by scalar_tac
    step with u32_to_u64_spec as ⟨f64, hf64⟩
    step as ⟨v, hv, _⟩
    step with u8_to_u64_spec as ⟨w64, hw64⟩
    simp only [lift, bind_ok]
    have hs : v.val = field.val * 8 := by
      rw [hv, hf64, Nat.shiftLeft_eq, u64_size]
      have hf := field.hBounds
      simp at hf ⊢
      omega
    step with from_raw_key_spec as ⟨o, ho⟩
    have hraw : (v ||| w64).val = field.val * 8 + wt.val := by
      rw [UScalar.val_or, hw64, hs, Nat.lor_comm,
          show (8 : Nat) = 2 ^ 3 by rfl, or_high wt.val field.val 3 h]
      omega
    rw [ho, hraw]
    have hd : (field.val * 8 + wt.val) / 8 = field.val := by omega
    have hm : (field.val * 8 + wt.val) % 8 = wt.val := by omega
    simp [keyValid, hd, hm, h]

theorem field_number_spec (k : tag.WireTag) :
    tag.WireTag.impl.field_number k ⦃ r => r = k.field_num ⦄ := by
  simp [tag.WireTag.impl.field_number]

theorem wire_type_spec (k : tag.WireTag) :
    tag.WireTag.impl.wire_type k ⦃ r => r = k.kind ⦄ := by
  simp [tag.WireTag.impl.wire_type]

theorem raw_key_spec (k : tag.WireTag) :
    tag.WireTag.impl.raw_key k ⦃ r => r = k.raw ⦄ := by
  simp [tag.WireTag.impl.raw_key]

/-- Decoding preserves the full key and both projections, including reserved codes. -/
theorem read_tag_spec (bs : Slice U8) :
    tag.read_tag bs ⦃ o =>
      o.map (fun p => (p.1.field_num.val * 8 + p.1.kind.val, (absBytes bs).drop p.2.val)) =
        (readVar 5 (absBytes bs)).filter (fun q => keyValid q.1) ∧
      ∀ p ∈ o, p.1.kind.val < 8 ∧ 1 ≤ p.1.field_num.val ∧ p.1.field_num.val ≤ maxField ∧
        p.1.raw.val = p.1.field_num.val * 8 + p.1.kind.val ∧
        0 < p.2.val ∧ p.2.val ≤ bs.length ⦄ := by
  unfold tag.read_tag
  step with read_varint_at_most_five_bytes_spec as ⟨o, ho, hb⟩
  rw [← ho]
  cases o with
  | none => simp
  | some p =>
    obtain ⟨key, n⟩ := p
    obtain ⟨hn0, hnl, _⟩ := hb (key, n) rfl
    simp only [uncurry_apply_pair, Option.map_some]
    step with from_raw_key_spec as ⟨r, hr⟩
    cases r with
    | none =>
      have hk : keyValid key.val = false := by
        cases h : keyValid key.val <;> simp_all
      simp [Option.filter, hk]
    | some k =>
      have hk : keyValid key.val = true := by
        cases h : keyValid key.val <;> simp_all
      simp only [hk, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      have hv : 1 ≤ key.val / 8 ∧ key.val / 8 ≤ maxField := by simpa [keyValid] using hk
      obtain ⟨hf, hw, hraw⟩ := hr
      simp [Option.filter, hk, hf, hw, hraw, hn0, hnl, hv]
      omega

theorem usize_wsub (a b : Usize) (h : b.val ≤ a.val) :
    (core.num.Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [core.num.Usize.wrapping_sub_val_eq]
  have := a.hBounds
  have hs : UScalar.size .Usize = 2 ^ UScalarTy.Usize.numBits := UScalar.size_def _
  rw [hs]
  have : a.val + (2 ^ UScalarTy.Usize.numBits - b.val) = (a.val - b.val) + 2 ^ UScalarTy.Usize.numBits := by
    have := b.hBounds; omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem cast_usize_small (x : U64) (h : x.val < 2 ^ 32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := usize_size_ge
  rw [UScalar.size_def] at this
  omega

/-- `read_length_delimited` is `readBlock`: the header length `h` and body length `n` satisfy
`(bs[h..h+n], bs[h+n..]) = readBlock bs`. -/
theorem read_length_delimited_spec (bs : Slice U8) :
    varint.read_length_delimited bs ⦃ o =>
      o.map (fun p => (((absBytes bs).drop p.1.val).take p.2.val,
        ((absBytes bs).drop p.1.val).drop p.2.val)) = readBlock (absBytes bs) ∧
      ∀ p ∈ o, 0 < p.1.val ∧ p.1.val + p.2.val ≤ bs.length ⦄ := by
  unfold varint.read_length_delimited
  step with read_varint_at_most_five_bytes_spec as ⟨o, ho, hb⟩
  cases o with
  | none =>
    simp only [Option.map_none] at ho
    simp [readBlock, ← ho]
  | some p =>
    obtain ⟨len, hd⟩ := p
    obtain ⟨hh0, hhl, hl35⟩ := hb (len, hd) rfl
    simp only at hh0 hhl hl35
    simp only [Option.map_some] at ho
    have hdl : ((absBytes bs).drop hd.val).length = bs.length - hd.val := by simp
    have hrb : readBlock (absBytes bs) =
        if len.val < 2 ^ 31 ∧ len.val ≤ bs.length - hd.val then
          some (((absBytes bs).drop hd.val).take len.val, ((absBytes bs).drop hd.val).drop len.val)
        else none := by
      simp only [readBlock, ← ho, Option.bind_eq_bind, Option.bind_some, hdl]
    simp only [uncurry_apply_pair]
    split
    · rename_i hbig
      have h31 : ¬ len.val < 2 ^ 31 := by scalar_tac
      have hn : ¬ (len.val < 2 ^ 31 ∧ len.val ≤ bs.length - hd.val) := fun h => h31 h.1
      rw [hrb]
      simp only [hn, ↓reduceIte, WP.spec_ok, Option.map_none]
      simp
    · rename_i hbig
      have h31 : len.val < 2 ^ 31 := by scalar_tac
      simp only [lift, bind_ok]
      step with low_u32_spec as ⟨len32, hlen32⟩
      have hav : (core.num.Usize.wrapping_sub (Slice.len bs) hd).val = bs.length - hd.val :=
        usize_wsub _ _ (by simpa using hhl)
      have hlen32' : len32.val = len.val := by
        rw [hlen32]; exact Nat.mod_eq_of_lt (by omega)
      have hbody : (UScalar.cast .Usize len32).val = len.val := by
        rw [UScalar.cast_val_eq, hlen32']
        apply Nat.mod_eq_of_lt
        have := usize_size_ge
        rw [UScalar.size_def] at this
        omega
      split
      · rename_i hgt
        have hle : ¬ len.val ≤ bs.length - hd.val := by
          have := hgt; rw [gt_iff_lt, UScalar.lt_equiv] at this; omega
        have hn : ¬ (len.val < 2 ^ 31 ∧ len.val ≤ bs.length - hd.val) := fun h => hle h.2
        rw [hrb]
        simp only [hn, ↓reduceIte, WP.spec_ok, Option.map_none]
        simp
      · rename_i hgt
        have hle : len.val ≤ bs.length - hd.val := by
          have := hgt; rw [gt_iff_lt, UScalar.lt_equiv] at this; omega
        rw [hrb]
        simp only [WP.spec_ok, Option.map_some, h31, hle, and_self, ↓reduceIte, hbody,
          Option.mem_def, Option.some.injEq, forall_eq', true_and]
        simp only [Slice.length] at hle hhl ⊢
        omega

/-! ## The `GD-1` group scanner -/

/-- One `GD-1` scanner step after a valid key `(f, wt)` with the remaining input `rest`. -/
def gdStep (F o : Nat) (S : List Nat) (f wt : Nat) (rest : List UInt8) : Option GD1.Scan :=
  match wt with
  | 0 => (readU64 rest).bind fun q => GD1.skipGroups F (o :: S) q.2
  | 1 => if 8 ≤ rest.length then GD1.skipGroups F (o :: S) (rest.drop 8) else none
  | 2 => (readBlock rest).bind fun q => GD1.skipGroups F (o :: S) q.2
  | 3 => if (o :: S).length < GD1.maxDepth then GD1.skipGroups F (f :: o :: S) rest else some .GroupDepthExceeded
  | 4 => if f = o then GD1.skipGroups F S rest else none
  | 5 => if 4 ≤ rest.length then GD1.skipGroups F (o :: S) (rest.drop 4) else none
  | _ => none

theorem skipGroups_step (F o : Nat) (S : List Nat) (xs : List UInt8) :
    GD1.skipGroups (F + 1) (o :: S) xs =
      ((readVar 5 xs).filter (fun q => keyValid q.1)).bind
        (fun q => gdStep F o S (q.1 / 8) (q.1 % 8) q.2) := by
  have hf : (failure : Option Unit) = none := rfl
  rw [GD1.skipGroups]
  cases hv : readVar 5 xs with
  | none => simp
  | some q =>
    obtain ⟨key, rest⟩ := q
    by_cases hk : keyValid key = true
    · simp only [hk, Option.bind_eq_bind, Option.bind_some, Option.filter, ↓reduceIte, guard,
        Option.pure_def, gdStep]
      generalize key % 8 = wt
      match wt with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | 4 => rfl
      | 5 => rfl
      | n + 6 => rfl
    · simp [hk, guard, Option.filter]

theorem readVar_shorter : ∀ (k : Nat) (L : List UInt8) (n : Nat) (rest : List UInt8),
    readVar k L = some (n, rest) → rest.length < L.length := by
  intro k
  induction k with
  | zero => intro L n rest h; simp [readVar_zero] at h
  | succ k ih =>
    intro L n rest h
    cases L with
    | nil => simp [readVar_nil] at h
    | cons x xs =>
      rw [readVar_cons] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; simp
      · cases hq : readVar k xs with
        | none => simp [hq] at h
        | some q =>
          simp only [hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          have := ih xs q.1 q.2 (by rw [hq])
          rw [← h.2]; simp; omega

/-- The open-group stack held in the first `depth` slots, innermost first. -/
def stackOf (opn : Array U32 64#usize) (depth : Nat) : List Nat :=
  ((opn.val.take depth).reverse).map (·.val)

theorem absBytes_drop (s : Slice U8) (i : Usize) : absBytes (s.drop i) = (absBytes s).drop i.val := by
  simp [absBytes, Slice.drop, List.map_drop]

theorem slice_drop_length {α} (s : Slice α) (i : Usize) : (s.drop i).length = s.length - i.val := by
  simp [Slice.drop, Slice.length]

theorem get_from (s : Slice U8) (i : Usize) (h : i.val ≤ s.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s { start := i } =
      ok (some (s.drop i)) := by
  simp only [core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  have : i ≤ Slice.length s := by scalar_tac
  simp [this]

theorem stackOf_succ (opn : Array U32 64#usize) (d : Nat) (h : d < 64) :
    stackOf opn (d + 1) = (opn.val[d]'(by simp; omega)).val :: stackOf opn d := by
  unfold stackOf
  rw [List.take_succ_eq_append_getElem (show d < opn.val.length by simp; omega)]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.map_cons]

theorem stackOf_set (opn : Array U32 64#usize) (d : Nat) (x : U32) (h : d < 64) :
    (((opn.val.set d x).take (d + 1)).reverse.map (·.val)) = x.val :: stackOf opn d := by
  unfold stackOf
  have hl : d < (opn.val.set d x).length := by simp; omega
  rw [List.take_succ_eq_append_getElem hl]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.map_cons, List.getElem_set_self, List.take_set_of_le (le_refl d)]

theorem stackOf_length (opn : Array U32 64#usize) (d : Nat) (h : d ≤ 64) :
    (stackOf opn d).length = d := by
  simp [stackOf]; omega

theorem skip_group_loop_unfold (bs : Slice U8) (opn : Array U32 64#usize) (depth pos : Usize) :
    skip.skip_group_loop bs opn depth pos =
      (do let r ← skip.skip_group_loop.body bs opn depth pos
          match r with
          | ControlFlow.cont (o, d, p) => skip.skip_group_loop bs o d p
          | ControlFlow.done x => ok x) := by
  rw [skip.skip_group_loop, loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨o, d, p⟩ | x <;> rfl

abbrev SkipResult := core.result.Result Usize skip.GroupStackLimit

/-- Errors are deliberately distinguished, including when the frozen unbounded
    scanner would have rejected a later malformed key. -/
def scanResult (L : List UInt8) : SkipResult → Option GD1.Scan
  | .Err .Malformed => none
  | .Err .GroupDepthExceeded => some .GroupDepthExceeded
  | .Ok p => some (.remainder (L.drop p.val))

/-- Agreement of a Rust consumed count with a spec remainder over the same input. -/
def GroupAgree (L : List UInt8) (pos : Nat) (r : SkipResult) (q : Option GD1.Scan) : Prop :=
  scanResult L r = q ∧ ∀ p, r = .Ok p → pos < p.val ∧ p.val ≤ L.length

theorem GroupAgree_mono {L : List UInt8} {pos pos1 : Nat} {r : SkipResult} {q : Option GD1.Scan}
    (h : GroupAgree L pos1 r q) (hp : pos < pos1) : GroupAgree L pos r q :=
  ⟨h.1, fun p hm => ⟨by have := (h.2 p hm).1; omega, (h.2 p hm).2⟩⟩

theorem GroupAgree_none (L : List UInt8) (pos : Nat) : GroupAgree L pos (.Err .Malformed) none :=
  ⟨rfl, fun p hp => by simp at hp⟩

/-! ## Non-group bodies (`skip_fixed`, `skip_value`) -/

/-- A Rust `u8` that is not the constant `c` has a value other than `c`'s. -/
theorem u8_val_ne {x c : U8} {n : Nat} (hc : c.val = n) (h : ¬ x = c) : x.val ≠ n := by
  intro hx; exact h (UScalar.eq_of_val_eq (by rw [hx, hc]))

/-- The input left after one body that is not a group delimiter (`skipFieldValue` for wire
codes 0, 1, 2 and 5); `none` for codes 3 and 4, the reserved codes and malformed bodies. -/
def valueRest (wt : Nat) (rest : List UInt8) : Option (List UInt8) :=
  match wt with
  | 0 => (readU64 rest).map (·.2)
  | 1 => if 8 ≤ rest.length then some (rest.drop 8) else none
  | 2 => (readBlock rest).map (·.2)
  | 5 => if 4 ≤ rest.length then some (rest.drop 4) else none
  | _ => none

theorem valueRest_none (wt : Nat) (xs : List UInt8) (h0 : wt ≠ 0) (h1 : wt ≠ 1) (h2 : wt ≠ 2)
    (h5 : wt ≠ 5) : valueRest wt xs = none := by
  unfold valueRest; split <;> simp_all

/-- A non-group scanner step is `valueRest` followed by the rest of the scan. -/
theorem gdStep_value (F o : Nat) (S : List Nat) (f wt : Nat) (rest : List UInt8) (h3 : wt ≠ 3)
    (h4 : wt ≠ 4) : gdStep F o S f wt rest = (valueRest wt rest).bind (GD1.skipGroups F (o :: S)) := by
  match wt with
  | 0 => simp only [gdStep, valueRest]; cases readU64 rest <;> rfl
  | 1 => simp only [gdStep, valueRest]; by_cases hl : 8 ≤ rest.length <;> simp [hl]
  | 2 => simp only [gdStep, valueRest]; cases readBlock rest <;> rfl
  | 3 => exact absurd rfl h3
  | 4 => exact absurd rfl h4
  | 5 => simp only [gdStep, valueRest]; by_cases hl : 4 ≤ rest.length <;> simp [hl]
  | n + 6 => rfl

/-- Outside start-group, `skipFieldValue` is `valueRest`. -/
theorem skipFieldValue_value (f wt : Nat) (xs : List UInt8) (h3 : wt ≠ 3) :
    GD1.skipFieldValue f wt xs = (valueRest wt xs).map GD1.Scan.remainder := by
  match wt with
  | 0 => simp only [GD1.skipFieldValue, valueRest]; cases readU64 xs <;> rfl
  | 1 => simp only [GD1.skipFieldValue, valueRest]; by_cases hl : 8 ≤ xs.length <;> simp [hl]
  | 2 => simp only [GD1.skipFieldValue, valueRest]; cases readBlock xs <;> rfl
  | 3 => exact absurd rfl h3
  | 4 => rfl
  | 5 => simp only [GD1.skipFieldValue, valueRest]; by_cases hl : 4 ≤ xs.length <;> simp [hl]
  | n + 6 => rfl

/-- `skip_fixed` is `valueRest` for every code other than 0 and 2. -/
theorem skip_fixed_spec (wt : U8) (body : Slice U8) (h0 : wt.val ≠ 0) (h2 : wt.val ≠ 2) :
    skip.skip_fixed wt body ⦃ o =>
      o.map (fun n => (absBytes body).drop n.val) = valueRest wt.val (absBytes body) ∧
      ∀ n ∈ o, n.val ≤ body.length ⦄ := by
  unfold skip.skip_fixed
  split
  · rename_i h1
    have hv : wt.val = 1 := by rw [h1]; rfl
    rw [hv]
    simp only [valueRest, absBytes_length]
    split
    · have : 8 ≤ body.length := by scalar_tac
      simp [this]
    · have : ¬ 8 ≤ body.length := by scalar_tac
      simp [this]
  · rename_i h1
    split
    · rename_i h5
      have hv : wt.val = 5 := by rw [h5]; rfl
      rw [hv]
      simp only [valueRest, absBytes_length]
      split
      · have : 4 ≤ body.length := by scalar_tac
        simp [this]
      · have : ¬ 4 ≤ body.length := by scalar_tac
        simp [this]
    · rename_i h5
      rw [valueRest_none _ _ h0 (u8_val_ne rfl h1) h2 (u8_val_ne rfl h5)]
      simp

/-- `skip_value` is `valueRest`: the consumed count leaves exactly the spec's remainder. -/
theorem skip_value_spec (wt : U8) (body : Slice U8) :
    skip.skip_value wt body ⦃ o =>
      o.map (fun n => (absBytes body).drop n.val) = valueRest wt.val (absBytes body) ∧
      ∀ n ∈ o, n.val ≤ body.length ⦄ := by
  unfold skip.skip_value
  split
  · rename_i h0
    have hv : wt.val = 0 := by rw [h0]; rfl
    rw [hv]
    simp only [valueRest]
    step with read_varint_spec as ⟨o, ho, hb⟩
    cases o with
    | none =>
      simp only [WP.spec_ok, Option.map_none] at ho ⊢
      refine ⟨by rw [← ho]; rfl, fun n hn => by simp at hn⟩
    | some q =>
      obtain ⟨v, n⟩ := q
      obtain ⟨_, hnl⟩ := hb (v, n) rfl
      simp only [Option.map_some] at ho
      simp only [uncurry_apply_pair, WP.spec_ok]
      constructor
      · rw [← ho]; rfl
      · intro m hm
        simp only [Option.mem_def, Option.some.injEq] at hm
        subst hm; exact hnl
  · rename_i h0
    split
    · rename_i h2
      have hv : wt.val = 2 := by rw [h2]; rfl
      rw [hv]
      simp only [valueRest]
      step with read_length_delimited_spec as ⟨o, ho, hb⟩
      cases o with
      | none =>
        simp only [WP.spec_ok, Option.map_none] at ho ⊢
        refine ⟨by rw [← ho]; rfl, fun n hn => by simp at hn⟩
      | some q =>
        obtain ⟨h, n⟩ := q
        obtain ⟨_, hhn⟩ := hb (h, n) rfl
        simp only at hhn
        simp only [Option.map_some] at ho
        simp only [uncurry_apply_pair, lift, bind_ok, WP.spec_ok, Option.map_some]
        have hsk : (core.num.Usize.wrapping_add h n).val = h.val + n.val :=
          usize_wadd _ _ (by have := slice_len_le_max body; omega)
        refine ⟨?_, fun m hm => ?_⟩
        · rw [← ho]; simp only [Option.map_some, hsk, List.drop_drop]
        · simp only [Option.mem_def, Option.some.injEq] at hm
          subst hm; rw [hsk]; exact hhn
    · rename_i h2
      exact skip_fixed_spec wt body (u8_val_ne rfl h0) (u8_val_ne rfl h2)

theorem skip_group_loop_spec (bs : Slice U8) :
    ∀ (t : Nat) (opn : Array U32 64#usize) (depth pos : Usize) (F : Nat),
      bs.length - pos.val = t → pos.val ≤ bs.length → 1 ≤ depth.val → depth.val ≤ 64 →
      bs.length - pos.val ≤ F →
      skip.skip_group_loop bs opn depth pos ⦃ r =>
        GroupAgree (absBytes bs) pos.val r
          (GD1.skipGroups F (stackOf opn depth.val) ((absBytes bs).drop pos.val)) ⦄ := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro opn depth pos F ht hpos hd1 hd64 hF
  rw [skip_group_loop_unfold]
  unfold skip.skip_group_loop.body
  rw [get_from bs pos hpos]
  simp only [bind_ok]
  have hstk : stackOf opn depth.val =
      (opn.val[depth.val - 1]'(by simp; omega)).val :: stackOf opn (depth.val - 1) := by
    have := stackOf_succ opn (depth.val - 1) (by omega)
    rwa [show depth.val - 1 + 1 = depth.val by omega] at this
  rw [hstk]
  set L := absBytes bs with hL
  step with read_tag_spec as ⟨o1, ho1, hb1⟩
  rw [absBytes_drop] at ho1
  cases o1 with
  | none =>
    simp only [bind_ok, WP.spec_ok, GroupAgree]
    refine ⟨?_, fun p hp => by simp at hp⟩
    simp only [scanResult]
    cases F with
    | zero => simp [GD1.skipGroups]
    | succ F => rw [skipGroups_step, ← ho1]; simp
  | some p =>
    obtain ⟨tag, kl⟩ := p
    obtain ⟨hwt8, hf1, hfmax, _, hkl0, hkll⟩ := hb1 (tag, kl) rfl
    simp only at hwt8 hf1 hfmax hkl0 hkll
    have hkll' : kl.val ≤ bs.length - pos.val := by rw [slice_drop_length] at hkll; exact hkll
    simp only [Option.map_some] at ho1
    -- the spec takes one step: fuel is positive because the key consumed input
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have hspec : GD1.skipGroups (F' + 1)
        ((opn.val[depth.val - 1]'(by simp; omega)).val :: stackOf opn (depth.val - 1))
        (L.drop pos.val) =
        gdStep F' (opn.val[depth.val - 1]'(by simp; omega)).val (stackOf opn (depth.val - 1))
          tag.field_num.val tag.kind.val ((L.drop pos.val).drop kl.val) := by
      rw [skipGroups_step, ← ho1]
      simp only [Option.bind_some]
      congr 1 <;> omega
    rw [hspec]
    simp only [uncurry_apply_pair]
    rw [get_from _ kl hkll]
    simp only [bind_ok, UpWireProtobufCore.tag.WireTag.impl.wire_type,
      UpWireProtobufCore.tag.WireTag.impl.field_number]
    have hrest : absBytes ((bs.drop pos).drop kl) = (L.drop pos.val).drop kl.val := by
      rw [absBytes_drop, absBytes_drop]
    have hpk : pos.val + kl.val ≤ bs.length := by omega
    have hwadd : (core.num.Usize.wrapping_add pos kl).val = pos.val + kl.val :=
      usize_wadd _ _ (by have := slice_len_le_max bs; omega)
    have hdrop2 : (L.drop pos.val).drop kl.val = L.drop (pos.val + kl.val) := by
      simp [List.drop_drop]
    split
    · rename_i hw3
      have hv : tag.kind.val = 3 := by rw [hw3]; rfl
      rw [hv]; simp only [gdStep]
      have hmax : skip.MAX_GROUP_DEPTH = 64#usize := by unfold skip.MAX_GROUP_DEPTH; rfl
      rw [hmax, ← hstk, stackOf_length opn depth.val hd64]
      by_cases h64 : depth.val < 64
      · have hc : ¬ (depth ≥ 64#usize) := by scalar_tac
        simp only [hc, ↓reduceIte, show depth.val < GD1.maxDepth by simpa [GD1.maxDepth] using h64]
        step with store_field_spec as ⟨o1, ho1⟩
        simp only [lift, bind_ok]
        have hd1v : (core.num.Usize.wrapping_add depth 1#usize).val = depth.val + 1 :=
          usize_wadd_small _ _ (by simp; omega)
        have hd0 : ¬ (core.num.Usize.wrapping_add depth 1#usize = 0#usize) := by
          intro h; have := congrArg (·.val) h; simp only [hd1v] at this; simp at this
        simp only [hd0, ↓reduceIte, bind_ok]
        have hpos1v : (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add pos kl) 0#usize).val =
            pos.val + kl.val := by
          rw [usize_wadd _ _ (by rw [hwadd]; have := slice_len_le_max bs; simp; omega), hwadd]; simp
        have := ih (bs.length - (pos.val + kl.val)) (by omega) o1
          (core.num.Usize.wrapping_add depth 1#usize)
          (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add pos kl) 0#usize) F'
          (by rw [hpos1v]) (by rw [hpos1v]; omega) (by rw [hd1v]; omega) (by rw [hd1v]; omega)
          (by rw [hpos1v]; omega)
        rw [hpos1v, hd1v] at this
        have hso : stackOf o1 (depth.val + 1) = tag.field_num.val :: stackOf opn depth.val := by
          unfold stackOf; rw [ho1]; exact stackOf_set opn depth.val tag.field_num h64
        rw [hso] at this
        apply WP.spec_mono this
        intro r hr
        refine GroupAgree_mono ?_ (show pos.val < pos.val + kl.val by omega)
        convert hr using 2
      · have hc : depth ≥ 64#usize := by scalar_tac
        have hn : ¬ depth.val < GD1.maxDepth := by simpa [GD1.maxDepth] using h64
        simp only [hc, ↓reduceIte, bind_ok, WP.spec_ok, hn]
        exact ⟨rfl, fun p hp => by cases hp⟩
    · rename_i hw3
      split
      · rename_i hw4
        have hv : tag.kind.val = 4 := by rw [hw4]; rfl
        rw [hv]; simp only [gdStep]
        simp only [lift, bind_ok]
        have htop : (core.num.Usize.wrapping_sub depth 1#usize).val = depth.val - 1 :=
          usize_wsub _ _ (by simp; omega)
        simp only [core.slice.Slice.get,
          core.slice.index.Usize.get, bind_ok, Slice.getElem?_Usize_eq, Array.to_slice, Slice.from_val]
        have hlt : (core.num.Usize.wrapping_sub depth 1#usize).val < opn.val.length := by
          rw [htop]; simp; omega
        rw [List.getElem?_eq_getElem hlt]
        simp only
        have hel : opn.val[(core.num.Usize.wrapping_sub depth 1#usize).val]'hlt =
            opn.val[depth.val - 1]'(by simp; omega) := by simp only [htop]
        rw [hel]
        by_cases hfe : (opn.val[depth.val - 1]'(by simp; omega)) = tag.field_num
        · have hfe' : tag.field_num.val = (opn.val[depth.val - 1]'(by simp; omega)).val := by rw [hfe]
          simp only [hfe, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hfe']
          have hpos1v : (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add pos kl) 0#usize).val =
              pos.val + kl.val := by
            rw [usize_wadd _ _ (by rw [hwadd]; have := slice_len_le_max bs; simp; omega), hwadd]; simp
          by_cases ht0 : depth.val = 1
          · have hc : core.num.Usize.wrapping_sub depth 1#usize = 0#usize := by
              apply UScalar.eq_of_val_eq; rw [htop]; simp; omega
            simp only [hc, ↓reduceIte]
            rw [ht0]
            simp only [Nat.sub_self, stackOf, List.take_zero, List.reverse_nil, List.map_nil,
              GD1.skipGroups]
            unfold GroupAgree
            simp only [bind_ok, WP.spec_ok]
            refine ⟨by simp only [scanResult, hpos1v, hdrop2], fun p hp => ?_⟩
            simp only [core.result.Result.Ok.injEq] at hp
            subst hp
            refine ⟨by rw [hpos1v]; omega, by rw [hpos1v, hL, absBytes_length]; omega⟩
          · have hc : ¬ (core.num.Usize.wrapping_sub depth 1#usize = 0#usize) := by
              intro h; have := congrArg (·.val) h; simp only [htop] at this; simp at this; omega
            simp only [hc, ↓reduceIte, bind_ok]
            have := ih (bs.length - (pos.val + kl.val)) (by omega) opn
              (core.num.Usize.wrapping_sub depth 1#usize)
              (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add pos kl) 0#usize) F'
              (by rw [hpos1v]) (by rw [hpos1v]; omega) (by rw [htop]; omega) (by rw [htop]; omega)
              (by rw [hpos1v]; omega)
            rw [hpos1v, htop] at this
            apply WP.spec_mono this
            intro r hr
            refine GroupAgree_mono ?_ (show pos.val < pos.val + kl.val by omega)
            convert hr using 2
        · have hfe' : ¬ tag.field_num.val = (opn.val[depth.val - 1]'(by simp; omega)).val := by
            intro h; apply hfe; exact (UScalar.eq_of_val_eq h).symm
          have hb : ((opn.val[depth.val - 1]'(by simp; omega)) != tag.field_num) = true := by
            simp [bne_iff_ne, hfe]
          simp only [hb, ↓reduceIte, bind_ok, WP.spec_ok, hfe']
          exact GroupAgree_none _ _
      · rename_i hw4
        have h3 : tag.kind.val ≠ 3 := u8_val_ne rfl hw3
        have h4 : tag.kind.val ≠ 4 := u8_val_ne rfl hw4
        rw [gdStep_value _ _ _ _ _ _ h3 h4]
        step with skip_value_spec as ⟨o3, ho3, hb3⟩
        rw [hrest] at ho3
        cases o3 with
        | none =>
          simp only [bind_ok, WP.spec_ok]
          simp only [Option.map_none] at ho3
          rw [← ho3]; exact GroupAgree_none _ _
        | some n =>
          have hnl := hb3 n rfl
          rw [slice_drop_length, slice_drop_length] at hnl
          simp only [Option.map_some] at ho3
          rw [← ho3, Option.bind_some]
          simp only [lift, bind_ok]
          have hd0 : ¬ (depth = 0#usize) := by scalar_tac
          simp only [hd0, ↓reduceIte, bind_ok]
          have hpos1v : (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add pos kl) n).val =
              pos.val + kl.val + n.val := by
            rw [usize_wadd _ _ (by rw [hwadd]; have := slice_len_le_max bs; omega), hwadd]
          have := ih (bs.length - (pos.val + kl.val + n.val)) (by omega) opn depth
            (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add pos kl) n) F'
            (by rw [hpos1v]) (by rw [hpos1v]; omega) hd1 hd64 (by rw [hpos1v]; omega)
          rw [hpos1v, hstk] at this
          apply WP.spec_mono this
          intro r hr
          refine GroupAgree_mono ?_ (show pos.val < pos.val + kl.val + n.val by omega)
          convert hr using 2
          simp only [List.drop_drop, Nat.add_assoc]

/-- `skip_group` is the `GD-1` scanner `skipGroups len [field]`: the consumed count `p` leaves
exactly the spec's remainder, and covers at least the closing key. -/
theorem skip_group_spec (field : U32) (bs : Slice U8) :
    skip.skip_group field bs ⦃ r =>
      scanResult (absBytes bs) r =
        GD1.skipGroups bs.length [field.val] (absBytes bs) ∧
      ∀ p, r = .Ok p → 0 < p.val ∧ p.val ≤ bs.length ⦄ := by
  unfold skip.skip_group
  have h := skip_group_loop_spec bs _ (Array.repeat 64#usize field) 1#usize 0#usize bs.length rfl
    (by simp) (by simp) (by simp) (by simp)
  have hs : stackOf (Array.repeat 64#usize field) (1#usize).val = [field.val] := by
    simp [stackOf, Array.repeat]
  rw [hs] at h
  simp only [show (0#usize).val = 0 by simp, List.drop_zero] at h
  apply WP.spec_mono h
  intro r ⟨h1, h2⟩
  exact ⟨h1, fun p hp => ⟨(h2 p hp).1, by simpa using (h2 p hp).2⟩⟩

/-- `skip_field` is `skipFieldValue` over the `GD-1` scanner. -/
theorem skip_field_spec (field : U32) (wt : U8) (bs : Slice U8) :
    skip.skip_field field wt bs ⦃ r =>
      scanResult (absBytes bs) r = GD1.skipFieldValue field.val wt.val (absBytes bs) ∧
      ∀ p, r = .Ok p → p.val ≤ bs.length ⦄ := by
  unfold skip.skip_field
  split
  · rename_i hw3
    have hv : wt.val = 3 := by rw [hw3]; rfl
    rw [hv]
    simp only [GD1.skipFieldValue, absBytes_length]
    have := skip_group_spec field bs
    apply WP.spec_mono this
    intro r ⟨h1, h2⟩
    exact ⟨h1, fun p hp => (h2 p hp).2⟩
  · rename_i hw3
    rw [skipFieldValue_value _ _ _ (u8_val_ne rfl hw3)]
    step with skip_value_spec as ⟨o, ho, hb⟩
    cases o with
    | none =>
      simp only [WP.spec_ok, Option.map_none] at ho ⊢
      refine ⟨by rw [← ho]; rfl, fun p hp => by simp at hp⟩
    | some n =>
      simp only [Option.map_some] at ho
      simp only [WP.spec_ok]
      refine ⟨by rw [← ho]; rfl, fun p hp => ?_⟩
      simp only [core.result.Result.Ok.injEq] at hp
      subst hp
      exact hb n rfl

end UpWireProtobufCore

-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Bytes8
import UPProtocol.Spec.Wires.Protobuf

/-!
# Varints: `read_bounded_varint` refines `Proto.readVar k` (`k ≤ 10`), `read_varint` refines
`Proto.readU64` exactly, `read_varint_at_most_five_bytes` refines `Proto.readVar 5` exactly, and `write_varint`
refines `Proto.varint 10`

Both loops are proved by induction over the Aeneas `loop` fixpoint.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Wires.Protobuf (readVar readU64 varint)

namespace UpWireProtobufCore

theorem readVar_nil (n : Nat) : readVar n [] = none := by cases n <;> rfl

theorem readVar_zero (xs : List UInt8) : readVar 0 xs = none := by cases xs <;> rfl

theorem readVar_cons (n : Nat) (x : UInt8) (xs : List UInt8) :
    readVar (n + 1) (x :: xs) =
      if x.toNat < 128 then some (x.toNat, xs)
      else (readVar n xs).map fun q => (x.toNat - 128 + 128 * q.1, q.2) := by
  rw [readVar]

theorem map_ext {α β : Type} {f g : α → β} (h : ∀ q, f q = g q) (o : Option α) :
    o.map f = o.map g := by
  cases o <;> simp [h]

/-- The spec's remaining work from cursor `i`, shifted by the already-consumed value `S`. -/
def specTail (k : Nat) (L : List UInt8) (i S : Nat) : Option (Nat × List UInt8) :=
  (readVar (k - i) (L.drop i)).map (fun q => (S + 128 ^ i * q.1, q.2))

theorem specTail_step (k : Nat) (L : List UInt8) (i S : Nat) (hik : i < k) (hin : i < L.length) :
    specTail k L i S =
      if (L[i]'hin).toNat < 128 then some (S + 128 ^ i * (L[i]'hin).toNat, L.drop (i + 1))
      else specTail k L (i + 1) (S + 128 ^ i * ((L[i]'hin).toNat - 128)) := by
  unfold specTail
  rw [List.drop_eq_getElem_cons hin]
  have hk : k - i = (k - (i + 1)) + 1 := by omega
  rw [hk, readVar_cons]
  split
  · simp
  · rw [Option.map_map]
    apply map_ext
    intro q
    simp only [Function.comp, Prod.mk.injEq, and_true]
    rw [Nat.pow_succ]; ring

theorem specTail_none_k (k : Nat) (L : List UInt8) (i S : Nat) (h : k ≤ i) :
    specTail k L i S = none := by
  simp only [specTail, show k - i = 0 by omega, readVar_zero, Option.map_none]

theorem specTail_none_len (k : Nat) (L : List UInt8) (i S : Nat) (h : L.length ≤ i) :
    specTail k L i S = none := by
  simp [specTail, List.drop_eq_nil_of_le h, readVar_nil]

/-- Every value the spec can still produce from cursor `i` is at least `S`. -/
theorem specTail_ge (k : Nat) (L : List UInt8) (i S : Nat) :
    ∀ n rest, specTail k L i S = some (n, rest) → S ≤ n := by
  intro n rest h
  unfold specTail at h
  cases hq : readVar (k - i) (L.drop i) with
  | none => simp [hq] at h
  | some q =>
    simp only [hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    omega

/-- Rust `Option<(u64, usize)>` against a spec `readVar` tail: `Some (v, p)` is exactly the spec
value with the rest of the input at cursor `p` (`0 < p ≤ len`, so `drop` cannot saturate); `None`
means the spec refuses or its value does not fit in 64 bits. -/
def VarAgree (L : List UInt8) (r : Option (U64 × Usize)) (q : Option (Nat × List UInt8)) : Prop :=
  match r with
  | some (v, p) => q = some (v.val, L.drop p.val) ∧ 0 < p.val ∧ p.val ≤ L.length
  | none => ∀ n rest, q = some (n, rest) → 2 ^ 64 ≤ n

theorem VarAgree_none {L : List UInt8} {q : Option (Nat × List UInt8)}
    (h : ∀ n rest, q = some (n, rest) → 2 ^ 64 ≤ n) : VarAgree L none q := h

theorem read_bounded_varint_loop_unfold (bs : Slice U8) (k : Usize) (value : U64) (shift : U32)
    (i : Usize) :
    varint.read_bounded_varint_loop bs k value shift i =
      (do let r ← varint.read_bounded_varint_loop.body bs k value shift i
          match r with
          | ControlFlow.cont (a, s, j) => varint.read_bounded_varint_loop bs k a s j
          | ControlFlow.done x => ok x) := by
  rw [varint.read_bounded_varint_loop, loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨a, s, j⟩ | x <;> rfl

theorem wrapping_shl_val (g : U64) (s : U32) (hs : s.val < 64) :
    (core.num.U64.wrapping_shl g s).val = (g.val * 2 ^ s.val) % 2 ^ 64 := by
  have h1 : (core.num.U64.wrapping_shl g s).val = (core.num.U64.wrapping_shl g s).bv.toNat := rfl
  rw [h1, core.num.U64.wrapping_shl_bv_eq]
  have h2 : (g.bv.shiftLeft (s.val % 64)) = g.bv <<< (s.val % 64) := rfl
  rw [h2, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt hs, Nat.shiftLeft_eq]
  rfl

theorem or_high (S g s : Nat) (hS : S < 2 ^ s) : S ||| (g * 2 ^ s) = S + 2 ^ s * g := by
  rw [Nat.lor_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hS]; ring

theorem read_bounded_varint_loop_spec (bs : Slice U8) (k : Usize) (hk : k.val ≤ 10) :
    ∀ (t : Nat) (i : Usize) (value : U64) (shift : U32),
      bs.length - i.val = t → i.val ≤ k.val → i.val ≤ bs.length →
      shift.val = 7 * i.val → value.val < 128 ^ i.val →
      varint.read_bounded_varint_loop bs k value shift i
        ⦃ r => VarAgree (absBytes bs) r (specTail k.val (absBytes bs) i.val value.val) ⦄ := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro i value shift ht hik hin hsh hval
  rw [read_bounded_varint_loop_unfold]
  unfold varint.read_bounded_varint_loop.body
  by_cases hki : i < k
  · simp only [hki, ↓reduceIte]
    simp only [core.slice.Slice.get,
      core.slice.index.Usize.get, bind_ok, Slice.getElem?_Usize_eq]
    by_cases hn : i.val < bs.length
    · have hlt : i.val < bs.val.length := by simpa [Slice.length] using hn
      rw [List.getElem?_eq_getElem hlt]
      simp only [lift, bind_ok]
      set x := bs.val[i.val] with hx
      have hxL : x.val = ((absBytes bs)[i.val]'(by simpa using hn)).toNat := by
        rw [absBytes_getElem_toNat bs i.val hn]
      have hxb : x.val < 256 := by scalar_tac
      set g := core.convert.num.FromU64U8.from (x &&& 127#u8) with hgdef
      have hg : g.val = x.val % 128 := by
        rw [hgdef, core.convert.num.FromU64U8.from_val_eq, UScalar.val_and]
        have : (127#u8).val = 2 ^ 7 - 1 := by rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]
      have hspec := specTail_step k.val (absBytes bs) i.val value.val (by scalar_tac)
        (by simpa using hn)
      rw [← hxL] at hspec
      have hi9 : i.val ≤ 9 := by scalar_tac
      by_cases h63 : shift = 63#u32
      · have hi : i.val = 9 := by scalar_tac
        simp only [show (shift = 63#u32) = True from eq_true h63, ↓reduceIte]
        by_cases hg1 : g > 1#u64
        · simp only [hg1, ↓reduceIte, bind_ok, WP.spec_ok]
          apply VarAgree_none
          intro n rest hq
          rw [hspec] at hq
          have hg2 : 2 ≤ x.val % 128 := by rw [← hg]; scalar_tac
          have hp : (128 : Nat) ^ 9 * 2 = 2 ^ 64 := by norm_num
          split at hq
          · simp only [Option.some.injEq, Prod.mk.injEq] at hq
            rw [hi] at hq
            have : x.val % 128 = x.val := Nat.mod_eq_of_lt (by assumption)
            nlinarith
          · have := specTail_ge _ _ _ _ n rest hq
            rw [hi] at this
            have : x.val - 128 = x.val % 128 := by omega
            nlinarith
        · simp only [hg1, ↓reduceIte]
          have hsv : shift.val < 64 := by omega
          have hfit : g.val * 2 ^ (7 * i.val) < 2 ^ 64 := by
            have h1 : g.val ≤ 1 := by scalar_tac
            rw [hi]; norm_num; omega
          have hv1 : (value ||| core.num.U64.wrapping_shl g shift).val =
              value.val + 128 ^ i.val * g.val := by
            have h2pow : (2 : Nat) ^ (7 * i.val) = 128 ^ i.val := by rw [Nat.pow_mul]
            rw [UScalar.val_or, wrapping_shl_val g shift hsv, hsh, Nat.mod_eq_of_lt hfit,
              or_high _ _ _ (by rw [h2pow]; exact hval), h2pow]
          have hj : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
            rw [core.num.Usize.wrapping_add_val_eq]
            apply Nat.mod_eq_of_lt
            have := bs.property; simp [Usize.size] at *; scalar_tac
          have hs7 : (core.num.U32.wrapping_add shift 7#u32).val = shift.val + 7 := by
            rw [core.num.U32.wrapping_add_val_eq, UScalar.size_UScalarTyU32, u32_size]
            apply Nat.mod_eq_of_lt; simp; omega
          by_cases hx128 : x < 128#u8
          · have hxv : x.val < 128 := by scalar_tac
            simp only [hx128, ↓reduceIte, bind_ok, WP.spec_ok, VarAgree]
            rw [hspec]
            simp only [hxv, ↓reduceIte, hv1, hj, hg, Nat.mod_eq_of_lt hxv]
            exact ⟨by simp, by omega, by simp; omega⟩
          · have hxv : ¬ x.val < 128 := by scalar_tac
            simp only [hx128, ↓reduceIte, bind_ok]
            rw [hspec]
            simp only [hxv, ↓reduceIte]
            have hgx : g.val = x.val - 128 := by rw [hg]; omega
            have hlt : bs.length - (core.num.Usize.wrapping_add i 1#usize).val < t := by omega
            have := ih _ hlt (core.num.Usize.wrapping_add i 1#usize)
              (value ||| core.num.U64.wrapping_shl g shift) (core.num.U32.wrapping_add shift 7#u32) rfl
              (by rw [hj]; scalar_tac) (by rw [hj]; omega) (by rw [hj, hs7, hsh]; ring)
              (by
                rw [hj, hv1, Nat.pow_succ]
                have : 128 ^ i.val * g.val ≤ 128 ^ i.val * 127 := Nat.mul_le_mul_left _ (by omega)
                omega)
            rw [hj, hv1, hgx] at this
            exact this
      · simp only [show (shift = 63#u32) = False from eq_false h63, ↓reduceIte]
        have hsv : shift.val < 64 := by omega
        have hfit : g.val * 2 ^ (7 * i.val) < 2 ^ 64 := by
          have hi8 : i.val ≤ 8 := by scalar_tac
          have : (2 : Nat) ^ (7 * i.val) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
          have h128 : g.val < 128 := by omega
          nlinarith
        have hv1 : (value ||| core.num.U64.wrapping_shl g shift).val =
            value.val + 128 ^ i.val * g.val := by
          have h2pow : (2 : Nat) ^ (7 * i.val) = 128 ^ i.val := by rw [Nat.pow_mul]
          rw [UScalar.val_or, wrapping_shl_val g shift hsv, hsh, Nat.mod_eq_of_lt hfit,
            or_high _ _ _ (by rw [h2pow]; exact hval), h2pow]
        have hj : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
          rw [core.num.Usize.wrapping_add_val_eq]
          apply Nat.mod_eq_of_lt
          have := bs.property; simp [Usize.size] at *; scalar_tac
        have hs7 : (core.num.U32.wrapping_add shift 7#u32).val = shift.val + 7 := by
          rw [core.num.U32.wrapping_add_val_eq, UScalar.size_UScalarTyU32, u32_size]
          apply Nat.mod_eq_of_lt; simp; omega
        by_cases hx128 : x < 128#u8
        · have hxv : x.val < 128 := by scalar_tac
          simp only [hx128, ↓reduceIte, bind_ok, WP.spec_ok, VarAgree]
          rw [hspec]
          simp only [hxv, ↓reduceIte, hv1, hj, hg, Nat.mod_eq_of_lt hxv]
          exact ⟨by simp, by omega, by simp; omega⟩
        · have hxv : ¬ x.val < 128 := by scalar_tac
          simp only [hx128, ↓reduceIte, bind_ok]
          rw [hspec]
          simp only [hxv, ↓reduceIte]
          have hgx : g.val = x.val - 128 := by rw [hg]; omega
          have hlt : bs.length - (core.num.Usize.wrapping_add i 1#usize).val < t := by omega
          have := ih _ hlt (core.num.Usize.wrapping_add i 1#usize)
            (value ||| core.num.U64.wrapping_shl g shift) (core.num.U32.wrapping_add shift 7#u32) rfl
            (by rw [hj]; scalar_tac) (by rw [hj]; omega) (by rw [hj, hs7, hsh]; ring)
            (by
              rw [hj, hv1, Nat.pow_succ]
              have : 128 ^ i.val * g.val ≤ 128 ^ i.val * 127 := Nat.mul_le_mul_left _ (by omega)
              omega)
          rw [hj, hv1, hgx] at this
          exact this
    · have hn' : bs.val.length ≤ i.val := by simp [Slice.length] at hn; omega
      rw [List.getElem?_eq_none hn']
      simp only [bind_ok, WP.spec_ok]
      apply VarAgree_none
      intro n rest hq
      rw [specTail_none_len _ _ _ _ (by simpa using hn')] at hq
      simp at hq
  · simp only [hki, ↓reduceIte, bind_ok, WP.spec_ok]
    apply VarAgree_none
    intro n rest hq
    rw [specTail_none_k _ _ _ _ (by scalar_tac)] at hq
    simp at hq

theorem read_bounded_varint_spec (bs : Slice U8) (k : Usize) (hk : k.val ≤ 10) :
    varint.read_bounded_varint bs k ⦃ r => VarAgree (absBytes bs) r (readVar k.val (absBytes bs)) ⦄ := by
  unfold varint.read_bounded_varint
  have h := read_bounded_varint_loop_spec bs k hk _ 0#usize 0#u64 0#u32 rfl (by simp) (by simp)
    (by simp) (by simp)
  have e : specTail k.val (absBytes bs) (0#usize).val (0#u64).val = readVar k.val (absBytes bs) := by
    simp only [specTail]; simp
  rw [e] at h
  exact h

theorem readVar_lt : ∀ (k : Nat) (L : List UInt8) (n : Nat) (rest : List UInt8),
    readVar k L = some (n, rest) → n < 128 ^ k := by
  intro k
  induction k with
  | zero => intro L n rest h; simp [readVar_zero] at h
  | succ k ih =>
    intro L n rest h
    cases L with
    | nil => simp [readVar_nil] at h
    | cons x xs =>
      rw [readVar_cons] at h
      have hx := x.toNat_lt
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        have : 128 ≤ 128 ^ (k + 1) := by
          calc 128 = 128 ^ 1 := by norm_num
            _ ≤ 128 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · cases hq : readVar k xs with
        | none => simp [hq] at h
        | some q =>
          simp only [hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          have := ih xs q.1 q.2 (by rw [hq])
          rw [Nat.pow_succ]
          have : 128 * q.1 + 128 ≤ 128 ^ k * 128 := by nlinarith
          omega

/-- `read_varint` is exactly `readU64`, with the consumed count inside the input. -/
theorem read_varint_spec (bs : Slice U8) :
    varint.read_varint bs ⦃ o => o.map (fun p => (p.1.val, (absBytes bs).drop p.2.val)) =
      readU64 (absBytes bs) ∧ ∀ p ∈ o, 0 < p.2.val ∧ p.2.val ≤ bs.length ⦄ := by
  unfold varint.read_varint
  have h := read_bounded_varint_spec bs 10#usize (by simp)
  rw [show (10#usize).val = 10 by simp] at h
  apply WP.spec_mono h
  intro r hr
  unfold readU64
  cases r with
  | none =>
    refine ⟨?_, by simp⟩
    cases hq : readVar 10 (absBytes bs) with
    | none => simp
    | some q =>
      have := hr q.1 q.2 (by rw [hq])
      simp [Option.filter]; omega
  | some p =>
    obtain ⟨v, n⟩ := p
    obtain ⟨hq, h1, h2⟩ := hr
    simp only [hq]
    have hv : v.val < 2 ^ 64 := by scalar_tac
    refine ⟨?_, ?_⟩
    · simp only [Option.filter, Option.map_some]
      norm_num at hv
      simp [hv]
    · intro p hp; simp at hp; subst hp; simpa using And.intro h1 h2

/-- `read_varint_at_most_five_bytes` is exactly `readVar 5` (whose values are below `2^35`). -/
theorem read_varint_at_most_five_bytes_spec (bs : Slice U8) :
    varint.read_varint_at_most_five_bytes bs ⦃ o => o.map (fun p => (p.1.val, (absBytes bs).drop p.2.val)) =
      readVar 5 (absBytes bs) ∧ ∀ p ∈ o, 0 < p.2.val ∧ p.2.val ≤ bs.length ∧ p.1.val < 2 ^ 35 ⦄ := by
  unfold varint.read_varint_at_most_five_bytes
  have h := read_bounded_varint_spec bs 5#usize (by simp)
  rw [show (5#usize).val = 5 by simp] at h
  apply WP.spec_mono h
  intro r hr
  cases r with
  | none =>
    refine ⟨?_, by simp⟩
    cases hq : readVar 5 (absBytes bs) with
    | none => simp
    | some q =>
      have h1 := hr q.1 q.2 (by rw [hq])
      have h2 := readVar_lt 5 _ q.1 q.2 (by rw [hq])
      norm_num at h1 h2; omega
  | some p =>
    obtain ⟨v, n⟩ := p
    obtain ⟨hq, h1, h2⟩ := hr
    have h3 := readVar_lt 5 _ v.val _ hq
    refine ⟨by simp [hq], ?_⟩
    intro p hp; simp at hp; subst hp
    exact ⟨h1, by simpa using h2, by norm_num at h3 ⊢; omega⟩

theorem set_opt_some {α} : ∀ (l : List α) (i : Nat) (x : α), l.set_opt i (some x) = l.set i x
  | [], _, _ => by simp
  | _ :: _, 0, _ => by simp
  | y :: l, i + 1, x => by
    rw [List.set_opt_cons_nzero' _ _ _ _ (by omega)]
    simp [set_opt_some l i x]

theorem set_opt_none {α} : ∀ (l : List α) (i : Nat), l.set_opt i none = l
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | y :: l, i + 1 => by
    rw [List.set_opt_cons_nzero' _ _ _ _ (by omega)]
    simp [set_opt_none l i]

/-- `store_byte` replaces one slot (or nothing, out of range). -/
@[step]
theorem store_byte_spec {N : Usize} (buf : Array U8 N) (i : Usize) (b : U8) :
    varint.store_byte buf i b ⦃ r => r.val = buf.val.set i.val b ⦄ := by
  unfold varint.store_byte
  simp only [lift, bind_ok, Array.to_slice_mut, core.slice.Slice.get_mut,
    core.slice.index.Usize.get_mut, uncurry_apply_pair, Slice.getElem?_Usize_eq]
  split
  · rename_i h
    simp only [WP.spec_ok]
    rw [Array.from_slice_val _ _ (by simp [Slice.set_opt, Array.to_slice])]
    simp only [Slice.set_opt, Array.to_slice, Slice.from_val, set_opt_none]
    rw [List.getElem?_eq_none_iff] at h
    simp only [Array.to_slice, Slice.from_val] at h
    exact (List.set_eq_of_length_le h).symm
  · simp only [WP.spec_ok]
    rw [Array.from_slice_val _ _ (by simp [Slice.set_opt, Array.to_slice])]
    simp [Slice.set_opt, Array.to_slice, set_opt_some]

/-- `store_field` replaces one slot (or nothing, out of range). -/
@[step]
theorem store_field_spec {N : Usize} (buf : Array U32 N) (i : Usize) (b : U32) :
    skip.store_field buf i b ⦃ r => r.val = buf.val.set i.val b ⦄ := by
  unfold skip.store_field
  simp only [lift, bind_ok, Array.to_slice_mut, core.slice.Slice.get_mut,
    core.slice.index.Usize.get_mut, uncurry_apply_pair, Slice.getElem?_Usize_eq]
  split
  · rename_i h
    simp only [WP.spec_ok]
    rw [Array.from_slice_val _ _ (by simp [Slice.set_opt, Array.to_slice])]
    simp only [Slice.set_opt, Array.to_slice, Slice.from_val, set_opt_none]
    rw [List.getElem?_eq_none_iff] at h
    simp only [Array.to_slice, Slice.from_val] at h
    exact (List.set_eq_of_length_le h).symm
  · simp only [WP.spec_ok]
    rw [Array.from_slice_val _ _ (by simp [Slice.set_opt, Array.to_slice])]
    simp [Slice.set_opt, Array.to_slice, set_opt_some]

theorem or128 : ∀ y < 256, y ||| 128 = 128 + y % 128 := by
  intro y hy
  have hlt : y % 128 < 2 ^ 7 := Nat.mod_lt y (by decide)
  have hpow := Nat.two_pow_add_eq_or_of_lt (i := 7) (a := 1) (b := y % 128) hlt
  have h128 : 128 + y % 128 = 128 ||| y % 128 := by simpa using hpow
  by_cases h : y < 128
  · rw [Nat.mod_eq_of_lt h, Nat.lor_comm]
    rw [Nat.mod_eq_of_lt h] at h128
    exact h128.symm
  · have hy_eq : y = 128 + y % 128 := by omega
    rw [hy_eq, h128, Nat.lor_assoc, Nat.lor_comm (y % 128) 128, ← Nat.lor_assoc,
      show 128 ||| 128 = 128 by decide, ← h128]
    omega

/-- Low byte of a `u64` via `to_le_bytes`. -/
@[step]
theorem low_u8_spec (v : U64) : varint.low_u8 v ⦃ r => r.val = v.val % 256 ⦄ := by
  unfold varint.low_u8
  have hlit := u64_to_le_bytes_little v
  have hlen : (core.num.U64.to_le_bytes v).val.length = 8 := by simp
  rcases hbytes : (core.num.U64.to_le_bytes v).val with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [hbytes] at hlen
  rw [hbytes] at hlit
  simp only [List.map_cons, UPProtocol.Wires.Protobuf.little, List.cons.injEq] at hlit
  have hb0 : b0.val = v.val % 256 := by
    have hb := b0.hBounds
    have ht := congrArg UInt8.toNat hlit.1
    simp only [UInt8.toNat_ofNat'] at ht
    rw [Nat.mod_eq_of_lt (by simpa [u8_size] using hb)] at ht
    simpa using ht
  simp only [lift, bind_ok, Array.index_usize, Array.getElem?_Usize_eq, hbytes,
    show (0#usize).val = 0 from rfl, List.getElem?_cons_zero, WP.spec_ok, hb0]

/-- Low 32 bits of a `u64` via `to_le_bytes` and `u32::from_le_bytes`. -/
@[step]
theorem low_u32_spec (v : U64) : varint.low_u32 v ⦃ r => r.val = v.val % 2 ^ 32 ⦄ := by
  unfold varint.low_u32
  have hlit := u64_to_le_bytes_little v
  have hlen : (core.num.U64.to_le_bytes v).val.length = 8 := by simp
  rcases hbytes : (core.num.U64.to_le_bytes v).val with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [hbytes] at hlen
  rw [hbytes] at hlit
  simp only [List.map_cons, UPProtocol.Wires.Protobuf.little, List.cons.injEq] at hlit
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
  rw [u32_from_le_bytes_val, hb0, hb1, hb2, hb3]
  omega

theorem set_mid {α} (P R : List α) (z x : α) : (P ++ z :: R).set P.length x = P ++ x :: R := by
  rw [List.set_append_right _ _ (by omega)]; simp

theorem varint_succ (k n : Nat) :
    varint (k + 1) n =
      if n < 128 then [UInt8.ofNat n] else UInt8.ofNat (128 + n % 128) :: varint k (n / 128) := by
  rw [varint]

theorem write_varint_loop_unfold (out : Array U8 10#usize) (rest : U64) (len : Usize) :
    varint.write_varint_loop out rest len =
      (do let r ← varint.write_varint_loop.body out rest len
          match r with
          | ControlFlow.cont (o, r', l) => varint.write_varint_loop o r' l
          | ControlFlow.done x => ok x) := by
  rw [varint.write_varint_loop, loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨o, r', l⟩ | x <;> rfl

/-- The encoding written so far is `P`, followed by the untouched filler `z`. -/
theorem write_varint_loop_spec (v : U64) (z : U8) :
    ∀ (t : Nat) (out : Array U8 10#usize) (rest : U64) (len : Usize) (P : List U8),
      10 - len.val = t → len.val ≤ 10 →
      out.val = P ++ List.replicate (10 - len.val) z → P.length = len.val →
      P.map (fun x => UInt8.ofNat x.val) ++ varint (10 - len.val) rest.val = varint 10 v.val →
      varint.write_varint_loop out rest len ⦃ r => ∃ Q : List U8,
        r.1.val = Q ++ List.replicate (10 - r.2.val) z ∧ Q.length = r.2.val ∧
        Q.map (fun x => UInt8.ofNat x.val) = varint 10 v.val ⦄ := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro out rest len P ht hl10 hout hP henc
  rw [write_varint_loop_unfold]
  unfold varint.write_varint_loop.body
  by_cases hlt : len < 10#usize
  · have hl : len.val < 10 := by scalar_tac
    simp only [hlt, ↓reduceIte]
    have hz : 10 - len.val = (9 - len.val) + 1 := by omega
    have hrep : List.replicate (10 - len.val) z = z :: List.replicate (9 - len.val) z := by
      rw [hz, List.replicate_succ]
    have hl1 : (core.num.Usize.wrapping_add len 1#usize).val = len.val + 1 :=
      usize_wadd_small _ _ (by simp; omega)
    rw [hz, varint_succ] at henc
    step with low_u8_spec as ⟨low, hlow⟩
    split
    · rename_i hr
      have hrv : rest.val < 128 := by scalar_tac
      simp only [lift, bind_ok]
      step as ⟨o1, ho1⟩
      simp only [hl1]
      refine ⟨P ++ [low], ?_, ?_, ?_⟩
      · rw [ho1, hout, hrep, ← hP, set_mid, show 10 - (P.length + 1) = 9 - P.length by omega]
        simp only [List.append_assoc, List.singleton_append]
      · simp [hP]
      · simp only [hrv, ↓reduceIte] at henc
        rw [← henc, List.map_append]
        simp only [List.map_cons, List.map_nil, List.append_cancel_left_eq, List.cons.injEq,
          and_true]
        apply UInt8.toNat_inj.mp
        simp [hlow]
    · rename_i hr
      have hrv : ¬ rest.val < 128 := by scalar_tac
      simp only [lift, bind_ok]
      step as ⟨o1, ho1⟩
      step as ⟨r1, hr1, _⟩
      have hb : (low ||| 128#u8).val = 128 + rest.val % 128 := by
        rw [UScalar.val_or, hlow]
        have h := or128 (rest.val % 256) (Nat.mod_lt _ (by decide))
        rw [show (128#u8).val = 128 by rfl, h, Nat.mod_mod_of_dvd _ (by decide)]
      have := ih (10 - (core.num.Usize.wrapping_add len 1#usize).val) (by omega) o1 r1
        (core.num.Usize.wrapping_add len 1#usize) (P ++ [low ||| 128#u8]) rfl
        (by omega)
        (by rw [ho1, hout, hrep, ← hP, set_mid, hl1, hP, show 10 - (len.val + 1) = 9 - len.val by omega]
            simp only [List.append_assoc, List.singleton_append])
        (by simp [hP, hl1])
        (by
          simp only [hrv, ↓reduceIte] at henc
          rw [← henc, List.map_append, hl1, List.append_assoc]
          simp only [List.map_cons, List.map_nil, List.singleton_append, List.append_cancel_left_eq,
            List.cons.injEq]
          refine ⟨?_, ?_⟩
          · apply UInt8.toNat_inj.mp
            simp only [UInt8.toNat_ofNat', hb]
          · congr 1
            · omega
            · rw [hr1, Nat.shiftRight_eq_div_pow])
      exact this
  · have hl : len.val = 10 := by scalar_tac
    simp only [hlt, ↓reduceIte, bind_ok, WP.spec_ok]
    refine ⟨P, hout, hP, ?_⟩
    rw [hl] at henc
    simpa [varint] using henc

theorem write_varint_spec (v : U64) :
    varint.write_varint v ⦃ r => (r.1.val.take r.2.val).map (fun x => UInt8.ofNat x.val) =
      varint 10 v.val ∧ (∀ x ∈ r.1.val.drop r.2.val, x.val = 0) ∧
      1 ≤ r.2.val ∧ r.2.val ≤ 10 ∧ r.2.val = (varint 10 v.val).length ⦄ := by
  unfold varint.write_varint
  have h := write_varint_loop_spec v 0#u8 _ (Array.repeat 10#usize 0#u8) v 0#usize [] rfl (by simp)
    (by simp [Array.repeat]) (by simp) (by simp)
  apply WP.spec_mono h
  intro r ⟨Q, h1, h2, h3⟩
  have hlen : r.2.val = (varint 10 v.val).length := by
    rw [← h2, ← h3]
    simp
  have hbound : r.2.val ≤ 10 := by
    have harray : r.1.val.length = 10 := by simp
    rw [h1] at harray
    simp only [List.length_append, List.length_replicate] at harray
    omega
  -- `varint (k + 1) n` is always a cons, so the exact count is at least one.
  have hpos : 1 ≤ r.2.val := by
    rw [hlen, varint]
    split <;> simp
  refine ⟨?_, ?_, hpos, hbound, hlen⟩ <;> rw [h1, ← h2] <;> simp [h3]

/-- At the ten-byte boundary, a count of eleven would saturate take/drop. -/
theorem ten_byte_count : (varint 10 (2 ^ 63)).length = 10 ∧
    11 ≠ (varint 10 (2 ^ 63)).length := by
  have h : (varint 10 (2 ^ 63)).length = 10 := by decide
  exact ⟨h, by omega⟩

/-- `read_canonical_varint` accepts exactly the minimal-length encodings accepted by `readU64`. -/
theorem read_canonical_varint_spec (bs : Slice U8) :
    varint.read_canonical_varint bs ⦃ o =>
      o.map (fun p => (p.1.val, (absBytes bs).drop p.2.val)) =
        (readU64 (absBytes bs)).filter (fun q =>
          (absBytes bs).length - q.2.length = (varint 10 q.1).length) ∧
      ∀ p ∈ o, 0 < p.2.val ∧ p.2.val ≤ bs.length ∧
        p.2.val = (varint 10 p.1.val).length ⦄ := by
  unfold varint.read_canonical_varint
  step with read_varint_spec as ⟨o, ho, hb⟩
  cases o with
  | none =>
    simp only [Option.map_none] at ho
    simp [← ho]
  | some p =>
    obtain ⟨v, n⟩ := p
    obtain ⟨hn0, hnl⟩ := hb (v, n) rfl
    simp only at hn0 hnl
    simp only [Option.map_some] at ho
    have hdrop : (absBytes bs).length - ((absBytes bs).drop n.val).length = n.val := by
      simp only [List.length_drop, absBytes_length]; omega
    step with write_varint_spec as ⟨arr, minLen, _, _, _, _, hwlen⟩
    rw [← ho]
    simp only [Option.filter, hdrop]
    by_cases hne : (n != minLen) = true
    · have hneq : n.val ≠ (varint 10 v.val).length := by
        rw [← hwlen]
        intro heq
        have : n = minLen := UScalar.eq_of_val_eq heq
        simp [this] at hne
      simp [hne, hneq]
    · have heq : n.val = (varint 10 v.val).length := by
        rw [← hwlen]; simpa using hne
      simp only [hne, Bool.false_eq_true, ↓reduceIte, heq, decide_true, WP.spec_ok, Option.map_some,
        Option.mem_def, Option.some.injEq, forall_eq', true_and]
      exact ⟨by omega, by omega, trivial⟩


end UpWireProtobufCore

-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Steps

/-!
# `UStatus` decoding

`check_any` is `anyValidGD`, and `decode_status` is `statusGD`: a successful view holds its input and
abstracts to the profile status, and an error is the profile failure. `StatusView` covers what the
view returns. The loop proofs follow the `GD-1`
scanner proof in `Wire`, with the input length as fuel. Ported from the C3 status/uri candidate;
`read_code` and `read_detail` are now separate functions with their own specifications.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Basics UPProtocol.Wires.Protobuf
open UpWireProtobufCore.Messages

namespace UpWireProtobufCore

/-- A Rust `i32` as the spec's `Int32`. -/
def absI32 (x : I32) : Int32 := Int32.ofInt x.val

private theorem signed_code_lo (v : U64) (h : v.val < 2 ^ 31) :
    (do let a ← lift (core.num.U64.to_le_bytes v)
        let b0 ← Array.index_usize a 0#usize
        let b1 ← Array.index_usize a 1#usize
        let b2 ← Array.index_usize a 2#usize
        let b3 ← Array.index_usize a 3#usize
        let i ← lift (core.num.I32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3]))
        ok (some i)) ⦃ r => r.map absI32 = some (Int32.ofNat v.val) ⦄ := by
  have hlit := u64_to_le_bytes_little v
  have hlen : (core.num.U64.to_le_bytes v).val.length = 8 := by simp
  rcases hbytes : (core.num.U64.to_le_bytes v).val with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [hbytes] at hlen
  rw [hbytes] at hlit
  simp only [List.map_cons, UPProtocol.Wires.Protobuf.little, List.cons.injEq] at hlit
  obtain ⟨e0, e1, e2, e3, _⟩ := hlit
  have hbv : ∀ (b : U8) (n : Nat), UInt8.ofNat b.val = UInt8.ofNat n → b.val = n % 256 := by
    intro b n he
    have hb := b.hBounds
    have ht := congrArg UInt8.toNat he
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
    List.getElem?_cons_zero, List.getElem?_cons_succ, WP.spec_ok, Option.map_some, absI32]
  rw [← Int32.ofInt_eq_ofNat]
  refine congrArg (fun x => some (Int32.ofInt x)) ?_
  have hnat : (core.num.I32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).bv.toNat = v.val := by
    rw [i32_from_le_bytes_bv_toNat, hb0, hb1, hb2, hb3]; omega
  simp only [IScalar.val, BitVec.toInt, show IScalarTy.I32.numBits = 32 from rfl, hnat]
  have hlt : 2 * v.val < 2 ^ 32 := by omega
  simp only [hlt, ↓reduceIte]

private theorem signed_code_hi (v : U64) (h1 : 2 ^ 64 - 2 ^ 31 ≤ v.val) (h2 : v.val < 2 ^ 64) :
    (do let a ← lift (core.num.U64.to_le_bytes v)
        let b0 ← Array.index_usize a 0#usize
        let b1 ← Array.index_usize a 1#usize
        let b2 ← Array.index_usize a 2#usize
        let b3 ← Array.index_usize a 3#usize
        let i ← lift (core.num.I32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3]))
        ok (some i)) ⦃ r => r.map absI32 = some (Int32.ofInt ((v.val : Int) - 2 ^ 64)) ⦄ := by
  have hlit := u64_to_le_bytes_little v
  have hlen : (core.num.U64.to_le_bytes v).val.length = 8 := by simp
  rcases hbytes : (core.num.U64.to_le_bytes v).val with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [hbytes] at hlen
  rw [hbytes] at hlit
  simp only [List.map_cons, UPProtocol.Wires.Protobuf.little, List.cons.injEq] at hlit
  obtain ⟨e0, e1, e2, e3, _⟩ := hlit
  have hbv : ∀ (b : U8) (n : Nat), UInt8.ofNat b.val = UInt8.ofNat n → b.val = n % 256 := by
    intro b n he
    have hb := b.hBounds
    have ht := congrArg UInt8.toNat he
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
    List.getElem?_cons_zero, List.getElem?_cons_succ, WP.spec_ok, Option.map_some, absI32]
  refine congrArg (fun x => some (Int32.ofInt x)) ?_
  have hnat : (core.num.I32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).bv.toNat =
      v.val % 2 ^ 32 := by
    rw [i32_from_le_bytes_bv_toNat, hb0, hb1, hb2, hb3]; omega
  simp only [IScalar.val, BitVec.toInt, show IScalarTy.I32.numBits = 32 from rfl, hnat]
  have hge : ¬ 2 * (v.val % 2 ^ 32) < 2 ^ 32 := by omega
  simp only [hge, ↓reduceIte]
  omega

theorem signed_code_spec (v : U64) :
    status.signed_code v ⦃ r => r.map absI32 = int32? v.val ⦄ := by
  unfold status.signed_code int32?
  have hv : v.val < 2^64 := by scalar_tac
  split
  · have h : v.val < 2^31 := by scalar_tac
    simp only [h, ↓reduceIte]
    exact signed_code_lo v h
  · have h : ¬ v.val < 2^31 := by scalar_tac
    simp only [h, ↓reduceIte]
    split
    · have h1 : 2^64 - 2^31 ≤ v.val := by scalar_tac
      simp only [h1, hv, and_self, ↓reduceIte]
      exact signed_code_hi v h1 hv
    · have h2 : ¬ (2^64 - 2^31 ≤ v.val ∧ v.val < 2^64) := by
        intro ⟨h3, _⟩; have : v < 18446744071562067968#u64 := by scalar_tac
        contradiction
      simp only [WP.spec_ok, Option.map_none, h2, ↓reduceIte]

theorem read_any_field_spec (field : U32) (wt : U8) (bs : Slice U8) (start : Usize)
    (hs : start.val ≤ bs.length) :
    status.read_any_field field wt bs start ⦃ r =>
      endOut bs r = anyStep field.val wt.val ((absBytes bs).drop start.val) ∧
      ∀ t, r = .Ok t → start.val ≤ t.val ∧ t.val ≤ bs.length ⦄ := by
  unfold status.read_any_field anyStep
  by_cases h1 : field.val = 1
  · have h1' : field = 1#u32 := by scalar_tac
    simp only [h1', ↓reduceIte]
    step with read_block_spec as ⟨r, hr, hb⟩
    rw [← hr]
    cases r with
    | Err e => simp [blockOut, endOut, Bind.bind, Except.bind]
    | Ok p =>
      obtain ⟨f, t⟩ := p
      obtain ⟨hsf, hft, ht⟩ := hb f t rfl
      simp only [uncurry_apply_pair]
      step with utf8_range_spec as ⟨b, hbv⟩
      rw [hbv]
      cases hs8 : (string? (absRange bs f.val t.val)).isSome
      · simp [blockOut, endOut, Bind.bind, Except.bind, check, hs8, absErr]
      · simp only [↓reduceIte, WP.spec_ok]
        refine ⟨by simp [blockOut, endOut, Bind.bind, Except.bind, check, hs8,
          Except.pure], fun t' h => ?_⟩
        simp only [core.result.Result.Ok.injEq] at h; subst h; omega
  · have h1' : ¬ field = 1#u32 := by scalar_tac
    simp only [h1', ↓reduceIte, h1]
    by_cases h2 : field.val = 2
    · have h2' : field = 2#u32 := by scalar_tac
      simp only [h2', ↓reduceIte]
      step with read_block_spec as ⟨r, hr, hb⟩
      rw [← hr]
      cases r with
      | Err e => simp [blockOut, endOut, Bind.bind, Except.bind]
      | Ok p =>
        obtain ⟨f, t⟩ := p
        obtain ⟨hsf, hft, ht⟩ := hb f t rfl
        simp only [uncurry_apply_pair, WP.spec_ok]
        refine ⟨by simp [blockOut, endOut, Bind.bind, Except.bind, Except.pure],
          fun t' h => ?_⟩
        simp only [core.result.Result.Ok.injEq] at h; subst h; omega
    · have h2' : ¬ field = 2#u32 := by scalar_tac
      simp only [h2', ↓reduceIte, h2]
      exact skip_unknown_out_spec field wt bs start hs

/-- Read a Rust unit result as a profile result. -/
def unitOut : core.result.Result Unit message.DecodeError → Decoded Unit
  | .Ok _ => .ok ()
  | .Err e => .error (absErr e)

theorem check_any_loop_unfold (bs : Slice U8) (offset : Usize) :
    status.check_any_loop bs offset =
      (do let r ← status.check_any_loop.body bs offset
          match r with
          | ControlFlow.cont o => status.check_any_loop bs o
          | ControlFlow.done x => ok x) := by
  rw [status.check_any_loop, loop.eq_1]
  congr 1
  funext r
  rcases r with o | x <;> rfl

theorem drop_cons_of_lt {L : List UInt8} {n : Nat} (h : n < L.length) :
    ∃ x xs, L.drop n = x :: xs := by
  cases hd : L.drop n with
  | nil => have := congrArg List.length hd; simp at this; omega
  | cons x xs => exact ⟨x, xs, rfl⟩

/-- A key read from `L.drop offset` determines the field, the wire code and the next offset. -/
theorem key_parts (k : tag.WireTag) (hk : k.kind.val < 8) :
    (k.field_num.val * 8 + k.kind.val) / 8 = k.field_num.val ∧
      (k.field_num.val * 8 + k.kind.val) % 8 = k.kind.val := by
  omega

theorem check_any_loop_spec (bs : Slice U8) :
    ∀ (t : Nat) (offset : Usize) (F : Nat),
      bs.length - offset.val = t → offset.val ≤ bs.length → bs.length - offset.val ≤ F →
      status.check_any_loop bs offset ⦃ r =>
        unitOut r = anyEnvelopeGD F ((absBytes bs).drop offset.val) ⦄ := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro offset F ht hle hF
  rw [check_any_loop_unfold]
  unfold status.check_any_loop.body
  rw [get_from bs offset hle]
  simp only [bind_ok, core.slice.Slice.is_empty, slice_drop_length]
  by_cases he : offset.val = bs.length
  · have hz : bs.length - offset.val = 0 := by omega
    have hnil : (absBytes bs).drop offset.val = [] := by
      rw [List.drop_eq_nil_iff, absBytes_length]; omega
    simp only [hz, decide_true, ↓reduceIte, bind_ok, WP.spec_ok, hnil]
    cases F <;> simp [anyEnvelopeGD, unitOut]
  · have hz : ¬ (bs.length - offset.val = 0) := by omega
    simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨x, xs, hcons⟩ := drop_cons_of_lt (L := absBytes bs) (n := offset.val)
      (by rw [absBytes_length]; omega)
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [hcons, anyEnvelopeGD_step, ← hcons]
    step with read_tag_spec as ⟨o, ho, hb⟩
    rw [absBytes_drop] at ho
    cases o with
    | none =>
      rw [keyStep_none _ (by rw [← ho]; rfl)]
      simp [unitOut, absErr]
    | some p =>
      obtain ⟨tg, kl⟩ := p
      obtain ⟨hk8, hf1, hfmax, _, hkl0, hkll⟩ := hb (tg, kl) rfl
      simp only at hk8 hf1 hfmax hkl0 hkll
      rw [slice_drop_length] at hkll
      simp only [Option.map_some] at ho
      rw [keyStep_some _ ho.symm]
      obtain ⟨hdiv, hmod⟩ := key_parts tg hk8
      rw [hdiv, hmod, List.drop_drop]
      have hst : (core.num.Usize.wrapping_add offset kl).val = offset.val + kl.val :=
        usize_wadd _ _ (by have := slice_len_le_max bs; omega)
      simp only [uncurry_apply_pair, lift, bind_ok, tag.WireTag.impl.field_number,
        tag.WireTag.impl.wire_type]
      step with read_any_field_spec as ⟨r, hr, hrb⟩
      rw [hst] at hr
      cases r with
      | Err e =>
        simp
        rw [← hr]; simp [endOut, unitOut, Bind.bind, Except.bind]
      | Ok t' =>
        obtain ⟨hst', ht'⟩ := hrb t' rfl
        rw [hst] at hst'
        simp only
        rw [← hr]
        simp only [endOut, Bind.bind, Except.bind, bind_ok]
        exact ih (bs.length - t'.val) (by omega) t' F' rfl ht' (by omega)

theorem check_any_spec (bs : Slice U8) :
    status.check_any bs ⦃ r => unitOut r = anyValidGD (absBytes bs) ⦄ := by
  unfold status.check_any anyValidGD
  have := check_any_loop_spec bs bs.length 0#usize bs.length (by simp) (by simp) (by simp)
  simpa using this


/-- A span lies within the input. -/
def SpanOk (bs : Slice U8) (p : Usize × Usize) : Prop := p.1.val ≤ p.2.val ∧ p.2.val ≤ bs.length

/-- Rust status fields over the input `bs` represent the spec status `s`. -/
structure StatusRel (bs : Slice U8) (f : status.StatusFields) (s : UStatus) : Prop where
  code : absI32 f.code_value = s.code
  message : f.message_span.map (fun p => string? (absRange bs p.1.val p.2.val)) = s.message.map some
  message_bounds : ∀ p, f.message_span = some p → SpanOk bs p
  count : f.detail_total.val = s.details.length

/-- One processed field: the new fields, the bytes after it and its end offset. -/
def StatusStepOut (bs : Slice U8) (start : Nat) :
    core.result.Result (status.StatusFields × Usize) message.DecodeError →
      Decoded (UStatus × Bytes) → Prop
  | .Ok (f, t), .ok (s', after) => StatusRel bs f s' ∧ after = (absBytes bs).drop t.val ∧
      start ≤ t.val ∧ t.val ≤ bs.length ∧ f.detail_total.val ≤ t.val
  | .Err e, .error e' => absErr e = e'
  | _, _ => False

/-- The code field after its key: wire type 0, a 64-bit varint and an `int32`. -/
def codeStep (wt : Nat) (rest : Bytes) : Decoded (Int32 × Bytes) := do
  check (wt == 0)
  let (n, after) ← need (readU64 rest)
  let code ← codeGD n
  pure (code, after)

/-- A Rust code read as the profile code and the bytes after it. -/
def codeOut (bs : Slice U8) : core.result.Result (I32 × Usize) message.DecodeError → Decoded (Int32 × Bytes)
  | .Ok (c, t) => .ok (absI32 c, (absBytes bs).drop t.val)
  | .Err e => .error (absErr e)

theorem statusStep_one (s : UStatus) (wt : Nat) (rest : Bytes) :
    statusStep s 1 wt rest = (codeStep wt rest >>= fun p => pure ({ s with code := p.1 }, p.2)) := by
  unfold statusStep codeStep
  simp only [↓reduceIte]
  cases check (wt == 0) <;> simp only [Bind.bind, Except.bind]
  cases need (readU64 rest) <;> simp only
  rename_i q
  cases codeGD q.1 <;> rfl

theorem read_code_spec (wt : U8) (bs : Slice U8) (start : Usize) (hs : start.val ≤ bs.length) :
    status.read_code wt bs start ⦃ r =>
      codeOut bs r = codeStep wt.val ((absBytes bs).drop start.val) ∧
      ∀ c t, r = .Ok (c, t) → start.val < t.val ∧ t.val ≤ bs.length ⦄ := by
  unfold status.read_code codeStep
  by_cases hw : wt.val = 0
  · have hw' : ¬ (wt != 0#u8) = true := by simp; scalar_tac
    simp only [hw', Bool.false_eq_true, ↓reduceIte, hw]
    rw [get_from bs start hs]
    simp only [bind_ok]
    step with read_varint_spec as ⟨o, ho, hb⟩
    rw [absBytes_drop] at ho
    cases o with
    | none =>
      simp only [Option.map_none] at ho
      simp [← ho, need, check, Bind.bind, Except.bind, codeOut, absErr]
    | some p =>
      obtain ⟨v, n⟩ := p
      obtain ⟨hn0, hnl⟩ := hb (v, n) rfl
      simp only at hn0 hnl
      rw [slice_drop_length] at hnl
      simp only [Option.map_some] at ho
      simp only [uncurry_apply_pair]
      step with signed_code_spec as ⟨c, hcv⟩
      simp only [← ho, need, check, beq_self_eq_true, ↓reduceIte, Bind.bind, Except.bind,
        codeGD, ← hcv]
      cases c with
      | none => simp [codeOut, absErr]
      | some code =>
        have hw1 : (core.num.Usize.wrapping_add start n).val = start.val + n.val :=
          usize_wadd _ _ (by have := slice_len_le_max bs; omega)
        simp only [Option.map_some, lift, bind_ok, WP.spec_ok, Except.pure, codeOut]
        refine ⟨by rw [hw1, List.drop_drop, Nat.add_comm], fun c t h => ?_⟩
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [hw1]; omega
  · have hw' : (wt != 0#u8) = true := by simp; scalar_tac
    simp [hw', hw, check, Bind.bind, Except.bind, codeOut, absErr]

/-- The detail field after its key: the `statusStep` branch for field 3. -/
theorem read_detail_spec (seen : status.StatusFields) (wt : U8) (bs : Slice U8)
    (start : Usize) (s : UStatus) (hs : start.val ≤ bs.length)
    (hrel : StatusRel bs seen s) (hc : seen.detail_total.val < start.val) :
    status.read_detail seen wt bs start ⦃ r =>
      StatusStepOut bs start.val r
        (do let (dbs, after) ← blockStep wt.val ((absBytes bs).drop start.val)
            anyValidGD dbs
            pure ({ s with details := s.details ++ [dbs] }, after)) ⦄ := by
  unfold status.read_detail
  step with read_block_spec as ⟨r, hr, hb⟩
  rw [← hr]
  cases r with
  | Err e => simp [blockOut, StatusStepOut, Bind.bind, Except.bind]
  | Ok p =>
    obtain ⟨f, t⟩ := p
    obtain ⟨hsf, hft, ht⟩ := hb f t rfl
    simp only
    step with byte_span_spec as ⟨o, ho⟩
    simp only [hft, ht, and_self, ↓reduceIte] at ho
    cases o with
    | none => simp at ho
    | some detail =>
      simp only [Option.map_some, Option.some.injEq] at ho
      step with check_any_spec as ⟨r, hra⟩
      rw [ho] at hra
      cases r with
      | Err e =>
        simp only [WP.spec_ok, blockOut, Bind.bind, Except.bind, ← hra, unitOut,
          StatusStepOut]
      | Ok u =>
        simp only [blockOut, Bind.bind, Except.bind, ← hra, unitOut,
          Except.pure]
        have hcnt : (core.num.Usize.wrapping_add seen.detail_total 1#usize).val =
            seen.detail_total.val + 1 :=
          usize_wadd _ _ (by have := slice_len_le_max bs; simp; omega)
        simp only [bind_ok, lift, WP.spec_ok, StatusStepOut]
        refine ⟨⟨hrel.code, hrel.message, hrel.message_bounds, ?_⟩, trivial, by omega, ht, ?_⟩
        · rw [hcnt, hrel.count]; simp
        · rw [hcnt]; omega

theorem read_status_field_spec (seen : status.StatusFields) (field : U32)
    (wt : U8) (bs : Slice U8) (start : Usize) (s : UStatus) (hs : start.val ≤ bs.length)
    (hrel : StatusRel bs seen s) (hc : seen.detail_total.val < start.val) :
    status.read_status_field seen field wt bs start ⦃ r =>
      StatusStepOut bs start.val r
        (statusStep s field.val wt.val ((absBytes bs).drop start.val)) ⦄ := by
  unfold status.read_status_field
  by_cases h1 : field.val = 1
  · have h1' : (field = 1#u32) = True := eq_true (by scalar_tac)
    simp only [h1', ↓reduceIte]
    rw [h1, statusStep_one]
    step with read_code_spec as ⟨r, hr, hb⟩
    rw [← hr]
    cases r with
    | Err e => simp [codeOut, StatusStepOut, Bind.bind, Except.bind]
    | Ok q =>
      obtain ⟨c, t⟩ := q
      obtain ⟨hst, ht⟩ := hb c t rfl
      simp only [uncurry_apply_pair, codeOut, Bind.bind, Except.bind, Except.pure]
      rw [WP.spec_ok]
      simp only [StatusStepOut]
      exact ⟨⟨rfl, hrel.message, hrel.message_bounds, hrel.count⟩, trivial, by omega, ht, by have := hrel.count; omega⟩
  · have h1' : (field = 1#u32) = False := eq_false (by scalar_tac)
    unfold statusStep
    simp only [h1', ↓reduceIte, h1]
    by_cases h2 : field.val = 2
    · have h2' : (field = 2#u32) = True := eq_true (by scalar_tac)
      simp only [h2', ↓reduceIte, h2]
      step with read_block_spec as ⟨r, hr, hb⟩
      rw [← hr]
      cases r with
      | Err e => simp [blockOut, StatusStepOut, Bind.bind, Except.bind]
      | Ok p =>
        obtain ⟨f, t⟩ := p
        obtain ⟨hsf, hft, ht⟩ := hb f t rfl
        simp only
        step with utf8_range_spec as ⟨b, hbv⟩
        rw [hbv]
        cases hstr : string? (absRange bs f.val t.val) with
        | none => simp [blockOut, StatusStepOut, Bind.bind, Except.bind, need, hstr, absErr]
        | some text =>
          simp only [Option.isSome_some, ↓reduceIte, WP.spec_ok, blockOut, Bind.bind,
            Except.bind, need, Except.pure, StatusStepOut, hstr]
          refine ⟨⟨hrel.code, by simp [hstr], fun p hp => ?_, hrel.count⟩, trivial, by omega, ht, by have := hrel.count; omega⟩
          simp only [Option.some.injEq] at hp; subst hp; exact ⟨hft, ht⟩
    · have h2' : (field = 2#u32) = False := eq_false (by scalar_tac)
      simp only [h2', ↓reduceIte, h2]
      by_cases h3 : field.val = 3
      · have h3' : (field = 3#u32) = True := eq_true (by scalar_tac)
        simp only [h3', ↓reduceIte, h3]
        exact read_detail_spec seen wt bs start s hs hrel hc
      · have h3' : (field = 3#u32) = False := eq_false (by scalar_tac)
        simp only [h3', ↓reduceIte, h3]
        step with skip_unknown_out_spec as ⟨r, hr, hb⟩
        rw [← hr]
        cases r with
        | Err e => simp [endOut, StatusStepOut, Bind.bind, Except.bind]
        | Ok t =>
          obtain ⟨hst, ht⟩ := hb t rfl
          simp only [WP.spec_ok, endOut, Bind.bind, Except.bind, Except.pure,
            StatusStepOut]
          exact ⟨hrel, trivial, hst, ht, by omega⟩


/-- A decoded status result: Rust fields representing the profile status, or the same failure. -/
def FieldsOut (bs : Slice U8) :
    core.result.Result status.StatusFields message.DecodeError → Decoded UStatus → Prop
  | .Ok f, .ok s => StatusRel bs f s
  | .Err e, .error e' => absErr e = e'
  | _, _ => False

theorem read_fields_loop_unfold (bs : Slice U8) (seen : status.StatusFields)
    (offset : Usize) :
    status.read_fields_loop bs seen offset =
      (do let r ← status.read_fields_loop.body bs seen offset
          match r with
          | ControlFlow.cont (f, o) => status.read_fields_loop bs f o
          | ControlFlow.done x => ok x) := by
  rw [status.read_fields_loop, loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨f, o⟩ | x <;> rfl

theorem read_fields_loop_spec (bs : Slice U8) :
    ∀ (t : Nat) (seen : status.StatusFields) (offset : Usize) (s : UStatus) (F : Nat),
      bs.length - offset.val = t → offset.val ≤ bs.length → bs.length - offset.val ≤ F →
      StatusRel bs seen s → seen.detail_total.val ≤ offset.val →
      status.read_fields_loop bs seen offset ⦃ r =>
        FieldsOut bs r (readStatusGD F s ((absBytes bs).drop offset.val)) ⦄ := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro seen offset s F ht hle hF hrel hcnt
  rw [read_fields_loop_unfold]
  unfold status.read_fields_loop.body
  rw [get_from bs offset hle]
  simp only [bind_ok, core.slice.Slice.is_empty, slice_drop_length]
  by_cases he : offset.val = bs.length
  · have hz : bs.length - offset.val = 0 := by omega
    have hnil : (absBytes bs).drop offset.val = [] := by
      rw [List.drop_eq_nil_iff, absBytes_length]; omega
    simp only [hz, decide_true, ↓reduceIte, bind_ok, WP.spec_ok, hnil]
    cases F <;> simpa [readStatusGD, FieldsOut] using hrel
  · have hz : ¬ (bs.length - offset.val = 0) := by omega
    simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨x, xs, hcons⟩ := drop_cons_of_lt (L := absBytes bs) (n := offset.val)
      (by rw [absBytes_length]; omega)
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [hcons, readStatusGD_step, ← hcons]
    step with read_tag_spec as ⟨o, ho, hb⟩
    rw [absBytes_drop] at ho
    cases o with
    | none =>
      rw [keyStep_none _ (by rw [← ho]; rfl)]
      simp [FieldsOut, absErr]
    | some p =>
      obtain ⟨tg, kl⟩ := p
      obtain ⟨hk8, hf1, hfmax, _, hkl0, hkll⟩ := hb (tg, kl) rfl
      simp only at hk8 hf1 hfmax hkl0 hkll
      rw [slice_drop_length] at hkll
      simp only [Option.map_some] at ho
      rw [keyStep_some _ ho.symm]
      obtain ⟨hdiv, hmod⟩ := key_parts tg hk8
      rw [hdiv, hmod, List.drop_drop]
      have hst : (core.num.Usize.wrapping_add offset kl).val = offset.val + kl.val :=
        usize_wadd _ _ (by have := slice_len_le_max bs; omega)
      simp only [uncurry_apply_pair, lift, bind_ok, tag.WireTag.impl.field_number,
        tag.WireTag.impl.wire_type]
      have hfield := read_status_field_spec seen tg.field_num tg.kind bs
        (core.num.Usize.wrapping_add offset kl) s (by rw [hst]; omega) hrel (by rw [hst]; omega)
      rw [hst] at hfield
      step with hfield as ⟨r, hr⟩
      revert hr
      cases hss : statusStep s tg.field_num.val tg.kind.val (List.drop (offset.val + kl.val) (absBytes bs)) with
      | error e' =>
        cases r with
        | Ok q => intro hr; obtain ⟨_, _⟩ := q; simp [StatusStepOut] at hr
        | Err e => intro hr; simp only [StatusStepOut] at hr; simp [FieldsOut, hr, Bind.bind, Except.bind]
      | ok q' =>
        obtain ⟨s', after⟩ := q'
        cases r with
        | Err e => intro hr; simp [StatusStepOut] at hr
        | Ok q =>
          obtain ⟨f, t'⟩ := q
          intro hr
          obtain ⟨hrel', hafter, hst', ht', hcnt'⟩ := hr
          simp only [Bind.bind, Except.bind, bind_ok, hafter, uncurry_apply_pair]
          exact ih (bs.length - t'.val) (by omega) f t' s' F' rfl ht' (by omega) hrel' hcnt'

theorem read_fields_spec (bs : Slice U8) :
    status.read_fields bs ⦃ r => FieldsOut bs r (statusGD (absBytes bs)) ⦄ := by
  unfold status.read_fields statusGD
  have h := read_fields_loop_spec bs bs.length
    { code_value := 0#i32, message_span := none, detail_total := 0#usize }
    0#usize { code := 0 } bs.length (by simp) (by simp) (by simp)
    ⟨by simp [absI32], by simp, by simp, by simp⟩ (by simp)
  simpa using h

/-- A view holds an input that decodes to the profile status `s`, and its fields represent `s`. -/
structure ViewRel (v : status.DecodedStatus) (s : UStatus) : Prop where
  decoded : statusGD (absBytes v.input) = .ok s
  fields : StatusRel v.input v.fields s

/-- A decoded status result: a view of the input `bs` representing the profile status, or the same
failure. -/
def StatusOut (bs : Slice U8) :
    core.result.Result status.DecodedStatus message.DecodeError → Decoded UStatus → Prop
  | .Ok v, .ok s => v.input = bs ∧ ViewRel v s
  | .Err e, .error e' => absErr e = e'
  | _, _ => False

theorem decode_status_spec (bs : Slice U8) :
    status.decode_status bs ⦃ r => StatusOut bs r (statusGD (absBytes bs)) ⦄ := by
  unfold status.decode_status
  step with read_fields_spec as ⟨r, hr⟩
  cases hs : statusGD (absBytes bs) with
  | error e' =>
    rw [hs] at hr
    cases r with
    | Ok f => simp [FieldsOut] at hr
    | Err e => simpa [StatusOut, FieldsOut] using hr
  | ok s =>
    rw [hs] at hr
    cases r with
    | Err e => simp [FieldsOut] at hr
    | Ok f =>
      simp only [FieldsOut] at hr
      simp only [WP.spec_ok, StatusOut]
      exact ⟨trivial, hs, hr⟩

end UpWireProtobufCore

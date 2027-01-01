-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.AttributesEncode

/-!
# `UAttributes` and `UMessage` protobuf decoding (`attributes.rs`, `uuid.rs`, `uri.rs`)

Defines the GD-1 decoding models (`readWordsGD`, `readAttributesGD`, `finalizeAttributesGD`,
`uattributesGD`, `readMessageGD`, `umessageGD`), proves `Agrees` bridges directly against live
`up-spec-lean4 v0.12.1` (`UPProtocol.Wires.Protobuf.{readAttributes, finalizeAttributes,
uattributes?, readMessage, umessage?}`), and refines `uuid.read_uuid_into`, `uri.merge_uri_fields`,
`attributes.{read_attributes_into, finalize_attributes, finalize_into_owned_attributes,
decode_uattributes, decode_uattributes_into, read_message_fields, decode_umessage}` against them.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Basics UPProtocol.Wires UPProtocol.Wires.Protobuf
open UpWireProtobufCore.Messages

namespace UpWireProtobufCore

/-! ## GD-1 models and `Agrees` bridges to `UPProtocol.Wires.Protobuf` -/

/-- `GD1.readWords` lifted into `Decoded UUID`. -/
def readWordsGD (fuel : Nat) (id : UUID) (bs : Bytes) : Decoded UUID :=
  match GD1.readWords fuel id bs with
  | some (some u) => .ok u
  | some none => .error .depthExceeded
  | none => .error .malformed

theorem readWordsGD_agrees (fuel : Nat) (id : UUID) (bs : Bytes) :
    Agrees (readWordsGD fuel id bs) (Protobuf.readWords fuel id bs) := by
  unfold readWordsGD
  have hs := GD1.readWords_sound fuel id bs
  cases h : GD1.readWords fuel id bs with
  | none => intro _; exact hs.2 h
  | some o =>
    cases o with
    | none => exact agrees_depth _
    | some u => exact hs.1 u h

/-- One `uint32` varint field step under GD-1. -/
def uint32Step (wt : Nat) (rest : Bytes) : Decoded (Fin (2 ^ 32) × Bytes) := do
  check (wt == 0)
  let (n, after) ← need (readVar 5 rest)
  if h : n < 2 ^ 32 then .ok (⟨n, h⟩, after) else .error .outOfRange

/-- One `payload_encoding_id` (`< 65536`) varint field step under GD-1. -/
def encodingStep (wt : Nat) (rest : Bytes) : Decoded (Id16 × Bytes) := do
  let (v, after) ← uint32Step wt rest
  if h : v.val < 65536 then .ok (⟨v.val, h⟩, after) else .error .outOfRange

/-- One field step of `Protobuf.readAttributes d` under GD-1. -/
def attrFieldStep (d : Protobuf.Descriptor) (a : Protobuf.WireAttributes) (field wt : Nat)
    (rest : Bytes) : Decoded (Protobuf.WireAttributes × Bytes) :=
  match field with
  | 1 => do
    let (ubs, after) ← blockStep wt rest
    let id ← readWordsGD ubs.length (a.id.getD ⟨0, 0⟩) ubs
    pure ({ a with id := some id }, after)
  | 2 => do
    let (kind, after) ← codeStep wt rest
    pure ({ a with kind }, after)
  | 3 => do
    let (ubs, after) ← blockStep wt rest
    let f ← fieldsGD d ubs.length (a.source.getD {}) ubs
    pure ({ a with source := some f }, after)
  | 4 => do
    let (ubs, after) ← blockStep wt rest
    let f ← fieldsGD d ubs.length (a.sink.getD {}) ubs
    pure ({ a with sink := some f }, after)
  | 5 => do
    let (priority, after) ← codeStep wt rest
    pure ({ a with priority }, after)
  | 6 => do
    let (ttl, after) ← uint32Step wt rest
    pure ({ a with ttl }, after)
  | 7 => do
    let (pl, after) ← uint32Step wt rest
    pure ({ a with permissionLevel := some pl }, after)
  | 8 => do
    let (c, after) ← codeStep wt rest
    pure ({ a with commstatus := some c }, after)
  | 9 => do
    let (ubs, after) ← blockStep wt rest
    let rid ← readWordsGD ubs.length (a.requestId.getD ⟨0, 0⟩) ubs
    pure ({ a with requestId := some rid }, after)
  | 10 => do
    let (sbs, after) ← blockStep wt rest
    let tok ← need (Protobuf.string? sbs)
    pure ({ a with token := some tok }, after)
  | 11 => do
    let (sbs, after) ← blockStep wt rest
    let tr ← need (Protobuf.string? sbs)
    pure ({ a with traceparent := some tr }, after)
  | 12 => do
    let (enc, after) ← encodingStep wt rest
    pure ({ a with encoding := some enc }, after)
  | _ => do
    let after ← skipGD field wt rest
    pure (a, after)

/-- `Protobuf.readAttributes d` under the GD-1 scanner. -/
def readAttributesGD (d : Protobuf.Descriptor) :
    Nat → Protobuf.WireAttributes → Bytes → Decoded Protobuf.WireAttributes
  | _, a, [] => .ok a
  | 0, _, _ :: _ => .error .malformed
  | fuel + 1, a, x :: xs => do
    let (key, rest) ← need (readVar 5 (x :: xs))
    check (keyValid key)
    let (next, after) ← attrFieldStep d a (key / 8) (key % 8) rest
    readAttributesGD d fuel next after

/-- `Protobuf.finalizeAttributes d` lifted to `Decoded`. -/
def finalizeAttributesGD (d : Protobuf.Descriptor) (a : Protobuf.WireAttributes) :
    Decoded Protobuf.DecodedAttributes :=
  need (Protobuf.finalizeAttributes d a)

/-- `Protobuf.uattributes? d` under the GD-1 scanner. -/
def uattributesGD (d : Protobuf.Descriptor) (bs : Bytes) : Decoded Protobuf.DecodedAttributes := do
  let a ← readAttributesGD d bs.length {} bs
  finalizeAttributesGD d a

/-- One field step of `Protobuf.readMessage d` under GD-1. -/
def msgFieldStep (d : Protobuf.Descriptor) (acc : Protobuf.WireAttributes × Option Bytes)
    (field wt : Nat) (rest : Bytes) : Decoded ((Protobuf.WireAttributes × Option Bytes) × Bytes) :=
  if field = 1 then do
    let (abs, after) ← blockStep wt rest
    let attrs' ← readAttributesGD d abs.length acc.1 abs
    pure ((attrs', acc.2), after)
  else if field = 2 then do
    let (pbs, after) ← blockStep wt rest
    pure ((acc.1, some pbs), after)
  else do
    let after ← skipGD field wt rest
    pure (acc, after)

/-- `Protobuf.readMessage d` under the GD-1 scanner. -/
def readMessageGD (d : Protobuf.Descriptor) :
    Nat → Protobuf.WireAttributes × Option Bytes → Bytes →
      Decoded (Protobuf.WireAttributes × Option Bytes)
  | _, acc, [] => .ok acc
  | 0, _, _ :: _ => .error .malformed
  | fuel + 1, acc, x :: xs => do
    let (key, rest) ← need (readVar 5 (x :: xs))
    check (keyValid key)
    let (next, after) ← msgFieldStep d acc (key / 8) (key % 8) rest
    readMessageGD d fuel next after

/-- `Protobuf.umessage? d` under the GD-1 scanner. -/
def umessageGD (d : Protobuf.Descriptor) (bs : Bytes) : Decoded Protobuf.WireMessage := do
  let (attrs, pay) ← readMessageGD d bs.length ({}, none) bs
  let decoded ← finalizeAttributesGD d attrs
  pure { attributes := decoded, payload := pay }

private theorem codeStep_agrees (wt : Nat) (rest : Bytes) :
    Agrees (codeStep wt rest)
      (Option.bind (guard (wt = 0) : Option Unit) fun _ =>
        Option.bind (readU64 rest) fun (n, after) =>
          (int32? n).map fun c => (c, after)) := by
  unfold codeStep
  by_cases hwt : wt = 0
  · simp only [hwt, beq_self_eq_true, check, ↓reduceIte, guard, Option.pure_def,
      Option.bind_some, Bind.bind, Except.bind]
    refine agrees_bind (agrees_need _) fun ⟨n, after⟩ => ?_
    have hc := codeGD_agrees n
    cases hcn : codeGD n with
    | ok c =>
      rw [hcn] at hc; simp only [Agrees] at hc
      simp only [hc, Option.map_some, Pure.pure, Except.pure, Agrees]
    | error e =>
      rw [hcn] at hc; intro hne
      simp only [hc hne, Option.map_none]
  · have hwf : (wt == 0) = false := by simp [hwt]
    simp only [hwf, Bool.false_eq_true, check, ↓reduceIte, hwt, guard, failure,
      Alternative.failure, Option.bind_none, Bind.bind, Except.bind]
    exact agrees_none _

private theorem uint32Step_agrees (wt : Nat) (rest : Bytes) :
    Agrees (uint32Step wt rest)
      (Option.bind (guard (wt = 0) : Option Unit) fun _ =>
        Option.bind (readVar 5 rest) fun (n, after) =>
          if h : n < 2 ^ 32 then some (⟨n, h⟩, after) else none) := by
  unfold uint32Step
  by_cases hwt : wt = 0
  · simp only [hwt, beq_self_eq_true, check, ↓reduceIte, guard, Option.pure_def,
      Option.bind_some, Bind.bind, Except.bind]
    refine agrees_bind (agrees_need _) fun ⟨n, after⟩ => ?_
    by_cases h32 : n < 2 ^ 32
    · simp only [h32, ↓reduceDIte, Agrees]
    · simp only [h32, ↓reduceDIte]; exact agrees_none _
  · have hwf : (wt == 0) = false := by simp [hwt]
    simp only [hwf, Bool.false_eq_true, check, ↓reduceIte, hwt, guard, failure,
      Alternative.failure, Option.bind_none, Bind.bind, Except.bind]
    exact agrees_none _

private theorem encodingStep_agrees (wt : Nat) (rest : Bytes) :
    Agrees (encodingStep wt rest)
      (Option.bind (guard (wt = 0) : Option Unit) fun _ =>
        Option.bind (readVar 5 rest) fun (n, after) =>
          if h : n < 65536 then some (⟨n, h⟩, after) else none) := by
  unfold encodingStep uint32Step
  by_cases hwt : wt = 0
  · simp only [hwt, beq_self_eq_true, check, ↓reduceIte, guard, Option.pure_def,
      Option.bind_some, Bind.bind, Except.bind]
    cases hv : readVar 5 rest with
    | none => exact agrees_none _
    | some p =>
      obtain ⟨n, after⟩ := p
      simp only [need, Option.bind_some]
      by_cases h32 : n < 2 ^ 32
      · simp only [h32, ↓reduceDIte]
        by_cases h16 : n < 65536
        · simp only [h16, ↓reduceDIte, Agrees]
        · simp only [h16, ↓reduceDIte]; exact agrees_none _
      · have h16 : ¬ n < 65536 := by omega
        simp only [h32, h16, ↓reduceDIte]; exact agrees_none _
  · have hwf : (wt == 0) = false := by simp [hwt]
    simp only [hwf, Bool.false_eq_true, check, ↓reduceIte, hwt, guard, failure,
      Alternative.failure, Option.bind_none, Bind.bind, Except.bind]
    exact agrees_none _

private theorem blockStep_agrees (wt : Nat) (rest : Bytes) :
    Agrees (blockStep wt rest)
      (Option.bind (guard (wt = 2) : Option Unit) fun _ => readBlock rest) := by
  rw [← blockStep_eq]
  exact agrees_bind (agrees_check_decide _) fun _ => agrees_need _

private theorem opt_block_bind {α : Type} (wt : Nat) (rest : Bytes)
    (k : Bytes × Bytes → Option α) :
    (Option.bind (guard (wt = 2) : Option Unit) fun _ => Option.bind (readBlock rest) k) =
    Option.bind (Option.bind (guard (wt = 2) : Option Unit) fun _ => readBlock rest) k := by
  cases (guard (wt = 2) : Option Unit) <;> rfl

private theorem opt_code_bind {α : Type} (wt : Nat) (rest : Bytes)
    (k : Int32 → Bytes → Option α) :
    (Option.bind (guard (wt = 0) : Option Unit) fun _ =>
      Option.bind (readU64 rest) fun (n, after) =>
        Option.bind (int32? n) fun c => k c after) =
    Option.bind
      (Option.bind (guard (wt = 0) : Option Unit) fun _ =>
        Option.bind (readU64 rest) fun (n, after) =>
          (int32? n).map fun c => (c, after))
      (fun p => k p.1 p.2) := by
  cases (guard (wt = 0) : Option Unit) <;> simp only [Option.bind_none, Option.bind_some]
  cases readU64 rest <;> simp only [Option.bind_none, Option.bind_some]
  rename_i p; cases int32? p.1 <;> rfl

private theorem opt_u32_bind {α : Type} (wt : Nat) (rest : Bytes)
    (k : Fin (2 ^ 32) → Bytes → Option α) :
    (Option.bind (guard (wt = 0) : Option Unit) fun _ =>
      Option.bind (readVar 5 rest) fun (n, after) =>
        if h : n < 2 ^ 32 then k ⟨n, h⟩ after else none) =
    Option.bind
      (Option.bind (guard (wt = 0) : Option Unit) fun _ =>
        Option.bind (readVar 5 rest) fun (n, after) =>
          if h : n < 2 ^ 32 then some (⟨n, h⟩, after) else none)
      (fun p => k p.1 p.2) := by
  cases (guard (wt = 0) : Option Unit) <;> simp only [Option.bind_none, Option.bind_some]
  cases readVar 5 rest <;> simp only [Option.bind_none, Option.bind_some]
  rename_i p; by_cases h32 : p.1 < 2 ^ 32 <;> simp only [h32, ↓reduceDIte, Option.bind_some, Option.bind_none]

private theorem opt_enc_bind {α : Type} (wt : Nat) (rest : Bytes)
    (k : Id16 → Bytes → Option α) :
    (Option.bind (guard (wt = 0) : Option Unit) fun _ =>
      Option.bind (readVar 5 rest) fun (n, after) =>
        if h : n < 65536 then k ⟨n, h⟩ after else none) =
    Option.bind
      (Option.bind (guard (wt = 0) : Option Unit) fun _ =>
        Option.bind (readVar 5 rest) fun (n, after) =>
          if h : n < 65536 then some (⟨n, h⟩, after) else none)
      (fun p => k p.1 p.2) := by
  cases (guard (wt = 0) : Option Unit) <;> simp only [Option.bind_none, Option.bind_some]
  cases readVar 5 rest <;> simp only [Option.bind_none, Option.bind_some]
  rename_i p; by_cases h16 : p.1 < 65536 <;> simp only [h16, ↓reduceDIte, Option.bind_some, Option.bind_none]

theorem readAttributesGD_agrees (d : Protobuf.Descriptor) :
    ∀ (fuel : Nat) (a : Protobuf.WireAttributes) (bs : Bytes),
      Agrees (readAttributesGD d fuel a bs) (Protobuf.readAttributes d fuel a bs)
  | _, _, [] => by simp [readAttributesGD, Protobuf.readAttributes, Agrees]
  | 0, _, _ :: _ => by intro _; simp [Protobuf.readAttributes]
  | fuel + 1, a, x :: xs => by
    have ih := readAttributesGD_agrees d fuel
    unfold readAttributesGD Protobuf.readAttributes
    simp only [Option.bind_eq_bind]
    refine agrees_bind (agrees_need _) fun ⟨key, rest⟩ => ?_
    refine agrees_bind (agrees_check _) fun _ => ?_
    unfold attrFieldStep
    rcases hk : key / 8 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    · -- 0
      simp only [bind_assoc]
      exact agrees_bind (skipGD_agrees _ _ _) fun after => ih a after
    · -- 1: id
      simp only [bind_assoc]
      rw [opt_block_bind]
      refine agrees_bind (blockStep_agrees _ _) fun ⟨ubs, after⟩ => ?_
      refine agrees_bind (readWordsGD_agrees ubs.length _ ubs) fun id => ?_
      exact ih { a with id := some id } after
    · -- 2: kind
      simp only [bind_assoc]
      rw [opt_code_bind (k := fun kind after => Protobuf.readAttributes d fuel { a with kind } after)]
      exact agrees_bind (codeStep_agrees _ _) fun ⟨kind, after⟩ => ih { a with kind } after
    · -- 3: source
      simp only [bind_assoc]
      rw [opt_block_bind]
      refine agrees_bind (blockStep_agrees _ _) fun ⟨ubs, after⟩ => ?_
      refine agrees_bind (fieldsGD_agrees d ubs.length _ ubs) fun f => ?_
      exact ih { a with source := some f } after
    · -- 4: sink
      simp only [bind_assoc]
      rw [opt_block_bind]
      refine agrees_bind (blockStep_agrees _ _) fun ⟨ubs, after⟩ => ?_
      refine agrees_bind (fieldsGD_agrees d ubs.length _ ubs) fun f => ?_
      exact ih { a with sink := some f } after
    · -- 5: priority
      simp only [bind_assoc]
      rw [opt_code_bind (k := fun priority after => Protobuf.readAttributes d fuel { a with priority } after)]
      exact agrees_bind (codeStep_agrees _ _) fun ⟨priority, after⟩ => ih { a with priority } after
    · -- 6: ttl
      simp only [bind_assoc]
      rw [opt_u32_bind (k := fun ttl after => Protobuf.readAttributes d fuel { a with ttl } after)]
      exact agrees_bind (uint32Step_agrees _ _) fun ⟨ttl, after⟩ => ih { a with ttl } after
    · -- 7: permissionLevel
      simp only [bind_assoc]
      rw [opt_u32_bind (k := fun pl after => Protobuf.readAttributes d fuel { a with permissionLevel := some pl } after)]
      exact agrees_bind (uint32Step_agrees _ _) fun ⟨pl, after⟩ => ih { a with permissionLevel := some pl } after
    · -- 8: commstatus
      simp only [bind_assoc]
      rw [opt_code_bind (k := fun c after => Protobuf.readAttributes d fuel { a with commstatus := some c } after)]
      exact agrees_bind (codeStep_agrees _ _) fun ⟨c, after⟩ => ih { a with commstatus := some c } after
    · -- 9: requestId
      simp only [bind_assoc]
      rw [opt_block_bind]
      refine agrees_bind (blockStep_agrees _ _) fun ⟨ubs, after⟩ => ?_
      refine agrees_bind (readWordsGD_agrees ubs.length _ ubs) fun rid => ?_
      exact ih { a with requestId := some rid } after
    · -- 10: token
      simp only [bind_assoc]
      rw [opt_block_bind]
      refine agrees_bind (blockStep_agrees _ _) fun ⟨sbs, after⟩ => ?_
      refine agrees_bind (agrees_need _) fun tok => ?_
      exact ih { a with token := some tok } after
    · -- 11: traceparent
      simp only [bind_assoc]
      rw [opt_block_bind]
      refine agrees_bind (blockStep_agrees _ _) fun ⟨sbs, after⟩ => ?_
      refine agrees_bind (agrees_need _) fun tr => ?_
      exact ih { a with traceparent := some tr } after
    · -- 12: encoding
      simp only [bind_assoc]
      rw [opt_enc_bind (k := fun enc after => Protobuf.readAttributes d fuel { a with encoding := some enc } after)]
      exact agrees_bind (encodingStep_agrees _ _) fun ⟨enc, after⟩ => ih { a with encoding := some enc } after
    · -- ≥ 13: unknown
      simp only [bind_assoc]
      exact agrees_bind (skipGD_agrees _ _ _) fun after => ih a after

theorem uattributesGD_agrees (d : Protobuf.Descriptor) (bs : Bytes) :
    Agrees (uattributesGD d bs) (Protobuf.uattributes? d bs) :=
  agrees_bind (readAttributesGD_agrees d bs.length {} bs) fun a =>
    agrees_need (Protobuf.finalizeAttributes d a)

theorem readMessageGD_agrees (d : Protobuf.Descriptor) :
    ∀ (fuel : Nat) (acc : Protobuf.WireAttributes × Option Bytes) (bs : Bytes),
      Agrees (readMessageGD d fuel acc bs) (Protobuf.readMessage d fuel acc bs)
  | _, _, [] => by simp [readMessageGD, Protobuf.readMessage, Agrees]
  | 0, _, _ :: _ => by intro _; simp [Protobuf.readMessage]
  | fuel + 1, (attrs, pay), x :: xs => by
    have ih := readMessageGD_agrees d fuel
    unfold readMessageGD Protobuf.readMessage
    simp only [Option.bind_eq_bind]
    refine agrees_bind (agrees_need _) fun ⟨key, rest⟩ => ?_
    refine agrees_bind (agrees_check _) fun _ => ?_
    unfold msgFieldStep
    by_cases h1 : key / 8 = 1
    · simp only [h1, ↓reduceIte, bind_assoc]
      rw [opt_block_bind]
      refine agrees_bind (blockStep_agrees _ _) fun ⟨abs, after⟩ => ?_
      refine agrees_bind (readAttributesGD_agrees d abs.length attrs abs) fun attrs' => ?_
      exact ih (attrs', pay) after
    · simp only [h1, ↓reduceIte]
      by_cases h2 : key / 8 = 2
      · simp only [h2, ↓reduceIte, bind_assoc]
        rw [opt_block_bind]
        refine agrees_bind (blockStep_agrees _ _) fun ⟨pbs, after⟩ => ?_
        exact ih (attrs, some pbs) after
      · simp only [h2, ↓reduceIte, bind_assoc]
        exact agrees_bind (skipGD_agrees _ _ _) fun after => ih (attrs, pay) after

theorem umessageGD_agrees (d : Protobuf.Descriptor) (bs : Bytes) :
    Agrees (umessageGD d bs) (Protobuf.umessage? d bs) := by
  unfold umessageGD Protobuf.umessage? finalizeAttributesGD
  simp only [Option.bind_eq_bind]
  refine agrees_bind (readMessageGD_agrees d bs.length ({}, none) bs) fun ⟨attrs, pay⟩ => ?_
  have hf := agrees_need (Protobuf.finalizeAttributes d attrs)
  cases h : need (Protobuf.finalizeAttributes d attrs) with
  | ok dec =>
    rw [h] at hf; simp only [Agrees] at hf
    simp only [hf, Option.bind_some, Bind.bind, Except.bind, Pure.pure, Except.pure, Agrees]
  | error e =>
    rw [h] at hf; intro hne
    simp only [hf hne, Option.bind_none]

/-! ## Submessage merging lemmas (`read_uuid_into`, `mergeFields`, `fieldsGD_merge`, `merge_uri_fields`) -/

private theorem read_uuid_into_loop_eq (bs : Slice U8) (msb lsb : U64) (off : Usize) :
    uuid.read_uuid_into_loop bs msb lsb off = uuid.decode_uuid_loop bs msb lsb off := rfl

theorem read_uuid_into_spec (bs : Slice U8) (init_msb init_lsb : U64) :
    uuid.read_uuid_into bs init_msb init_lsb ⦃ r =>
      r ≠ .Err .OutOfRange ∧ r ≠ .Err .InvalidUuid ∧ r ≠ .Err .AuthorityTooLong ∧
      match r, readWordsGD bs.length (wordsUuid init_msb init_lsb) (absBytes bs) with
      | .Ok u, .ok su => absUuid u = su
      | .Err e, .error e' => absErr e = e'
      | _, _ => False ⦄ := by
  unfold uuid.read_uuid_into
  rw [read_uuid_into_loop_eq]
  apply WP.spec_mono (decode_uuid_loop_spec bs bs.length init_msb init_lsb 0#usize bs.length
    (by simp) (by simp) (by simp))
  intro r ⟨hres, hnor, hniu, hnal⟩
  refine ⟨hnor, hniu, hnal, ?_⟩
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at hres
  unfold readWordsGD
  rw [← hres]
  cases r with
  | Ok u => rfl
  | Err e =>
    cases e with
    | Malformed => rfl
    | OutOfRange => exact absurd rfl hnor
    | GroupDepthExceeded => rfl
    | InvalidUuid => exact absurd rfl hniu
    | AuthorityTooLong => exact absurd rfl hnal

/-- Right-biased field-wise merge of two scanned `UUri` protobuf fragments. -/
def mergeFields (acc frag : Protobuf.Fields) : Protobuf.Fields :=
  { host := match frag.host with | none => acc.host | some h => some h
    entity := match frag.entity with | none => acc.entity | some e => some e
    third := match frag.third with | none => acc.third | some t => some t
    fourth := match frag.fourth with | none => acc.fourth | some f => some f
    fifth := match frag.fifth with | none => acc.fifth | some f => some f }

private theorem mergeFields_empty (acc : Protobuf.Fields) : mergeFields acc {} = acc := by
  cases acc; rfl

private theorem uriFieldStep_merge (d : Protobuf.Descriptor) (acc init : Protobuf.Fields)
    (field wt : Nat) (rest : Bytes) :
    uriFieldStep d (mergeFields acc init) field wt rest =
      (uriFieldStep d init field wt rest).map (fun p => (mergeFields acc p.1, p.2)) := by
  unfold uriFieldStep
  by_cases h1 : field = 1
  · simp only [h1, ↓reduceIte]
    cases hb : blockStep wt rest with
    | error e => rfl
    | ok p =>
      simp only [Bind.bind, Except.bind, Except.map]
      cases hs : need (Protobuf.string? p.1) with
      | error e => rfl
      | ok h => rfl
  · simp only [h1, ↓reduceIte]
    by_cases hkn : Protobuf.knownUriNumeric (some d) field = true
    · simp only [hkn, ↓reduceIte]
      cases hu : uriScalarGD d field wt rest with
      | error e => rfl
      | ok p =>
        simp only [Bind.bind, Except.bind, Except.map]
        rcases field with _ | _ | _ | _ | _ | _ | n <;> rfl
    · simp only [hkn, Bool.false_eq_true, ↓reduceIte]
      cases hsk : skipGD field wt rest <;> rfl

/-- Parsing into an existing `Fields` accumulator is identical to parsing from empty and merging. -/
theorem fieldsGD_merge (d : Protobuf.Descriptor) :
    ∀ (k : Nat) (acc init : Protobuf.Fields) (bs : Bytes),
      fieldsGD d k (mergeFields acc init) bs = (fieldsGD d k init bs).map (mergeFields acc)
  | 0, _, _, [] => rfl
  | _ + 1, _, _, [] => rfl
  | 0, _, _, _ :: _ => rfl
  | k + 1, acc, init, x :: xs => by
    unfold fieldsGD
    cases hv : need (readVar 5 (x :: xs)) with
    | error e => rfl
    | ok p =>
      obtain ⟨key, rest⟩ := p
      simp only [Bind.bind, Except.bind]
      cases hc : check (keyValid key) with
      | error e => rfl
      | ok _ =>
        rw [uriFieldStep_merge]
        cases hs : uriFieldStep d init (key / 8) (key % 8) rest with
        | error e => rfl
        | ok q =>
          simp only [Except.map]
          exact fieldsGD_merge d k acc q.1 q.2

theorem fieldsGD_from_empty (d : Protobuf.Descriptor) (k : Nat) (acc : Protobuf.Fields) (bs : Bytes) :
    fieldsGD d k acc bs = (fieldsGD d k {} bs).map (mergeFields acc) := by
  have h := fieldsGD_merge d k acc {} bs
  rwa [mergeFields_empty] at h

theorem absRange_subslice (outer sub : Slice U8) (base a b : Nat)
    (_hbase : base + sub.length ≤ outer.length)
    (hsub : absBytes sub = absRange outer base (base + sub.length))
    (hab : a ≤ b) (hb : b ≤ sub.length) :
    absRange outer (base + a) (base + b) = absRange sub a b := by
  unfold absRange at hsub ⊢
  rw [hsub, Nat.add_sub_cancel_left, Nat.add_sub_add_left, List.drop_take, List.drop_drop,
    List.take_take, Nat.min_eq_left (by omega)]

private theorem merge_uri_fields_from_rel (d : Protobuf.Descriptor) (outer sub : Slice U8)
    (m0 frag : uri.UriFields) (base_offset : Usize)
    (sm0 sfrag : Protobuf.Fields)
    (hm0 : UriFieldsRel d outer m0 sm0) (hfrag : UriFieldsRel d sub frag sfrag)
    (hbase : base_offset.val + sub.length ≤ outer.length)
    (hsub : absBytes sub = absRange outer base_offset.val (base_offset.val + sub.length)) :
    (do
      let merged1 ← match frag.host_span with
        | none => ok m0
        | some p =>
            let (first, stop) := p
            do
            let i ← lift (core.num.Usize.wrapping_add base_offset first)
            let i1 ← lift (core.num.Usize.wrapping_add base_offset stop)
            ok { m0 with host_span := some (i, i1) }
      let merged2 ← match frag.entity with | none => ok merged1 | some _ => ok { merged1 with entity := frag.entity }
      let merged3 ← match frag.third with | none => ok merged2 | some _ => ok { merged2 with third := frag.third }
      let merged4 ← match frag.fourth with | none => ok merged3 | some _ => ok { merged3 with fourth := frag.fourth }
      match frag.fifth with | none => ok merged4 | some _ => ok { merged4 with fifth := frag.fifth }) ⦃ r =>
      UriFieldsRel d outer r (mergeFields sm0 sfrag) ⦄ := by
  have hmax : outer.length ≤ Usize.max := slice_len_le_max outer
  have hopt : ∀ (rf rm : Option U32) (sf sm : Option Nat) (lim : Nat),
      rf.map (·.val) = sf → rm.map (·.val) = sm →
      (∀ v, rf = some v → v.val < lim) → (∀ v, rm = some v → v.val < lim) →
      let r := match rf with | none => rm | some _ => rf
      r.map (·.val) = (match sf with | none => sm | some x => some x) ∧ ∀ v, r = some v → v.val < lim := by
    intro rf rm sf sm lim hrf hrm hfl hml
    cases rf with
    | none =>
      have hsf : sf = none := by cases sf <;> simp_all
      subst hsf; exact ⟨hrm, hml⟩
    | some v =>
      cases sf with
      | none => simp at hrf
      | some sv => exact ⟨hrf, hfl⟩
  have htail : ∀ (m1 : uri.UriFields),
      m1.host_span.map (fun p => absRange outer p.1.val p.2.val) =
        (mergeFields sm0 sfrag).host.map (fun s => s.toUTF8.toList) →
      (∀ p, m1.host_span = some p → p.1.val ≤ p.2.val ∧ p.2.val ≤ outer.length) →
      m1.entity = m0.entity → m1.third = m0.third → m1.fourth = m0.fourth → m1.fifth = m0.fifth →
      (do
        let merged2 ← match frag.entity with | none => ok m1 | some _ => ok { m1 with entity := frag.entity }
        let merged3 ← match frag.third with | none => ok merged2 | some _ => ok { merged2 with third := frag.third }
        let merged4 ← match frag.fourth with | none => ok merged3 | some _ => ok { merged3 with fourth := frag.fourth }
        match frag.fifth with | none => ok merged4 | some _ => ok { merged4 with fifth := frag.fifth }) ⦃ r =>
        UriFieldsRel d outer r (mergeFields sm0 sfrag) ⦄ := by
    intro m1 hm1_host hm1_hb hm1_e hm1_t hm1_fo hm1_fi
    have he := hopt frag.entity m1.entity sfrag.entity sm0.entity (Protobuf.limit d 16)
      hfrag.entity (by rw [hm1_e]; exact hm0.entity) hfrag.entity_lt (by rw [hm1_e]; exact hm0.entity_lt)
    have ht := hopt frag.third m1.third sfrag.third sm0.third (Protobuf.limit d 24)
      hfrag.third (by rw [hm1_t]; exact hm0.third) hfrag.third_lt (by rw [hm1_t]; exact hm0.third_lt)
    have hfo := hopt frag.fourth m1.fourth sfrag.fourth sm0.fourth (Protobuf.limit d 32)
      hfrag.fourth (by rw [hm1_fo]; exact hm0.fourth) hfrag.fourth_lt (by rw [hm1_fo]; exact hm0.fourth_lt)
    have hfi := hopt frag.fifth m1.fifth sfrag.fifth sm0.fifth (Protobuf.limit d 40)
      hfrag.fifth (by rw [hm1_fi]; exact hm0.fifth) hfrag.fifth_lt (by rw [hm1_fi]; exact hm0.fifth_lt)
    cases hfe : frag.entity <;> cases hft : frag.third <;> cases hffo : frag.fourth <;> cases hffi : frag.fifth <;>
      simp only [hfe, hft, hffo, hffi] at he ht hfo hfi <;>
      simp only [bind_ok, WP.spec_ok, mergeFields] <;>
      exact ⟨hm1_host, hm1_hb, he.1, ht.1, hfo.1, hfi.1, he.2, ht.2, hfo.2, hfi.2⟩
  cases hfh : frag.host_span with
  | none =>
    have hsh : sfrag.host = none := by
      have := hfrag.host; rw [hfh] at this
      cases h' : sfrag.host with | none => rfl | some _ => rw [h'] at this; simp at this
    simp only [bind_ok]
    exact htail m0 (by simp only [mergeFields, hsh]; exact hm0.host) hm0.host_bounds rfl rfl rfl rfl
  | some p =>
    obtain ⟨f, t⟩ := p
    obtain ⟨hft, htl⟩ := hfrag.host_bounds (f, t) hfh
    dsimp only at hft htl
    cases hsh : sfrag.host with
    | none => have := hfrag.host; rw [hfh, hsh] at this; simp at this
    | some host =>
      have hhb : absRange sub f.val t.val = host.toUTF8.toList := by
        have := hfrag.host; rw [hfh, hsh] at this; simpa using this
      have hf_add : (core.num.Usize.wrapping_add base_offset f).val = base_offset.val + f.val :=
        usize_wadd _ _ (by omega)
      have ht_add : (core.num.Usize.wrapping_add base_offset t).val = base_offset.val + t.val :=
        usize_wadd _ _ (by omega)
      simp only [uncurry_apply_pair, lift, bind_ok]
      refine htail _ ?_ ?_ rfl rfl rfl rfl
      · simp only [mergeFields, hsh, Option.map_some]
        exact congrArg some (by
          rw [hf_add, ht_add, absRange_subslice outer sub base_offset.val f.val t.val hbase hsub hft htl, hhb])
      · intro q hq; cases Option.some.inj hq; dsimp only; rw [hf_add, ht_add]; omega

theorem merge_uri_fields_spec (d : Protobuf.Descriptor) (outer sub : Slice U8)
    (acc : Option uri.UriFields) (frag : uri.UriFields) (base_offset : Usize)
    (sacc : Option Protobuf.Fields) (sfrag : Protobuf.Fields)
    (hacc : match acc, sacc with | none, none => True | some r, some f => UriFieldsRel d outer r f | _, _ => False)
    (hfrag : UriFieldsRel d sub frag sfrag)
    (hbase : base_offset.val + sub.length ≤ outer.length)
    (hsub : absBytes sub = absRange outer base_offset.val (base_offset.val + sub.length)) :
    uri.merge_uri_fields acc frag base_offset ⦃ r =>
      UriFieldsRel d outer r (mergeFields (sacc.getD {}) sfrag) ⦄ := by
  unfold uri.merge_uri_fields
  cases acc with
  | none =>
    cases sacc with
    | some _ => exact absurd hacc id
    | none =>
      simp only [bind_ok, Option.getD_none]
      have hm0 : UriFieldsRel d outer
          { host_span := none, entity := none, third := none, fourth := none, fifth := none } {} :=
        ⟨rfl, (fun _ h => by cases h), rfl, rfl, rfl, rfl,
          (fun _ h => by cases h), (fun _ h => by cases h),
          (fun _ h => by cases h), (fun _ h => by cases h)⟩
      exact merge_uri_fields_from_rel d outer sub _ frag base_offset {} sfrag hm0 hfrag hbase hsub
  | some prev =>
    cases sacc with
    | none => exact absurd hacc id
    | some sf =>
      simp only [bind_ok, Option.getD_some]
      exact merge_uri_fields_from_rel d outer sub prev frag base_offset sf sfrag hacc hfrag hbase hsub

/-! ## Field readers (`read_uint32_field`, `read_uuid_field`, `read_uri_submessage`, `read_utf8_field`) -/

private theorem read_block_err_is_malformed (wt : U8) (bs : Slice U8) (start : Usize)
    (hs : start.val ≤ bs.length) :
    message.read_block wt bs start ⦃ r => ∀ e, r = .Err e → e = .Malformed ⦄ := by
  unfold message.read_block
  by_cases hw : wt.val = 2
  · have hw' : ¬ (wt != 2#u8) = true := by simp; scalar_tac
    simp only [hw', Bool.false_eq_true, ↓reduceIte]
    rw [get_from bs start hs]; simp only [bind_ok]
    step with read_length_delimited_spec as ⟨o, _, _⟩
    cases o with
    | none => simp [WP.spec_ok]
    | some p =>
      obtain ⟨header, length⟩ := p
      simp [lift, bind_ok]
  · have hw' : (wt != 2#u8) = true := by simp; scalar_tac
    simp [hw', WP.spec_ok]

private theorem read_code_err_spec (wt : U8) (bs : Slice U8) (start : Usize)
    (hs : start.val ≤ bs.length) :
    status.read_code wt bs start ⦃ r =>
      r ≠ .Err .GroupDepthExceeded ∧ r ≠ .Err .InvalidUuid ∧ r ≠ .Err .AuthorityTooLong ⦄ := by
  unfold status.read_code
  by_cases hw : wt.val = 0
  · have hw' : ¬ (wt != 0#u8) = true := by simp; scalar_tac
    simp only [hw', Bool.false_eq_true, ↓reduceIte]
    rw [get_from bs start hs]; simp only [bind_ok]
    step with read_varint_spec as ⟨o, _, _⟩
    cases o with
    | none => simp
    | some p =>
      obtain ⟨val, size⟩ := p
      step with signed_code_spec val as ⟨c, _⟩
      cases c <;> simp [lift, bind_ok]
  · have hw' : (wt != 0#u8) = true := by simp; scalar_tac
    simp [hw']

theorem read_uint32_field_spec (wt : U8) (bs : Slice U8) (start : Usize)
    (hs : start.val ≤ bs.length) :
    attributes.read_uint32_field wt bs start ⦃ r =>
      r ≠ .Err .GroupDepthExceeded ∧ r ≠ .Err .InvalidUuid ∧ r ≠ .Err .AuthorityTooLong ∧
      match r, uint32Step wt.val ((absBytes bs).drop start.val) with
      | .Ok (v, stop), .ok (sv, after) =>
          v.val = sv.val ∧ start.val < stop.val ∧ stop.val ≤ bs.length ∧
          (absBytes bs).drop stop.val = after
      | .Err e, .error e' => absErr e = e'
      | _, _ => False ⦄ := by
  unfold attributes.read_uint32_field uint32Step
  by_cases hw : wt.val = 0
  · have hw' : ¬ (wt != 0#u8) = true := by simp; scalar_tac
    simp only [hw', Bool.false_eq_true, ↓reduceIte, hw, beq_self_eq_true, check]
    rw [get_from bs start hs]; simp only [bind_ok]
    step with read_uint32_spec (bs.drop start) as ⟨ru, hru, hbu⟩
    rw [absBytes_drop] at hru
    cases hrv : readVar 5 ((absBytes bs).drop start.val) with
    | none =>
      rw [hrv] at hru
      cases ru with
      | Ok _ => simp [uint32Result] at hru
      | Err ve =>
        cases ve <;> simp [uint32Result] at hru
        simp [need, absErr, Bind.bind, Except.bind]
    | some pair =>
      obtain ⟨n, after⟩ := pair
      rw [hrv] at hru; simp only [Option.map_some] at hru
      by_cases h32 : n < 2 ^ 32
      · rw [ite_eq_left h32] at hru
        cases ru with
        | Err ve => cases ve <;> simp [uint32Result] at hru
        | Ok p =>
          obtain ⟨v, sz⟩ := p
          simp only [uint32Result, Option.some.injEq, Prod.mk.injEq] at hru
          obtain ⟨hvn, hafter⟩ := hru
          obtain ⟨hsz0, hszl⟩ := hbu v sz rfl
          rw [slice_drop_length] at hszl
          have hwadd : (core.num.Usize.wrapping_add start sz).val = start.val + sz.val :=
            usize_wadd _ _ (by have := slice_len_le_max bs; omega)
          simp only [uncurry_apply_pair, lift, bind_ok, WP.spec_ok, need, Bind.bind, Except.bind,
            h32, ↓reduceDIte, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
          exact ⟨hvn, by omega, by omega, by rw [hwadd, ← List.drop_drop, hafter]⟩
      · rw [ite_eq_right h32] at hru
        cases ru with
        | Ok _ => simp [uint32Result] at hru
        | Err ve =>
          cases ve <;> simp [uint32Result] at hru
          rw [WP.spec_ok]
          simp only [need, Bind.bind, Except.bind, h32, ↓reduceDIte, absErr, ne_eq,
            core.result.Result.Err.injEq, reduceCtorEq, not_false_eq_true, and_self]
  · have hw' : (wt != 0#u8) = true := by simp; scalar_tac
    have hwf : (wt.val == 0) = false := by simp [hw]
    simp [hw', hwf, check, absErr, Bind.bind, Except.bind]

theorem read_uuid_field_spec (prev : Option up_core.uuid.UUID) (wt : U8)
    (bs : Slice U8) (start : Usize) (hs : start.val ≤ bs.length) :
    attributes.read_uuid_field prev wt bs start ⦃ r =>
      r ≠ .Err .OutOfRange ∧ r ≠ .Err .InvalidUuid ∧ r ≠ .Err .AuthorityTooLong ∧
      match r, (blockStep wt.val ((absBytes bs).drop start.val) >>= fun (ubs, after) =>
          readWordsGD ubs.length ((prev.map absUuid).getD ⟨0, 0⟩) ubs >>= fun id =>
            pure (id, after)) with
      | .Ok (u, stop), .ok (su, after) =>
          absUuid u = su ∧ start.val < stop.val ∧ stop.val ≤ bs.length ∧
          (absBytes bs).drop stop.val = after
      | .Err e, .error e' => absErr e = e'
      | _, _ => False ⦄ := by
  unfold attributes.read_uuid_field
  obtain ⟨rb, hrb_eq, hrb, hbb⟩ := ok_of_spec (read_block_spec wt bs start hs)
  have hrmal := read_block_err_is_malformed wt bs start hs
  rw [hrb_eq, WP.spec_ok] at hrmal
  rw [hrb_eq, bind_ok, ← hrb]
  cases rb with
  | Err e =>
    obtain rfl := hrmal e rfl
    simp [blockOut, absErr, Bind.bind, Except.bind]
  | Ok span =>
    obtain ⟨first, stop⟩ := span
    obtain ⟨hsf, hft, hst⟩ := hbb first stop rfl
    simp only [uncurry_apply_pair, blockOut, Bind.bind, Except.bind]
    step with byte_span_spec bs first stop as ⟨osub, hosub⟩
    simp only [hft, hst, and_self, ↓reduceIte] at hosub
    cases osub with
    | none => simp at hosub
    | some sub =>
      simp only [Option.map_some, Option.some.injEq] at hosub
      have hlen_sub : sub.length = (absRange bs first.val stop.val).length := by
        rw [← hosub, absBytes_length]
      have hinit : (match prev with
          | none => ok (0#u64, 0#u64)
          | some existing => do
              let i ← up_core.uuid.UUID.impl.msb existing
              let i1 ← up_core.uuid.UUID.impl.lsb existing
              ok (i, i1)) ⦃ pair => wordsUuid pair.1 pair.2 = (prev.map absUuid).getD ⟨0, 0⟩ ⦄ := by
        cases prev with
        | none => simp [wordsUuid]
        | some u =>
          step with msb_spec u as ⟨mu, _, hmu⟩
          step with lsb_spec u as ⟨lu, _, hlu⟩
          exact uuid_eq_of _ _ (by simp [wordsUuid, hmu]) (by simp [wordsUuid, hlu])
      step with hinit as ⟨init_msb, init_lsb, hwords⟩
      step with read_uuid_into_spec sub init_msb init_lsb as ⟨ru, hnor, hniu, hnal, hru⟩
      rw [hosub, hlen_sub, hwords] at hru
      cases hrw : readWordsGD (absRange bs first.val stop.val).length
          ((prev.map absUuid).getD ⟨0, 0⟩) (absRange bs first.val stop.val) with
      | error e' =>
        rw [hrw] at hru
        cases ru with
        | Ok _ => exact absurd hru False.elim
        | Err err =>
          cases err with
          | Malformed => rw [WP.spec_ok]; exact ⟨by simp, by simp, by simp, hru⟩
          | GroupDepthExceeded => rw [WP.spec_ok]; exact ⟨by simp, by simp, by simp, hru⟩
          | OutOfRange => exact absurd rfl hnor
          | InvalidUuid => exact absurd rfl hniu
          | AuthorityTooLong => exact absurd rfl hnal
      | ok su =>
        rw [hrw] at hru
        cases ru with
        | Err _ => exact absurd hru False.elim
        | Ok merged =>
          simp only [WP.spec_ok, Except.pure, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
          exact ⟨hru, by omega, hst, trivial⟩

theorem read_uri_submessage_spec (d : uri.UriDescriptor) (outer : Slice U8)
    (prev : Option uri.UriFields) (sprev : Option Protobuf.Fields)
    (hprev : match prev, sprev with
      | none, none => True
      | some r, some f => UriFieldsRel (absDesc d) outer r f
      | _, _ => False)
    (wt : U8) (bs : Slice U8) (start base : Usize)
    (hs : start.val ≤ bs.length)
    (hbase : base.val + bs.length ≤ outer.length)
    (hsub_outer : absBytes bs = absRange outer base.val (base.val + bs.length)) :
    attributes.read_uri_submessage d prev wt bs start base ⦃ r =>
      r ≠ .Err .InvalidUuid ∧ r ≠ .Err .AuthorityTooLong ∧
      match r, (blockStep wt.val ((absBytes bs).drop start.val) >>= fun (ubs, after) =>
          fieldsGD (absDesc d) ubs.length (sprev.getD {}) ubs >>= fun f =>
            pure (f, after)) with
      | .Ok (uf, stop), .ok (sf, after) =>
          UriFieldsRel (absDesc d) outer uf sf ∧ start.val < stop.val ∧ stop.val ≤ bs.length ∧
          (absBytes bs).drop stop.val = after
      | .Err e, .error e' => absErr e = e'
      | _, _ => False ⦄ := by
  unfold attributes.read_uri_submessage
  obtain ⟨rb, hrb_eq, hrb, hbb⟩ := ok_of_spec (read_block_spec wt bs start hs)
  have hrmal := read_block_err_is_malformed wt bs start hs
  rw [hrb_eq, WP.spec_ok] at hrmal
  rw [hrb_eq, bind_ok, ← hrb]
  cases rb with
  | Err e =>
    obtain rfl := hrmal e rfl
    simp [blockOut, absErr, Bind.bind, Except.bind]
  | Ok span =>
    obtain ⟨first, stop⟩ := span
    obtain ⟨hsf, hft, hst⟩ := hbb first stop rfl
    simp only [uncurry_apply_pair, blockOut, Bind.bind, Except.bind]
    step with byte_span_spec bs first stop as ⟨osub, hosub⟩
    simp only [hft, hst, and_self, ↓reduceIte] at hosub
    cases osub with
    | none => simp at hosub
    | some sub =>
      simp only [Option.map_some, Option.some.injEq] at hosub
      have hlen_sub : sub.length = stop.val - first.val := by
        rw [← absBytes_length, hosub, absRange_length bs first.val stop.val hft hst]
      have hlen_rng : (absRange bs first.val stop.val).length = sub.length := by
        rw [← hosub, absBytes_length]
      step with read_uri_fields_spec d sub as ⟨rf, hrf_all⟩
      obtain ⟨hniu, hnal, hrf⟩ := hrf_all
      rw [hlen_rng, fieldsGD_from_empty]
      rw [hosub] at hrf
      cases hfg : fieldsGD (absDesc d) sub.length {} (absRange bs first.val stop.val) with
      | error e' =>
        rw [hfg] at hrf
        cases rf with
        | Ok _ => exact absurd hrf False.elim
        | Err err =>
          cases err with
          | Malformed => rw [WP.spec_ok]; exact ⟨by simp, by simp, hrf⟩
          | OutOfRange => rw [WP.spec_ok]; exact ⟨by simp, by simp, hrf⟩
          | GroupDepthExceeded => rw [WP.spec_ok]; exact ⟨by simp, by simp, hrf⟩
          | InvalidUuid => exact absurd rfl hniu
          | AuthorityTooLong => exact absurd rfl hnal
      | ok sfrag =>
        rw [hfg] at hrf
        cases rf with
        | Err _ => exact absurd hrf False.elim
        | Ok fields =>
          have hmax : outer.length ≤ Usize.max := slice_len_le_max outer
          have hbf_val : (core.num.Usize.wrapping_add base first).val = base.val + first.val :=
            usize_wadd _ _ (by omega)
          have hbf_le : (core.num.Usize.wrapping_add base first).val + sub.length ≤ outer.length := by
            rw [hbf_val, hlen_sub]; omega
          have hsub_in_outer : absBytes sub =
              absRange outer (core.num.Usize.wrapping_add base first).val
                ((core.num.Usize.wrapping_add base first).val + sub.length) := by
            rw [hbf_val, hlen_sub, show base.val + first.val + (stop.val - first.val) = base.val + stop.val by omega,
              absRange_subslice outer bs base.val first.val stop.val hbase hsub_outer hft hst, hosub]
          simp only [lift, bind_ok]
          step with merge_uri_fields_spec (absDesc d) outer sub prev fields
            (core.num.Usize.wrapping_add base first) sprev sfrag hprev hrf hbf_le hsub_in_outer
            as ⟨uf, huf⟩
          simp only [Except.map, Except.pure,
            ne_eq, reduceCtorEq, not_false_eq_true, true_and]
          exact ⟨huf, by omega, hst, trivial⟩

theorem read_utf8_field_spec (outer : Slice U8) (wt : U8) (bs : Slice U8) (start base : Usize)
    (hs : start.val ≤ bs.length)
    (hbase : base.val + bs.length ≤ outer.length)
    (hsub_outer : absBytes bs = absRange outer base.val (base.val + bs.length)) :
    attributes.read_utf8_field wt bs start base ⦃ r =>
      r ≠ .Err .OutOfRange ∧ r ≠ .Err .GroupDepthExceeded ∧ r ≠ .Err .InvalidUuid ∧
      r ≠ .Err .AuthorityTooLong ∧
      match r, (blockStep wt.val ((absBytes bs).drop start.val) >>= fun (sbs, after) =>
          need (Protobuf.string? sbs) >>= fun s => pure (s, after)) with
      | .Ok (span, stop), .ok (s, after) =>
          span.1.val ≤ span.2.val ∧ span.2.val ≤ outer.length ∧
          absRange outer span.1.val span.2.val = s.toUTF8.toList ∧
          start.val < stop.val ∧ stop.val ≤ bs.length ∧ (absBytes bs).drop stop.val = after
      | .Err e, .error e' => absErr e = e'
      | _, _ => False ⦄ := by
  unfold attributes.read_utf8_field
  obtain ⟨rb, hrb_eq, hrb, hbb⟩ := ok_of_spec (read_block_spec wt bs start hs)
  have hrmal := read_block_err_is_malformed wt bs start hs
  rw [hrb_eq, WP.spec_ok] at hrmal
  rw [hrb_eq, bind_ok, ← hrb]
  cases rb with
  | Err e =>
    obtain rfl := hrmal e rfl
    simp [blockOut, absErr, Bind.bind, Except.bind]
  | Ok span =>
    obtain ⟨first, stop⟩ := span
    obtain ⟨hsf, hft, hst⟩ := hbb first stop rfl
    simp only [uncurry_apply_pair, blockOut, Bind.bind, Except.bind]
    step with utf8_range_spec bs first stop hft hst as ⟨b, hb⟩
    cases hs8 : Protobuf.string? (absRange bs first.val stop.val) with
    | none =>
      rw [hs8] at hb
      simp [hb, need, absErr]
    | some text =>
      rw [hs8] at hb
      simp only [Option.isSome_some] at hb
      have hmax : outer.length ≤ Usize.max := slice_len_le_max outer
      have hf_add : (core.num.Usize.wrapping_add base first).val = base.val + first.val :=
        usize_wadd _ _ (by omega)
      have ht_add : (core.num.Usize.wrapping_add base stop).val = base.val + stop.val :=
        usize_wadd _ _ (by omega)
      simp only [hb, ↓reduceIte, lift, bind_ok, WP.spec_ok, need, Except.pure, ne_eq, reduceCtorEq,
        not_false_eq_true, true_and]
      refine ⟨by omega, by omega, ?_, by omega, hst, trivial⟩
      rw [hf_add, ht_add, absRange_subslice outer bs base.val first.val stop.val hbase hsub_outer hft hst]
      exact (string?_toUTF8 hs8).symm

/-! ## `AttrFieldsRel`, `read_attributes_field`, `read_attributes_into` -/

/-- Invariant tying scanned `AttrFields` (spans indexed into `outer`) to `Protobuf.WireAttributes`. -/
structure AttrFieldsRel (d : Protobuf.Descriptor) (outer : Slice U8)
    (r : attributes.AttrFields) (a : Protobuf.WireAttributes) : Prop where
  id : r.id.map absUuid = a.id
  kind_raw : absI32 r.kind_raw = a.kind
  source : match r.source, a.source with
    | none, none => True
    | some rf, some sf => UriFieldsRel d outer rf sf
    | _, _ => False
  sink : match r.sink, a.sink with
    | none, none => True
    | some rf, some sf => UriFieldsRel d outer rf sf
    | _, _ => False
  priority : absI32 r.priority = a.priority
  ttl : r.ttl.val = a.ttl.val
  permission_level : r.permission_level.map (·.val) = a.permissionLevel.map (·.val)
  commstatus : r.commstatus.map absCode = a.commstatus
  request_id : r.request_id.map absUuid = a.requestId
  token : r.token_span.map (fun p => absRange outer p.1.val p.2.val) =
    a.token.map (fun s => s.toUTF8.toList)
  token_bounds : ∀ p, r.token_span = some p → p.1.val ≤ p.2.val ∧ p.2.val ≤ outer.length
  traceparent : r.traceparent_span.map (fun p => absRange outer p.1.val p.2.val) =
    a.traceparent.map (fun s => s.toUTF8.toList)
  traceparent_bounds : ∀ p, r.traceparent_span = some p → p.1.val ≤ p.2.val ∧ p.2.val ≤ outer.length
  encoding : r.encoding.map (·.val) = a.encoding.map (·.val)

theorem attr_fields_empty_rel (d : Protobuf.Descriptor) (outer : Slice U8) :
    AttrFieldsRel d outer attributes.AttrFields.impl.EMPTY {} := by
  unfold attributes.AttrFields.impl.EMPTY
  exact {
    id := rfl
    kind_raw := by simp [absI32]
    source := trivial
    sink := trivial
    priority := by simp [absI32]
    ttl := rfl
    permission_level := rfl
    commstatus := rfl
    request_id := rfl
    token := rfl
    token_bounds := fun _ h => by cases h
    traceparent := rfl
    traceparent_bounds := fun _ h => by cases h
    encoding := rfl
  }

theorem encoding_limit_val : attributes.ENCODING_LIMIT.val = 65536 := by
  unfold attributes.ENCODING_LIMIT; rfl

/-- Step outcome for `read_attributes_field`. -/
def AttrStepOut (d : Protobuf.Descriptor) (outer bs : Slice U8) (start : Nat)
    (r : (core.result.Result Usize message.DecodeError) × attributes.AttrFields)
    (g : Decoded (Protobuf.WireAttributes × Bytes)) : Prop :=
  r.1 ≠ .Err .InvalidUuid ∧ r.1 ≠ .Err .AuthorityTooLong ∧
  match r.1, g with
  | .Ok stop, .ok (a', after) =>
      start ≤ stop.val ∧ stop.val ≤ bs.length ∧ AttrFieldsRel d outer r.2 a' ∧
      (absBytes bs).drop stop.val = after
  | .Err e, .error e' => absErr e = e'
  | _, _ => False

theorem read_attributes_field_spec (d : uri.UriDescriptor) (outer : Slice U8)
    (acc : attributes.AttrFields) (a : Protobuf.WireAttributes)
    (key : tag.WireTag) (bs : Slice U8) (start base : Usize)
    (hs : start.val ≤ bs.length)
    (hbase : base.val + bs.length ≤ outer.length)
    (hsub_outer : absBytes bs = absRange outer base.val (base.val + bs.length))
    (hrel : AttrFieldsRel (absDesc d) outer acc a) :
    attributes.read_attributes_field d acc key bs start base ⦃ r =>
      AttrStepOut (absDesc d) outer bs start.val r
        (attrFieldStep (absDesc d) a key.field_num.val key.kind.val ((absBytes bs).drop start.val)) ⦄ := by
  unfold attributes.read_attributes_field
  simp only [tag.WireTag.impl.field_number, tag.WireTag.impl.wire_type, bind_ok]
  set fn := key.field_num
  set wt := key.kind
  by_cases h1 : fn.val = 1
  · have h1' : fn = 1#u32 := by scalar_tac
    simp only [h1', ↓reduceIte, attrFieldStep, show (1#u32).val = 1 from rfl]
    step with read_uuid_field_spec acc.id wt bs start hs as ⟨ru, _, hniu, hnal, hru⟩
    rw [hrel.id] at hru
    cases hblk : blockStep wt.val ((absBytes bs).drop start.val) with
    | error e' =>
      rw [hblk] at hru
      simp only [Bind.bind, Except.bind] at hru ⊢
      cases ru with
      | Ok _ => exact absurd hru False.elim
      | Err err =>
        cases err with
        | Malformed => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
        | OutOfRange => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
        | GroupDepthExceeded => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
        | InvalidUuid => exact absurd rfl hniu
        | AuthorityTooLong => exact absurd rfl hnal
    | ok bp =>
      obtain ⟨ubs, after⟩ := bp
      rw [hblk] at hru
      simp only [Bind.bind, Except.bind] at hru ⊢
      cases hm : readWordsGD ubs.length (a.id.getD ⟨0, 0⟩) ubs with
      | error e' =>
        rw [hm] at hru
        cases ru with
        | Ok _ => exact absurd hru False.elim
        | Err err =>
          cases err with
          | Malformed => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
          | OutOfRange => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
          | GroupDepthExceeded => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
          | InvalidUuid => exact absurd rfl hniu
          | AuthorityTooLong => exact absurd rfl hnal
      | ok su =>
        rw [hm] at hru
        cases ru with
        | Err _ => exact absurd hru False.elim
        | Ok p =>
          obtain ⟨merged, stop⟩ := p
          obtain ⟨hmu, hlt, hst, hafter⟩ := hru
          change ok _ ⦃ _ ⦄
          simp only [WP.spec_ok, AttrStepOut, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
          exact ⟨by omega, hst, { hrel with id := by simp [hmu] }, hafter⟩
  · have h1' : ¬ fn = 1#u32 := by scalar_tac
    simp only [h1', ↓reduceIte]
    by_cases h2 : fn.val = 2
    · have h2' : fn = 2#u32 := by scalar_tac
      simp only [h2', ↓reduceIte, attrFieldStep, show (2#u32).val = 2 from rfl]
      obtain ⟨rc, hrc_eq, hrc, hbc⟩ := ok_of_spec (read_code_spec wt bs start hs)
      have hcerr := read_code_err_spec wt bs start hs
      rw [hrc_eq, WP.spec_ok] at hcerr
      obtain ⟨_, hniu, hnal⟩ := hcerr
      rw [hrc_eq, bind_ok, ← hrc]
      cases rc with
      | Err err =>
        cases err with
        | Malformed => rw [WP.spec_ok]; exact ⟨by simp, by simp, rfl⟩
        | OutOfRange => rw [WP.spec_ok]; exact ⟨by simp, by simp, rfl⟩
        | GroupDepthExceeded => rw [WP.spec_ok]; exact ⟨by simp, by simp, rfl⟩
        | InvalidUuid => exact absurd rfl hniu
        | AuthorityTooLong => exact absurd rfl hnal
      | Ok p =>
        obtain ⟨val, stop⟩ := p
        obtain ⟨hlt, hst⟩ := hbc val stop rfl
        change ok _ ⦃ _ ⦄
        simp only [codeOut, Bind.bind, Except.bind, WP.spec_ok,
          AttrStepOut, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
        exact ⟨by omega, hst, { hrel with kind_raw := rfl }, rfl⟩
    · have h2' : ¬ fn = 2#u32 := by scalar_tac
      simp only [h2', ↓reduceIte]
      by_cases h3 : fn.val = 3
      · have h3' : fn = 3#u32 := by scalar_tac
        simp only [h3', ↓reduceIte, attrFieldStep, show (3#u32).val = 3 from rfl]
        step with read_uri_submessage_spec d outer acc.source a.source hrel.source wt bs start base
          hs hbase hsub_outer as ⟨ru, hniu, hnal, hru⟩
        cases hblk : blockStep wt.val ((absBytes bs).drop start.val) with
        | error e' =>
          rw [hblk] at hru
          simp only [Bind.bind, Except.bind] at hru ⊢
          cases ru with
          | Ok _ => exact absurd hru False.elim
          | Err err =>
            cases err with
            | Malformed => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
            | OutOfRange => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
            | GroupDepthExceeded => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
            | InvalidUuid => exact absurd rfl hniu
            | AuthorityTooLong => exact absurd rfl hnal
        | ok bp =>
          obtain ⟨ubs, after⟩ := bp
          rw [hblk] at hru
          simp only [Bind.bind, Except.bind] at hru ⊢
          cases hm : fieldsGD (absDesc d) ubs.length (a.source.getD {}) ubs with
          | error e' =>
            rw [hm] at hru
            cases ru with
            | Ok _ => exact absurd hru False.elim
            | Err err =>
              cases err with
              | Malformed => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
              | OutOfRange => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
              | GroupDepthExceeded => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
              | InvalidUuid => exact absurd rfl hniu
              | AuthorityTooLong => exact absurd rfl hnal
          | ok sf =>
            rw [hm] at hru
            cases ru with
            | Err _ => exact absurd hru False.elim
            | Ok p =>
              obtain ⟨merged, stop⟩ := p
              obtain ⟨hmf, hlt, hst, hafter⟩ := hru
              change ok _ ⦃ _ ⦄
              simp only [WP.spec_ok, AttrStepOut, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
              exact ⟨by omega, hst, { hrel with source := hmf }, hafter⟩
      · have h3' : ¬ fn = 3#u32 := by scalar_tac
        simp only [h3', ↓reduceIte]
        by_cases h4 : fn.val = 4
        · have h4' : fn = 4#u32 := by scalar_tac
          simp only [h4', ↓reduceIte, attrFieldStep, show (4#u32).val = 4 from rfl]
          step with read_uri_submessage_spec d outer acc.sink a.sink hrel.sink wt bs start base
            hs hbase hsub_outer as ⟨ru, hniu, hnal, hru⟩
          cases hblk : blockStep wt.val ((absBytes bs).drop start.val) with
          | error e' =>
            rw [hblk] at hru
            simp only [Bind.bind, Except.bind] at hru ⊢
            cases ru with
            | Ok _ => exact absurd hru False.elim
            | Err err =>
              cases err with
              | Malformed => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
              | OutOfRange => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
              | GroupDepthExceeded => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
              | InvalidUuid => exact absurd rfl hniu
              | AuthorityTooLong => exact absurd rfl hnal
          | ok bp =>
            obtain ⟨ubs, after⟩ := bp
            rw [hblk] at hru
            simp only [Bind.bind, Except.bind] at hru ⊢
            cases hm : fieldsGD (absDesc d) ubs.length (a.sink.getD {}) ubs with
            | error e' =>
              rw [hm] at hru
              cases ru with
              | Ok _ => exact absurd hru False.elim
              | Err err =>
                cases err with
                | Malformed => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                | OutOfRange => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                | GroupDepthExceeded => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                | InvalidUuid => exact absurd rfl hniu
                | AuthorityTooLong => exact absurd rfl hnal
            | ok sf =>
              rw [hm] at hru
              cases ru with
              | Err _ => exact absurd hru False.elim
              | Ok p =>
                obtain ⟨merged, stop⟩ := p
                obtain ⟨hmf, hlt, hst, hafter⟩ := hru
                change ok _ ⦃ _ ⦄
                simp only [WP.spec_ok, AttrStepOut, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
                exact ⟨by omega, hst, { hrel with sink := hmf }, hafter⟩
        · have h4' : ¬ fn = 4#u32 := by scalar_tac
          simp only [h4', ↓reduceIte]
          by_cases h5 : fn.val = 5
          · have h5' : fn = 5#u32 := by scalar_tac
            simp only [h5', ↓reduceIte, attrFieldStep, show (5#u32).val = 5 from rfl]
            obtain ⟨rc, hrc_eq, hrc, hbc⟩ := ok_of_spec (read_code_spec wt bs start hs)
            have hcerr := read_code_err_spec wt bs start hs
            rw [hrc_eq, WP.spec_ok] at hcerr
            obtain ⟨_, hniu, hnal⟩ := hcerr
            rw [hrc_eq, bind_ok, ← hrc]
            cases rc with
            | Err err =>
              cases err with
              | Malformed => rw [WP.spec_ok]; exact ⟨by simp, by simp, rfl⟩
              | OutOfRange => rw [WP.spec_ok]; exact ⟨by simp, by simp, rfl⟩
              | GroupDepthExceeded => rw [WP.spec_ok]; exact ⟨by simp, by simp, rfl⟩
              | InvalidUuid => exact absurd rfl hniu
              | AuthorityTooLong => exact absurd rfl hnal
            | Ok p =>
              obtain ⟨val, stop⟩ := p
              obtain ⟨hlt, hst⟩ := hbc val stop rfl
              change ok _ ⦃ _ ⦄
              simp only [codeOut, Bind.bind, Except.bind, Pure.pure, Except.pure, WP.spec_ok,
                AttrStepOut, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
              exact ⟨by omega, hst, { hrel with priority := rfl }, trivial⟩
          · have h5' : ¬ fn = 5#u32 := by scalar_tac
            simp only [h5', ↓reduceIte]
            by_cases h6 : fn.val = 6
            · have h6' : fn = 6#u32 := by scalar_tac
              simp only [h6', ↓reduceIte, attrFieldStep, show (6#u32).val = 6 from rfl]
              step with read_uint32_field_spec wt bs start hs as ⟨ru, _, hniu, hnal, hru⟩
              cases hg : uint32Step wt.val ((absBytes bs).drop start.val) with
              | error e' =>
                rw [hg] at hru
                cases ru with
                | Ok _ => exact absurd hru False.elim
                | Err err =>
                  cases err with
                  | Malformed => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                  | OutOfRange => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                  | GroupDepthExceeded => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                  | InvalidUuid => exact absurd rfl hniu
                  | AuthorityTooLong => exact absurd rfl hnal
              | ok pair =>
                obtain ⟨sv, after⟩ := pair
                rw [hg] at hru
                cases ru with
                | Err _ => exact absurd hru False.elim
                | Ok p =>
                  obtain ⟨val, stop⟩ := p
                  obtain ⟨hv, hlt, hst, hafter⟩ := hru
                  change ok _ ⦃ _ ⦄
                  simp only [Bind.bind, Except.bind, Except.pure, WP.spec_ok,
                    AttrStepOut, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
                  exact ⟨by omega, hst, { hrel with ttl := hv }, hafter⟩
            · have h6' : ¬ fn = 6#u32 := by scalar_tac
              simp only [h6', ↓reduceIte]
              by_cases h7 : fn.val = 7
              · have h7' : fn = 7#u32 := by scalar_tac
                simp only [h7', ↓reduceIte, attrFieldStep, show (7#u32).val = 7 from rfl]
                step with read_uint32_field_spec wt bs start hs as ⟨ru, _, hniu, hnal, hru⟩
                cases hg : uint32Step wt.val ((absBytes bs).drop start.val) with
                | error e' =>
                  rw [hg] at hru
                  cases ru with
                  | Ok _ => exact absurd hru False.elim
                  | Err err =>
                    cases err with
                    | Malformed => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                    | OutOfRange => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                    | GroupDepthExceeded => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                    | InvalidUuid => exact absurd rfl hniu
                    | AuthorityTooLong => exact absurd rfl hnal
                | ok pair =>
                  obtain ⟨sv, after⟩ := pair
                  rw [hg] at hru
                  cases ru with
                  | Err _ => exact absurd hru False.elim
                  | Ok p =>
                    obtain ⟨val, stop⟩ := p
                    obtain ⟨hv, hlt, hst, hafter⟩ := hru
                    change ok _ ⦃ _ ⦄
                    simp only [Bind.bind, Except.bind, Except.pure, WP.spec_ok,
                      AttrStepOut, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
                    exact ⟨by omega, hst, { hrel with permission_level := by simp [hv] }, hafter⟩
              · have h7' : ¬ fn = 7#u32 := by scalar_tac
                simp only [h7', ↓reduceIte]
                by_cases h8 : fn.val = 8
                · have h8' : fn = 8#u32 := by scalar_tac
                  simp only [h8', ↓reduceIte, attrFieldStep, show (8#u32).val = 8 from rfl]
                  obtain ⟨rc, hrc_eq, hrc, hbc⟩ := ok_of_spec (read_code_spec wt bs start hs)
                  have hcerr := read_code_err_spec wt bs start hs
                  rw [hrc_eq, WP.spec_ok] at hcerr
                  obtain ⟨_, hniu, hnal⟩ := hcerr
                  rw [hrc_eq, bind_ok, ← hrc]
                  cases rc with
                  | Err err =>
                    cases err with
                    | Malformed => rw [WP.spec_ok]; exact ⟨by simp, by simp, rfl⟩
                    | OutOfRange => rw [WP.spec_ok]; exact ⟨by simp, by simp, rfl⟩
                    | GroupDepthExceeded => rw [WP.spec_ok]; exact ⟨by simp, by simp, rfl⟩
                    | InvalidUuid => exact absurd rfl hniu
                    | AuthorityTooLong => exact absurd rfl hnal
                  | Ok p =>
                    obtain ⟨val, stop⟩ := p
                    obtain ⟨hlt, hst⟩ := hbc val stop rfl
                    dsimp
                    step with ustatuscode_from_raw_spec val as ⟨uc, huc⟩
                    simp only [codeOut, Bind.bind, Except.bind, Except.pure,
                      AttrStepOut, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
                    exact ⟨by omega, hst, { hrel with commstatus := by simp only [Option.map_some, absCode, absI32, huc] }, trivial⟩
                · have h8' : ¬ fn = 8#u32 := by scalar_tac
                  simp only [h8', ↓reduceIte]
                  by_cases h9 : fn.val = 9
                  · have h9' : fn = 9#u32 := by scalar_tac
                    simp only [h9', ↓reduceIte, attrFieldStep, show (9#u32).val = 9 from rfl]
                    step with read_uuid_field_spec acc.request_id wt bs start hs as ⟨ru, _, hniu, hnal, hru⟩
                    rw [hrel.request_id] at hru
                    cases hblk : blockStep wt.val ((absBytes bs).drop start.val) with
                    | error e' =>
                      rw [hblk] at hru
                      simp only [Bind.bind, Except.bind] at hru ⊢
                      cases ru with
                      | Ok _ => exact absurd hru False.elim
                      | Err err =>
                        cases err with
                        | Malformed => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                        | OutOfRange => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                        | GroupDepthExceeded => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                        | InvalidUuid => exact absurd rfl hniu
                        | AuthorityTooLong => exact absurd rfl hnal
                    | ok bp =>
                      obtain ⟨ubs, after⟩ := bp
                      rw [hblk] at hru
                      simp only [Bind.bind, Except.bind] at hru ⊢
                      cases hm : readWordsGD ubs.length (a.requestId.getD ⟨0, 0⟩) ubs with
                      | error e' =>
                        rw [hm] at hru
                        cases ru with
                        | Ok _ => exact absurd hru False.elim
                        | Err err =>
                          cases err with
                          | Malformed => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                          | OutOfRange => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                          | GroupDepthExceeded => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                          | InvalidUuid => exact absurd rfl hniu
                          | AuthorityTooLong => exact absurd rfl hnal
                      | ok su =>
                        rw [hm] at hru
                        cases ru with
                        | Err _ => exact absurd hru False.elim
                        | Ok p =>
                          obtain ⟨merged, stop⟩ := p
                          obtain ⟨hmu, hlt, hst, hafter⟩ := hru
                          change ok _ ⦃ _ ⦄
                          simp only [WP.spec_ok, AttrStepOut, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
                          exact ⟨by omega, hst, { hrel with request_id := by simp [hmu] }, hafter⟩
                  · have h9' : ¬ fn = 9#u32 := by scalar_tac
                    simp only [h9', ↓reduceIte]
                    by_cases h10 : fn.val = 10
                    · have h10' : fn = 10#u32 := by scalar_tac
                      simp only [h10', ↓reduceIte, attrFieldStep, show (10#u32).val = 10 from rfl]
                      step with read_utf8_field_spec outer wt bs start base hs hbase hsub_outer
                        as ⟨ru, _, _, hniu, hnal, hru⟩
                      cases hblk : blockStep wt.val ((absBytes bs).drop start.val) with
                      | error e' =>
                        rw [hblk] at hru
                        simp only [Bind.bind, Except.bind] at hru ⊢
                        cases ru with
                        | Ok _ => exact absurd hru False.elim
                        | Err err =>
                          cases err with
                          | Malformed => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                          | OutOfRange => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                          | GroupDepthExceeded => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                          | InvalidUuid => exact absurd rfl hniu
                          | AuthorityTooLong => exact absurd rfl hnal
                      | ok bp =>
                        obtain ⟨sbs, after⟩ := bp
                        rw [hblk] at hru
                        simp only [Bind.bind, Except.bind] at hru ⊢
                        cases hm : need (Protobuf.string? sbs) with
                        | error e' =>
                          rw [hm] at hru
                          cases ru with
                          | Ok _ => exact absurd hru False.elim
                          | Err err =>
                            cases err with
                            | Malformed => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                            | OutOfRange => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                            | GroupDepthExceeded => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                            | InvalidUuid => exact absurd rfl hniu
                            | AuthorityTooLong => exact absurd rfl hnal
                        | ok s =>
                          rw [hm] at hru
                          cases ru with
                          | Err _ => exact absurd hru False.elim
                          | Ok p =>
                            obtain ⟨span, stop⟩ := p
                            obtain ⟨hsp1, hsp2, hspb, hlt, hst, hafter⟩ := hru
                            change ok _ ⦃ _ ⦄
                            simp only [WP.spec_ok, AttrStepOut, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
                            refine ⟨by omega, hst, { hrel with
                              token := by simp [hspb]
                              token_bounds := fun q hq => by cases Option.some.inj hq; exact ⟨hsp1, hsp2⟩ }, hafter⟩
                    · have h10' : ¬ fn = 10#u32 := by scalar_tac
                      simp only [h10', ↓reduceIte]
                      by_cases h11 : fn.val = 11
                      · have h11' : fn = 11#u32 := by scalar_tac
                        simp only [h11', ↓reduceIte, attrFieldStep, show (11#u32).val = 11 from rfl]
                        step with read_utf8_field_spec outer wt bs start base hs hbase hsub_outer
                          as ⟨ru, _, _, hniu, hnal, hru⟩
                        cases hblk : blockStep wt.val ((absBytes bs).drop start.val) with
                        | error e' =>
                          rw [hblk] at hru
                          simp only [Bind.bind, Except.bind] at hru ⊢
                          cases ru with
                          | Ok _ => exact absurd hru False.elim
                          | Err err =>
                            cases err with
                            | Malformed => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                            | OutOfRange => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                            | GroupDepthExceeded => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                            | InvalidUuid => exact absurd rfl hniu
                            | AuthorityTooLong => exact absurd rfl hnal
                        | ok bp =>
                          obtain ⟨sbs, after⟩ := bp
                          rw [hblk] at hru
                          simp only [Bind.bind, Except.bind] at hru ⊢
                          cases hm : need (Protobuf.string? sbs) with
                          | error e' =>
                            rw [hm] at hru
                            cases ru with
                            | Ok _ => exact absurd hru False.elim
                            | Err err =>
                              cases err with
                              | Malformed => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                              | OutOfRange => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                              | GroupDepthExceeded => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                              | InvalidUuid => exact absurd rfl hniu
                              | AuthorityTooLong => exact absurd rfl hnal
                          | ok s =>
                            rw [hm] at hru
                            cases ru with
                            | Err _ => exact absurd hru False.elim
                            | Ok p =>
                              obtain ⟨span, stop⟩ := p
                              obtain ⟨hsp1, hsp2, hspb, hlt, hst, hafter⟩ := hru
                              change ok _ ⦃ _ ⦄
                              simp only [WP.spec_ok, AttrStepOut, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
                              refine ⟨by omega, hst, { hrel with
                                traceparent := by simp [hspb]
                                traceparent_bounds := fun q hq => by cases Option.some.inj hq; exact ⟨hsp1, hsp2⟩ }, hafter⟩
                      · have h11' : ¬ fn = 11#u32 := by scalar_tac
                        simp only [h11', ↓reduceIte]
                        by_cases h12 : fn.val = 12
                        · have h12' : fn = 12#u32 := by scalar_tac
                          simp only [h12', ↓reduceIte, attrFieldStep, show (12#u32).val = 12 from rfl, encodingStep]
                          step with read_uint32_field_spec wt bs start hs as ⟨ru, _, hniu, hnal, hru⟩
                          cases hg : uint32Step wt.val ((absBytes bs).drop start.val) with
                          | error e' =>
                            rw [hg] at hru
                            cases ru with
                            | Ok _ => exact absurd hru False.elim
                            | Err err =>
                              cases err with
                              | Malformed => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                              | OutOfRange => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                              | GroupDepthExceeded => rw [WP.spec_ok]; exact ⟨by simp, by simp, hru⟩
                              | InvalidUuid => exact absurd rfl hniu
                              | AuthorityTooLong => exact absurd rfl hnal
                          | ok pair =>
                            obtain ⟨sv, after⟩ := pair
                            rw [hg] at hru
                            cases ru with
                            | Err _ => exact absurd hru False.elim
                            | Ok p =>
                              obtain ⟨val, stop⟩ := p
                              obtain ⟨hv, hlt, hst, hafter⟩ := hru
                              simp only [uncurry_apply_pair]
                              by_cases h16 : sv.val < 65536
                              · have hlt' : ¬ val ≥ attributes.ENCODING_LIMIT := by
                                  change ¬ val.val ≥ attributes.ENCODING_LIMIT.val
                                  rw [encoding_limit_val]; omega
                                rw [ite_eq_right hlt']
                                simp only [Bind.bind, Except.bind, h16, ↓reduceDIte]
                                step with low_u16_spec val as ⟨enc16, henc16⟩
                                have henc_val : enc16.val = sv.val := by
                                  rw [henc16, hv, Nat.mod_eq_of_lt h16]
                                simp only [Except.pure, AttrStepOut, ne_eq, reduceCtorEq,
                                  not_false_eq_true, true_and]
                                exact ⟨by omega, hst, { hrel with encoding := by simp [henc_val] }, hafter⟩
                              · have hge' : val ≥ attributes.ENCODING_LIMIT := by
                                  change val.val ≥ attributes.ENCODING_LIMIT.val
                                  rw [encoding_limit_val]; omega
                                rw [ite_eq_left hge']
                                simp only [Bind.bind, Except.bind, h16, ↓reduceDIte,
                                  WP.spec_ok, AttrStepOut, absErr]
                                exact ⟨by simp, by simp, trivial⟩
                        · have h12' : ¬ fn = 12#u32 := by scalar_tac
                          simp only [h12', ↓reduceIte]
                          have hstep_unk : attrFieldStep (absDesc d) a fn.val wt.val ((absBytes bs).drop start.val) =
                              (skipGD fn.val wt.val ((absBytes bs).drop start.val) >>= fun after => pure (a, after)) := by
                            unfold attrFieldStep
                            rcases hfn : fn.val with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;>
                              first | rfl | omega
                          rw [hstep_unk]
                          obtain ⟨rsk, hrsk_eq, _, hnor, hniu, hnal, _⟩ :=
                            ok_of_spec (skip_unknown_spec fn wt bs start hs)
                          have hout := skip_unknown_out_spec fn wt bs start hs
                          rw [hrsk_eq, WP.spec_ok] at hout
                          obtain ⟨hrsk, hbsk⟩ := hout
                          rw [hrsk_eq, bind_ok, ← hrsk]
                          cases rsk with
                          | Ok stop =>
                            obtain ⟨hs1, hs2⟩ := hbsk stop rfl
                            simp only [WP.spec_ok, endOut, AttrStepOut, Bind.bind, Except.bind,
                              Pure.pure, Except.pure, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
                            exact ⟨hs1, hs2, hrel, trivial⟩
                          | Err err =>
                            cases err with
                            | Malformed => simp [endOut, AttrStepOut, absErr, Bind.bind, Except.bind]
                            | OutOfRange => exact absurd rfl hnor
                            | GroupDepthExceeded => simp [endOut, AttrStepOut, absErr, Bind.bind, Except.bind]
                            | InvalidUuid => exact absurd rfl hniu
                            | AuthorityTooLong => exact absurd rfl hnal

/-- Loop outcome for `read_attributes_into`. -/
def AttrReadOut (d : Protobuf.Descriptor) (outer : Slice U8)
    (r : (core.result.Result Unit message.DecodeError) × attributes.AttrFields)
    (g : Decoded Protobuf.WireAttributes) : Prop :=
  r.1 ≠ .Err .InvalidUuid ∧ r.1 ≠ .Err .AuthorityTooLong ∧
  match r.1, g with
  | .Ok _, .ok a => AttrFieldsRel d outer r.2 a
  | .Err e, .error e' => absErr e = e'
  | _, _ => False

private theorem read_attributes_into_loop_unfold (d : uri.UriDescriptor)
    (acc : attributes.AttrFields) (bs : Slice U8) (base off : Usize) :
    attributes.read_attributes_into_loop d acc bs base off =
      (do let r ← attributes.read_attributes_into_loop.body d bs base acc off
          match r with
          | ControlFlow.cont (acc', off') => attributes.read_attributes_into_loop d acc' bs base off'
          | ControlFlow.done x => ok x) := by
  rw [attributes.read_attributes_into_loop, loop.eq_1]
  congr 1; funext r; rcases r with ⟨acc', off'⟩ | x <;> rfl

private theorem readAttributesGD_step (d : Protobuf.Descriptor) (fuel : Nat)
    (a : Protobuf.WireAttributes) (x : UInt8) (xs : Bytes) :
    readAttributesGD d (fuel + 1) a (x :: xs) =
      match (readVar 5 (x :: xs)).filter (fun q => keyValid q.1) with
      | none => .error .malformed
      | some (key, rest) =>
        attrFieldStep d a (key / 8) (key % 8) rest >>= fun p => readAttributesGD d fuel p.1 p.2 := by
  rw [readAttributesGD]
  cases hv : readVar 5 (x :: xs) with
  | none => rfl
  | some p =>
    obtain ⟨key, rest⟩ := p
    by_cases hk : keyValid key = true
    · simp [need, check, hk, Option.filter, Bind.bind, Except.bind]
    · simp [need, check, hk, Option.filter, Bind.bind, Except.bind]

theorem read_attributes_into_loop_spec (d : uri.UriDescriptor) (outer bs : Slice U8) (base : Usize)
    (hbase : base.val + bs.length ≤ outer.length)
    (hsub_outer : absBytes bs = absRange outer base.val (base.val + bs.length)) :
    ∀ (t : Nat) (acc : attributes.AttrFields) (off : Usize) (a : Protobuf.WireAttributes) (F : Nat),
      bs.length - off.val = t → off.val ≤ bs.length → bs.length - off.val ≤ F →
      AttrFieldsRel (absDesc d) outer acc a →
      attributes.read_attributes_into_loop d acc bs base off ⦃ r =>
        AttrReadOut (absDesc d) outer r
          (readAttributesGD (absDesc d) F a ((absBytes bs).drop off.val)) ⦄ := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro acc off a F ht hoff hF hrel
  rw [read_attributes_into_loop_unfold]
  unfold attributes.read_attributes_into_loop.body
  rw [get_from bs off hoff]
  simp only [bind_ok, core.slice.Slice.is_empty, slice_drop_length]
  set L := absBytes bs with hL
  by_cases he : bs.length - off.val = 0
  · have hnil : L.drop off.val = [] := by
      apply List.drop_eq_nil_of_le; rw [hL, absBytes_length]; omega
    simp only [he, decide_true, ↓reduceIte, hnil, bind_ok, WP.spec_ok, AttrReadOut, ne_eq,
      reduceCtorEq, not_false_eq_true, true_and]
    cases F <;> exact hrel
  · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨x, xs, hxs⟩ : ∃ x xs, L.drop off.val = x :: xs := by
      cases h : L.drop off.val with
      | nil =>
        exfalso; have := congrArg List.length h
        simp only [List.length_drop, hL, absBytes_length, List.length_nil] at this; omega
      | cons x xs => exact ⟨x, xs, rfl⟩
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [hxs, readAttributesGD_step]
    step with read_tag_spec (bs.drop off) as ⟨o1, ho1, hb1⟩
    rw [absBytes_drop, ← hL, hxs] at ho1
    rw [← ho1]
    cases o1 with
    | none => simp [AttrReadOut, absErr]
    | some p =>
      obtain ⟨kt, kl⟩ := p
      obtain ⟨hwt8, _, _, _, hkl0, hkll⟩ := hb1 (kt, kl) rfl
      simp only at hwt8 hkl0 hkll
      rw [slice_drop_length] at hkll
      simp only [Option.map_some]
      have hdiv : (kt.field_num.val * 8 + kt.kind.val) / 8 = kt.field_num.val := by omega
      have hmod : (kt.field_num.val * 8 + kt.kind.val) % 8 = kt.kind.val := by omega
      rw [hdiv, hmod]
      have hwadd : (core.num.Usize.wrapping_add off kl).val = off.val + kl.val :=
        usize_wadd _ _ (by have := slice_len_le_max bs; omega)
      have hrest : List.drop kl.val (x :: xs) = L.drop (off.val + kl.val) := by
        rw [← hxs, List.drop_drop, Nat.add_comm]
      rw [hrest]
      simp only [lift, bind_ok, uncurry_apply_pair]
      set start := core.num.Usize.wrapping_add off kl with hstart
      have hst_val : start.val = off.val + kl.val := hwadd
      have hsl : start.val ≤ bs.length := by omega
      have hdropst : List.drop (off.val + kl.val) L = L.drop start.val := by rw [hst_val]
      rw [hdropst]
      obtain ⟨⟨r1, acc1⟩, hr_eq, hrf⟩ :=
        ok_of_spec (read_attributes_field_spec d outer acc a kt bs start base hsl hbase hsub_outer hrel)
      rw [hr_eq, bind_ok]
      simp only [uncurry_apply_pair]
      cases hst : attrFieldStep (absDesc d) a kt.field_num.val kt.kind.val (L.drop start.val) with
      | error e' =>
        rw [hst] at hrf
        cases r1 with
        | Ok _ => exact absurd hrf.2.2 False.elim
        | Err err =>
          obtain ⟨hniu, hnal, herr⟩ := hrf
          simp only [bind_ok, WP.spec_ok, AttrReadOut, Bind.bind, Except.bind]
          cases err with
          | Malformed => exact ⟨by simp, by simp, herr⟩
          | OutOfRange => exact ⟨by simp, by simp, herr⟩
          | GroupDepthExceeded => exact ⟨by simp, by simp, herr⟩
          | InvalidUuid => exact absurd rfl hniu
          | AuthorityTooLong => exact absurd rfl hnal
      | ok nextPair =>
        obtain ⟨nextA, after⟩ := nextPair
        rw [hst] at hrf
        cases r1 with
        | Err _ => exact absurd hrf.2.2 False.elim
        | Ok stop =>
          obtain ⟨_, _, hst1, hst2, hrel1, hafter⟩ := hrf
          simp only [bind_ok, Bind.bind, Except.bind]
          rw [hstart, hwadd] at hst1
          have hlt : bs.length - stop.val < t := by omega
          have hF' : bs.length - stop.val ≤ F' := by omega
          have hrec := ih (bs.length - stop.val) hlt acc1 stop nextA F' rfl hst2 hF' hrel1
          rw [← hafter]
          exact hrec

theorem read_attributes_into_spec (d : uri.UriDescriptor) (outer : Slice U8)
    (acc : attributes.AttrFields) (a : Protobuf.WireAttributes)
    (bs : Slice U8) (base : Usize)
    (hbase : base.val + bs.length ≤ outer.length)
    (hsub_outer : absBytes bs = absRange outer base.val (base.val + bs.length))
    (hrel : AttrFieldsRel (absDesc d) outer acc a) :
    attributes.read_attributes_into d acc bs base ⦃ r =>
      AttrReadOut (absDesc d) outer r
        (readAttributesGD (absDesc d) bs.length a (absBytes bs)) ⦄ := by
  unfold attributes.read_attributes_into
  simpa using read_attributes_into_loop_spec d outer bs base hbase hsub_outer
    bs.length acc 0#usize a bs.length (by simp) (by simp) (by simp) hrel

/-! ## Finalization & `decode_uattributes` / `decode_uattributes_into` -/

theorem resolve_span_spec (bs : Slice U8) (span : Option (Usize × Usize))
    (hb : ∀ p, span = some p → p.1.val ≤ p.2.val ∧ p.2.val ≤ bs.length) :
    attributes.resolve_span bs span ⦃ r =>
      ∃ o, r = .Ok o ∧
        o.map absBytes = span.map (fun p => absRange bs p.1.val p.2.val) ⦄ := by
  unfold attributes.resolve_span
  cases span with
  | none => simp [WP.spec_ok]
  | some p =>
    obtain ⟨f, t⟩ := p
    obtain ⟨hft, htl⟩ := hb (f, t) rfl
    step with byte_span_spec bs f t as ⟨o, ho⟩
    simp only [hft, htl, and_self, ↓reduceIte] at ho
    cases o with
    | none => simp at ho
    | some sl =>
      simp only [Option.map_some, Option.some.injEq] at ho
      rw [WP.spec_ok]
      exact ⟨some sl, rfl, by simp [ho]⟩

theorem convert_opt_uri_spec (d : uri.UriDescriptor) (outer : Slice U8)
    (rf : Option uri.UriFields) (sf : Option Protobuf.Fields)
    (hrel : match rf, sf with
      | none, none => True
      | some r, some f => UriFieldsRel (absDesc d) outer r f
      | _, _ => False) :
    attributes.convert_opt_uri d outer rf ⦃ r =>
      match sf.mapM (Protobuf.convert? (absDesc d)) with
      | none => r = .Err .Malformed
      | some ou =>
        match ou with
        | none => r = .Ok none
        | some u =>
          if u.authorityName.toUTF8.toList.length ≤ 128 then
            ∃ ru, r = .Ok (some ru) ∧ UUriRel ru u
          else r = .Err .AuthorityTooLong ⦄ := by
  unfold attributes.convert_opt_uri
  cases rf with
  | none =>
    cases sf with
    | some _ => exact absurd hrel id
    | none => simp [Option.mapM, WP.spec_ok]
  | some r1 =>
    cases sf with
    | none => exact absurd hrel id
    | some f1 =>
      step with convert_uri_fields_spec d outer r1 f1 hrel as ⟨ru, hru⟩
      cases hconv : Protobuf.convert? (absDesc d) f1 with
      | none =>
        rw [hconv] at hru; rw [hru]
        simp [Option.mapM, hconv, Functor.map, WP.spec_ok]
      | some u =>
        rw [hconv] at hru
        simp only [Option.mapM, hconv, Functor.map, Option.map_some]
        by_cases hle : u.authorityName.toUTF8.toList.length ≤ 128
        · simp only [hle, ↓reduceIte] at hru ⊢
          obtain ⟨u1, rfl, hurel⟩ := hru
          rw [WP.spec_ok]
          exact ⟨u1, rfl, hurel⟩
        · simp only [hle, ↓reduceIte] at hru ⊢
          rw [hru, WP.spec_ok]

/-- Authority-length admissibility predicate (`≤ 128` UTF-8 bytes) for `source` and `sink` URIs. -/
def attrsAuthoritiesFit (a : Protobuf.DecodedAttributes) : Bool :=
  a.source.all (fun u => decide (u.authorityName.toUTF8.toList.length ≤ 128)) &&
  a.sink.all (fun u => decide (u.authorityName.toUTF8.toList.length ≤ 128))

/-- Condition characterizing an `AuthorityTooLong` refusal during `finalizeAttributes`. -/
def wireHasLongAuthority (d : Protobuf.Descriptor) (wa : Protobuf.WireAttributes) : Prop :=
  (∃ u, wa.source.bind (Protobuf.convert? d) = some u ∧ 128 < u.authorityName.toUTF8.toList.length) ∨
  (∃ u, wa.sink.bind (Protobuf.convert? d) = some u ∧ 128 < u.authorityName.toUTF8.toList.length)

private theorem option_mapM_some_bind {α β : Type} {f : α → Option β} {o : Option α} {b : β}
    (h : o.mapM f = some (some b)) : o.bind f = some b := by
  cases o with
  | none => simp [Option.mapM] at h
  | some a =>
    simp only [Option.mapM, Functor.map, Option.bind_some] at h ⊢
    cases hfa : f a with
    | none => rw [hfa] at h; simp at h
    | some b' => rw [hfa] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h; rfl

private def OptUUriRel (rok : Option up_core.uri.UUri) (ou : Option UUri) : Prop :=
  match rok, ou with
  | none, none => True
  | some ru, some su => UUriRel ru su
  | _, _ => False

private theorem convert_opt_uri_split {d : Protobuf.Descriptor} {sf : Option Protobuf.Fields}
    {ou : Option UUri} {r : core.result.Result (Option up_core.uri.UUri) message.DecodeError}
    (hr : match ou with
      | none => r = .Ok none
      | some u =>
        if u.authorityName.toUTF8.toList.length ≤ 128 then
          ∃ ru, r = .Ok (some ru) ∧ UUriRel ru u
        else r = .Err .AuthorityTooLong)
    (hm : sf.mapM (Protobuf.convert? d) = some ou) :
    (∃ rok, r = .Ok rok ∧ OptUUriRel rok ou ∧
      ou.all (fun u => decide (u.authorityName.toUTF8.toList.length ≤ 128)) = true) ∨
    (r = .Err .AuthorityTooLong ∧
      ∃ u, sf.bind (Protobuf.convert? d) = some u ∧ 128 < u.authorityName.toUTF8.toList.length) := by
  cases ou with
  | none => exact .inl ⟨none, hr, trivial, rfl⟩
  | some u =>
    by_cases hle : u.authorityName.toUTF8.toList.length ≤ 128
    · simp only [hle, ↓reduceIte] at hr
      obtain ⟨ru, hok, hurel⟩ := hr
      exact .inl ⟨some ru, hok, hurel, by simp only [Option.all_some, decide_eq_true_eq]; exact hle⟩
    · simp only [hle, ↓reduceIte] at hr
      exact .inr ⟨hr, u, option_mapM_some_bind hm, by omega⟩

private theorem not_wireHasLongAuthority_of_fit {d : Protobuf.Descriptor}
    {wa : Protobuf.WireAttributes} {a : Protobuf.DecodedAttributes}
    (hf : Protobuf.finalizeAttributes d wa = some a) (hfit : attrsAuthoritiesFit a = true) :
    ¬ wireHasLongAuthority d wa := by
  unfold Protobuf.finalizeAttributes at hf
  cases hsrc : wa.source.mapM (Protobuf.convert? d) with
  | none => rw [hsrc] at hf; simp at hf
  | some src =>
    cases hdst : wa.sink.mapM (Protobuf.convert? d) with
    | none => rw [hsrc, hdst] at hf; simp at hf
    | some dst =>
      rw [hsrc, hdst] at hf
      simp only [Bind.bind, Option.bind_some, Pure.pure, Option.some.injEq] at hf
      subst hf
      unfold attrsAuthoritiesFit at hfit
      simp only [Bool.and_eq_true] at hfit
      rintro (⟨u, hu, hgt⟩ | ⟨u, hu, hgt⟩)
      · cases hws : wa.source with
        | none => rw [hws] at hu; cases hu
        | some sf =>
          rw [hws] at hu hsrc
          simp only [Option.bind_some] at hu
          simp only [Option.mapM, Functor.map, hu, Option.map_some, Option.some.injEq] at hsrc
          subst hsrc
          have h1 := hfit.1; simp only [Option.all_some, decide_eq_true_eq] at h1; omega
      · cases hws : wa.sink with
        | none => rw [hws] at hu; cases hu
        | some sf =>
          rw [hws] at hu hdst
          simp only [Option.bind_some] at hu
          simp only [Option.mapM, Functor.map, hu, Option.map_some, Option.some.injEq] at hdst
          subst hdst
          have h2 := hfit.2; simp only [Option.all_some, decide_eq_true_eq] at h2; omega

theorem finalize_attributes_spec (d : uri.UriDescriptor) (outer : Slice U8)
    (fields : attributes.AttrFields) (wa : Protobuf.WireAttributes)
    (hrel : AttrFieldsRel (absDesc d) outer fields wa) :
    attributes.finalize_attributes d outer fields ⦃ r =>
      (∀ dec, r = .Ok dec → ∃ a, Protobuf.finalizeAttributes (absDesc d) wa = some a ∧
        DecodedAttributesRel dec a ∧ attrsAuthoritiesFit a = true) ∧
      (r = .Err .AuthorityTooLong → wireHasLongAuthority (absDesc d) wa) ∧
      (r = .Err .Malformed → Protobuf.finalizeAttributes (absDesc d) wa = none) ∧
      r ≠ .Err .OutOfRange ∧ r ≠ .Err .GroupDepthExceeded ∧ r ≠ .Err .InvalidUuid ⦄ := by
  unfold attributes.finalize_attributes Protobuf.finalizeAttributes
  step with convert_opt_uri_spec d outer fields.source wa.source hrel.source as ⟨rsrc, hrsrc⟩
  cases hms : wa.source.mapM (Protobuf.convert? (absDesc d)) with
  | none =>
    rw [hms] at hrsrc; rw [hrsrc]; simp
  | some src =>
    rw [hms] at hrsrc; dsimp only at hrsrc
    rcases convert_opt_uri_split hrsrc hms with ⟨rsrc_ok, rfl, hsrc_rel, hsrc_fit⟩ | ⟨rfl, hsrc_long⟩
    · step with convert_opt_uri_spec d outer fields.sink wa.sink hrel.sink as ⟨rdst, hrdst⟩
      cases hmd : wa.sink.mapM (Protobuf.convert? (absDesc d)) with
      | none =>
        rw [hmd] at hrdst; rw [hrdst]; simp
      | some dst =>
        rw [hmd] at hrdst; dsimp only at hrdst
        rcases convert_opt_uri_split hrdst hmd with ⟨rdst_ok, rfl, hdst_rel, hdst_fit⟩ | ⟨rfl, hdst_long⟩
        · dsimp only
          obtain ⟨_, hrtok_call, tok_sl, rfl, htok⟩ :=
            ok_of_spec (resolve_span_spec outer fields.token_span hrel.token_bounds)
          rw [hrtok_call, bind_ok]
          dsimp only
          obtain ⟨_, hrtr_call, tr_sl, rfl, htr⟩ :=
            ok_of_spec (resolve_span_spec outer fields.traceparent_span hrel.traceparent_bounds)
          rw [hrtr_call, bind_ok]
          dsimp only
          rw [hrel.token] at htok
          rw [hrel.traceparent] at htr
          rw [WP.spec_ok]
          refine ⟨fun dec hdec => ?_, by simp, by simp, by simp, by simp, by simp⟩
          cases core.result.Result.Ok.inj hdec
          refine ⟨⟨wa.id, wa.kind, src, dst, wa.priority, wa.ttl, wa.permissionLevel,
            wa.commstatus, wa.requestId, wa.token, wa.traceparent, wa.encoding⟩,
            by simp, ⟨hrel.id, hrel.kind_raw, hsrc_rel, hdst_rel, hrel.priority, hrel.ttl,
              hrel.permission_level, hrel.commstatus, hrel.request_id, htok, htr, hrel.encoding⟩,
            by unfold attrsAuthoritiesFit; rw [Bool.and_eq_true]; exact ⟨hsrc_fit, hdst_fit⟩⟩
        · rw [WP.spec_ok]
          exact ⟨by simp, fun _ => .inr hdst_long, by simp, by simp, by simp, by simp⟩
    · rw [WP.spec_ok]
      exact ⟨by simp, fun _ => .inl hsrc_long, by simp, by simp, by simp, by simp⟩

theorem decode_uattributes_spec (d : uri.UriDescriptor) (bs : Slice U8) :
    attributes.decode_uattributes d bs ⦃ r =>
      (∀ dec, r = .Ok dec → ∃ a, uattributesGD (absDesc d) (absBytes bs) = .ok a ∧
        Protobuf.uattributes? (absDesc d) (absBytes bs) = some a ∧
        DecodedAttributesRel dec a ∧ attrsAuthoritiesFit a = true) ∧
      (r = .Err .AuthorityTooLong →
        ∃ wa, readAttributesGD (absDesc d) bs.length {} (absBytes bs) = .ok wa ∧
          wireHasLongAuthority (absDesc d) wa) ∧
      (r = .Err .Malformed → uattributesGD (absDesc d) (absBytes bs) = .error .malformed ∧
        Protobuf.uattributes? (absDesc d) (absBytes bs) = none) ∧
      (r = .Err .OutOfRange → uattributesGD (absDesc d) (absBytes bs) = .error .outOfRange ∧
        Protobuf.uattributes? (absDesc d) (absBytes bs) = none) ∧
      (r = .Err .GroupDepthExceeded → uattributesGD (absDesc d) (absBytes bs) = .error .depthExceeded) ∧
      r ≠ .Err .InvalidUuid ⦄ := by
  unfold attributes.decode_uattributes
  have hag := uattributesGD_agrees (absDesc d) (absBytes bs)
  step with read_attributes_into_spec d bs attributes.AttrFields.impl.EMPTY {} bs 0#usize
    (by simp) (by simp [absRange_full]) (attr_fields_empty_rel (absDesc d) bs) as ⟨r1, acc, hr1⟩
  unfold uattributesGD finalizeAttributesGD at hag ⊢
  rw [absBytes_length] at hag ⊢
  cases hgd : readAttributesGD (absDesc d) bs.length {} (absBytes bs) with
  | error e' =>
    rw [hgd] at hr1 hag
    simp only [Bind.bind, Except.bind] at hag ⊢
    cases r1 with
    | Ok _ => exact absurd hr1.2.2 False.elim
    | Err err =>
      obtain ⟨hniu, hnal, herr⟩ := hr1
      subst herr
      cases err with
      | Malformed =>
        have hnone : Protobuf.uattributes? (absDesc d) (absBytes bs) = none := hag (by decide)
        simp [absErr, hnone]
      | OutOfRange =>
        have hnone : Protobuf.uattributes? (absDesc d) (absBytes bs) = none := hag (by decide)
        simp [absErr, hnone]
      | GroupDepthExceeded => simp [absErr]
      | InvalidUuid => exact absurd rfl hniu
      | AuthorityTooLong => exact absurd rfl hnal
  | ok wa =>
    rw [hgd] at hr1 hag
    simp only [Bind.bind, Except.bind] at hag ⊢
    cases r1 with
    | Err _ => exact absurd hr1.2.2 False.elim
    | Ok _ =>
      obtain ⟨_, _, hrel⟩ := hr1
      step with finalize_attributes_spec d bs acc wa hrel as ⟨rf, hok, hatl, hmal, hnor, hngd, hniu⟩
      refine ⟨fun dec hdec => ?_, fun h => ⟨wa, rfl, hatl h⟩, fun h => ?_,
        fun h => absurd h hnor, fun h => absurd h hngd, hniu⟩
      · obtain ⟨a, hf, hdec_rel, hfit⟩ := hok dec hdec
        rw [hf] at hag
        exact ⟨a, by simp [hf, need], hag, hdec_rel, hfit⟩
      · have hf := hmal h
        rw [hf] at hag
        exact ⟨by simp [hf, need], hag (by decide)⟩

/-- Token/traceparent length admissibility predicate for owned `UAttributes<TOKEN_CAP, TRACE_CAP>`. -/
def ownedCapsFit (TOKEN_CAP TRACE_CAP : Usize) (a : Protobuf.DecodedAttributes) : Bool :=
  a.token.all (fun s => decide (s.toUTF8.toList.length ≤ TOKEN_CAP.val ∧ s.toUTF8.toList.length ≤ 4294967295)) &&
  a.traceparent.all (fun s => decide (s.toUTF8.toList.length ≤ TRACE_CAP.val ∧ s.toUTF8.toList.length ≤ 4294967295))

theorem storedText_length_le {N : Usize} (t : up_core.attributes.text.BoundedText N) :
    (storedText t).length ≤ N.val ∧ (storedText t).length ≤ 4294967295 := by
  unfold storedText
  split
  · have h32 : t.length.val < 2 ^ 32 := by have := t.length.hBounds; simpa [u32_size] using this
    simp only [List.length_take, absArr, List.length_map]
    omega
  · simp

theorem ownedCapsFit_of_owned_rel {T R : Usize} {o : up_core.attributes.owned.UAttributes T R}
    {a : Protobuf.DecodedAttributes} (h : OwnedAttributesRel o a) :
    ownedCapsFit T R a = true := by
  unfold ownedCapsFit
  have h1 : a.token.all (fun s => decide (s.toUTF8.toList.length ≤ T.val ∧ s.toUTF8.toList.length ≤ 4294967295)) = true := by
    have ht := h.token
    cases hat : a.token with
    | none => rfl
    | some s =>
      rw [hat] at ht
      cases hp : o.token.present with
      | false => rw [hp] at ht; simp at ht
      | true =>
        rw [hp] at ht; simp only [↓reduceIte, Option.map_some, Option.some.injEq] at ht
        simp only [Option.all_some, decide_eq_true_eq, ← ht]
        exact storedText_length_le o.token.text
  have h2 : a.traceparent.all (fun s => decide (s.toUTF8.toList.length ≤ R.val ∧ s.toUTF8.toList.length ≤ 4294967295)) = true := by
    have ht := h.traceparent
    cases hat : a.traceparent with
    | none => rfl
    | some s =>
      rw [hat] at ht
      cases hp : o.traceparent with
      | none => rw [hp] at ht; simp at ht
      | some tp =>
        rw [hp] at ht; simp only [Option.map_some, Option.some.injEq] at ht
        simp only [Option.all_some, decide_eq_true_eq, ← ht]
        exact storedText_length_le tp.text
  rw [h1, h2]; rfl

private theorem descriptor_of_kind_some {c : Int32} {k : Option up_core.attributes.kind.UMessageType}
    (h : UPProtocol.Basics.kind? c = some (absOptKind k)) :
    (UPProtocol.Basics.descriptor (absOptKind k)).1 = c := by
  by_cases h0 : c = 0
  · subst h0; rw [← Option.some.inj h]; rfl
  · by_cases h1 : c = 1
    · subst h1; rw [← Option.some.inj h]; rfl
    · by_cases h2 : c = 2
      · subst h2; rw [← Option.some.inj h]; rfl
      · by_cases h3 : c = 3
        · subst h3; rw [← Option.some.inj h]; rfl
        · by_cases h4 : c = 4
          · subst h4; rw [← Option.some.inj h]; rfl
          · unfold UPProtocol.Basics.kind? at h
            simp [h0, h1, h2, h3, h4] at h

theorem finalize_into_owned_attributes_spec {TOKEN_CAP TRACE_CAP : Usize}
    (d : uri.UriDescriptor) (outer : Slice U8)
    (fields : attributes.AttrFields) (wa : Protobuf.WireAttributes)
    (out : up_core.attributes.owned.UAttributes TOKEN_CAP TRACE_CAP)
    (hrel : AttrFieldsRel (absDesc d) outer fields wa) :
    attributes.finalize_into_owned_attributes d outer fields out ⦃ r =>
      match r with
      | (.Ok _, out') =>
          ∃ a, Protobuf.finalizeAttributes (absDesc d) wa = some a ∧
            attrsAuthoritiesFit a = true ∧
            (UPProtocol.Basics.kind? a.kind).isSome = true ∧
            ownedCapsFit TOKEN_CAP TRACE_CAP a = true ∧
            OwnedAttributesRel out' a
      | (.Err e, out') =>
          out' = out ∧
          (absCode e = 3 ∨ absCode e = 8) ∧
          (∀ a, Protobuf.finalizeAttributes (absDesc d) wa = some a →
            attrsAuthoritiesFit a = false ∨
            UPProtocol.Basics.kind? a.kind = none ∨
            ownedCapsFit TOKEN_CAP TRACE_CAP a = false) ⦄ := by
  unfold attributes.finalize_into_owned_attributes
  step with convert_opt_uri_spec d outer fields.source wa.source hrel.source as ⟨rsrc, hrsrc⟩
  cases hms : wa.source.mapM (Protobuf.convert? (absDesc d)) with
  | none =>
    rw [hms] at hrsrc; rw [hrsrc]
    step with decodeerror_to_status_code_spec .Malformed as ⟨uc, huc⟩
    refine ⟨Or.inl huc, fun a ha => ?_⟩
    unfold Protobuf.finalizeAttributes at ha; rw [hms] at ha; cases ha
  | some src =>
    rw [hms] at hrsrc; dsimp only at hrsrc
    rcases convert_opt_uri_split hrsrc hms with ⟨rsrc_ok, rfl, hsrc_rel, hsrc_fit⟩ | ⟨rfl, hsrc_long⟩
    · step with convert_opt_uri_spec d outer fields.sink wa.sink hrel.sink as ⟨rdst, hrdst⟩
      cases hmd : wa.sink.mapM (Protobuf.convert? (absDesc d)) with
      | none =>
        rw [hmd] at hrdst; rw [hrdst]
        step with decodeerror_to_status_code_spec .Malformed as ⟨uc, huc⟩
        refine ⟨Or.inl huc, fun a ha => ?_⟩
        unfold Protobuf.finalizeAttributes at ha; rw [hms, hmd] at ha; simp at ha
      | some dst =>
        rw [hmd] at hrdst; dsimp only at hrdst
        rcases convert_opt_uri_split hrdst hmd with ⟨rdst_ok, rfl, hdst_rel, hdst_fit⟩ | ⟨rfl, hdst_long⟩
        · dsimp only
          obtain ⟨_, hrtok_call, tok_sl, rfl, htok⟩ :=
            ok_of_spec (resolve_span_spec outer fields.token_span hrel.token_bounds)
          rw [hrtok_call, bind_ok]
          dsimp only
          obtain ⟨_, hrtr_call, tr_sl, rfl, htr⟩ :=
            ok_of_spec (resolve_span_spec outer fields.traceparent_span hrel.traceparent_bounds)
          rw [hrtr_call, bind_ok]
          dsimp only
          rw [hrel.token] at htok
          rw [hrel.traceparent] at htr
          set a : Protobuf.DecodedAttributes :=
            ⟨wa.id, wa.kind, src, dst, wa.priority, wa.ttl, wa.permissionLevel,
              wa.commstatus, wa.requestId, wa.token, wa.traceparent, wa.encoding⟩
          have hfin : Protobuf.finalizeAttributes (absDesc d) wa = some a := by
            unfold Protobuf.finalizeAttributes; simp [hms, hmd, a]
          have hfit : attrsAuthoritiesFit a = true := by
            unfold attrsAuthoritiesFit; rw [Bool.and_eq_true]; exact ⟨hsrc_fit, hdst_fit⟩
          step with umessagetype_from_i32_spec fields.kind_raw as ⟨rk, hrk⟩
          rw [hrel.kind_raw] at hrk
          cases rk with
          | Err err =>
            obtain ⟨rfl, hknone⟩ := hrk
            step with uattributes_error_to_status_code_spec .UnknownMessageType as ⟨uc, huc⟩
            refine ⟨Or.inl huc, fun a' ha' => ?_⟩
            rw [hfin] at ha'; cases Option.some.inj ha'
            exact Or.inr (Or.inl hknone)
          | Ok k =>
            have hkind_desc : (UPProtocol.Basics.descriptor (absOptKind k)).1 = a.kind :=
              descriptor_of_kind_some hrk
            set view0 : up_core.attributes.header.UAttributesRef :=
              { kind := k, id := fields.id, source := rsrc_ok, sink := rdst_ok,
                priority := fields.priority, ttl := fields.ttl,
                permission_level := fields.permission_level, token := tok_sl,
                request_id := fields.request_id, commstatus := fields.commstatus,
                traceparent := tr_sl, encoding := fields.encoding }
            have hview_rel : UAttributesRefRel view0 a :=
              ⟨hrel.id, hkind_desc, hsrc_rel, hdst_rel, hrel.priority, hrel.ttl,
                hrel.permission_level, hrel.commstatus, hrel.request_id, htok, htr, hrel.encoding⟩
            have hcopy_step : ∀ (v : up_core.attributes.header.UAttributesRef), v = view0 →
                (do let (r5, out1) ← up_core.attributes.owned.UAttributes.impl.copy_from_raw_ref out v
                    match r5 with
                    | core.result.Result.Ok _ => ok (core.result.Result.Ok (), out1)
                    | core.result.Result.Err error =>
                      let uc ← up_core.attributes.UAttributesError.impl.to_status_code error
                      ok (core.result.Result.Err uc, out1)) ⦃ r =>
                  match r with
                  | (.Ok _, out') =>
                      ∃ a', Protobuf.finalizeAttributes (absDesc d) wa = some a' ∧
                        attrsAuthoritiesFit a' = true ∧
                        (UPProtocol.Basics.kind? a'.kind).isSome = true ∧
                        ownedCapsFit TOKEN_CAP TRACE_CAP a' = true ∧
                        OwnedAttributesRel out' a'
                  | (.Err e, out') =>
                      out' = out ∧ (absCode e = 3 ∨ absCode e = 8) ∧
                      (∀ a', Protobuf.finalizeAttributes (absDesc d) wa = some a' →
                        attrsAuthoritiesFit a' = false ∨
                        UPProtocol.Basics.kind? a'.kind = none ∨
                        ownedCapsFit TOKEN_CAP TRACE_CAP a' = false) ⦄ := by
              intro v hv; subst hv
              step with uattributes_copy_from_raw_ref_spec out view0 a hview_rel as ⟨rc, out1, hrc⟩
              cases rc with
              | Ok _ =>
                rw [WP.spec_ok]
                exact ⟨a, hfin, hfit, by simp [a, hrk], ownedCapsFit_of_owned_rel hrc, hrc⟩
              | Err err =>
                obtain ⟨rfl, hfail⟩ := hrc
                step with uattributes_error_to_status_code_spec err as ⟨uc, huc⟩
                have hcode8 : absCode uc = 8 := by
                  rcases hfail with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact huc
                refine ⟨Or.inr hcode8, fun a' ha' => ?_⟩
                rw [hfin] at ha'; cases Option.some.inj ha'
                apply Or.inr; apply Or.inr
                unfold ownedCapsFit
                rcases hfail with ⟨_, bs, hbs, hnf⟩ | ⟨_, bs, hbs, hnf⟩
                · cases hat : wa.token with
                  | none => rw [hbs, hat] at htok; simp at htok
                  | some s =>
                    rw [hbs, hat] at htok; simp only [Option.map_some, Option.some.injEq] at htok
                    have hlen : s.toUTF8.toList.length = bs.length := by rw [← htok, absBytes_length]
                    have hf : decide (s.toUTF8.toList.length ≤ TOKEN_CAP.val ∧ s.toUTF8.toList.length ≤ 4294967295) = false := by
                      rw [decide_eq_false_iff_not, hlen]; exact hnf
                    simp only [a, hat, Option.all_some, hf, Bool.false_and]
                · cases hat : wa.traceparent with
                  | none => rw [hbs, hat] at htr; simp at htr
                  | some s =>
                    rw [hbs, hat] at htr; simp only [Option.map_some, Option.some.injEq] at htr
                    have hlen : s.toUTF8.toList.length = bs.length := by rw [← htr, absBytes_length]
                    have hf : decide (s.toUTF8.toList.length ≤ TRACE_CAP.val ∧ s.toUTF8.toList.length ≤ 4294967295) = false := by
                      rw [decide_eq_false_iff_not, hlen]; exact hnf
                    simp only [a, hat, Option.all_some, hf, Bool.and_false]
            cases rsrc_ok <;> cases rdst_ok <;> exact hcopy_step _ rfl
        · step with decodeerror_to_status_code_spec .AuthorityTooLong as ⟨uc, huc⟩
          refine ⟨Or.inl huc, fun a ha => ?_⟩
          apply Or.inl
          cases hfit : attrsAuthoritiesFit a with
          | false => rfl
          | true => exact absurd (.inr hdst_long) (not_wireHasLongAuthority_of_fit ha hfit)
    · step with decodeerror_to_status_code_spec .AuthorityTooLong as ⟨uc, huc⟩
      refine ⟨Or.inl huc, fun a ha => ?_⟩
      apply Or.inl
      cases hfit : attrsAuthoritiesFit a with
      | false => rfl
      | true => exact absurd (.inl hsrc_long) (not_wireHasLongAuthority_of_fit ha hfit)

theorem decode_uattributes_into_spec {TOKEN_CAP TRACE_CAP : Usize}
    (d : uri.UriDescriptor) (bytes : Slice U8)
    (out : up_core.attributes.owned.UAttributes TOKEN_CAP TRACE_CAP) :
    attributes.decode_uattributes_into d bytes out ⦃ r =>
      match r with
      | (.Ok _, decoded) =>
          ∃ a, uattributesGD (absDesc d) (absBytes bytes) = .ok a ∧
            Protobuf.uattributes? (absDesc d) (absBytes bytes) = some a ∧
            attrsAuthoritiesFit a = true ∧
            (UPProtocol.Basics.kind? a.kind).isSome = true ∧
            ownedCapsFit TOKEN_CAP TRACE_CAP a = true ∧
            OwnedAttributesRel decoded a
      | (.Err e, out') =>
          out' = out ∧
          (absCode e = 3 ∨ absCode e = 8 ∨ absCode e = 11) ∧
          (∀ a, uattributesGD (absDesc d) (absBytes bytes) = .ok a →
            attrsAuthoritiesFit a = false ∨
            UPProtocol.Basics.kind? a.kind = none ∨
            ownedCapsFit TOKEN_CAP TRACE_CAP a = false) ⦄ := by
  unfold attributes.decode_uattributes_into
  have hag := uattributesGD_agrees (absDesc d) (absBytes bytes)
  step with read_attributes_into_spec d bytes attributes.AttrFields.impl.EMPTY {} bytes 0#usize
    (by simp) (by simp [absRange_full]) (attr_fields_empty_rel (absDesc d) bytes) as ⟨r1, acc, hr1⟩
  unfold uattributesGD finalizeAttributesGD at hag ⊢
  rw [absBytes_length] at hag ⊢
  cases hgd : readAttributesGD (absDesc d) bytes.length {} (absBytes bytes) with
  | error e' =>
    rw [hgd] at hr1 hag
    simp only [Bind.bind, Except.bind] at hag ⊢
    cases r1 with
    | Ok _ => exact absurd hr1.2.2 False.elim
    | Err err =>
      obtain ⟨hniu, hnal, herr⟩ := hr1
      step with decodeerror_to_status_code_spec err as ⟨uc, huc⟩
      refine ⟨?_, fun _ hc => by cases hc⟩
      cases err with
      | Malformed => exact Or.inl huc
      | OutOfRange => exact Or.inr (Or.inr huc)
      | GroupDepthExceeded => exact Or.inr (Or.inl huc)
      | InvalidUuid => exact absurd rfl hniu
      | AuthorityTooLong => exact absurd rfl hnal
  | ok wa =>
    rw [hgd] at hr1 hag
    simp only [Bind.bind, Except.bind] at hag ⊢
    cases r1 with
    | Err _ => exact absurd hr1.2.2 False.elim
    | Ok _ =>
      obtain ⟨_, _, hrel⟩ := hr1
      apply WP.spec_mono (finalize_into_owned_attributes_spec d bytes acc wa out hrel)
      intro res hres
      cases res with
      | mk r2 out' =>
        cases r2 with
        | Ok _ =>
          obtain ⟨a, hf, hfit, hkind, hcap, hown⟩ := hres
          rw [hf] at hag
          exact ⟨a, by simp [hf, need], hag, hfit, hkind, hcap, hown⟩
        | Err uc =>
          obtain ⟨hout, hcode, hfail⟩ := hres
          refine ⟨hout, by rcases hcode with h | h; exact Or.inl h; exact Or.inr (Or.inl h), fun a ha => ?_⟩
          have hf : Protobuf.finalizeAttributes (absDesc d) wa = some a := by
            cases h' : Protobuf.finalizeAttributes (absDesc d) wa with
            | none => rw [h'] at ha; cases ha
            | some a' => rw [h'] at ha; simp only [need, Except.ok.injEq] at ha; subst ha; rfl
          exact hfail a hf

/-! ## `UMessage` decoding (`read_message_fields`, `decode_umessage`) -/

/-- Outcome relation for `read_message_fields`. -/
def MsgReadOut (d : Protobuf.Descriptor) (bs : Slice U8)
    (r : (core.result.Result (Option (Usize × Usize)) message.DecodeError) × attributes.AttrFields)
    (g : Decoded (Protobuf.WireAttributes × Option Bytes)) : Prop :=
  r.1 ≠ .Err .InvalidUuid ∧ r.1 ≠ .Err .AuthorityTooLong ∧
  match r.1, g with
  | .Ok pspan, .ok (wa, pay) =>
      AttrFieldsRel d bs r.2 wa ∧
      pspan.map (fun p => absRange bs p.1.val p.2.val) = pay ∧
      (∀ p, pspan = some p → p.1.val ≤ p.2.val ∧ p.2.val ≤ bs.length)
  | .Err e, .error e' => absErr e = e'
  | _, _ => False

private theorem read_message_fields_loop_unfold (d : uri.UriDescriptor)
    (attrs : attributes.AttrFields) (bs : Slice U8)
    (pspan : Option (Usize × Usize)) (off : Usize) :
    attributes.read_message_fields_loop d attrs bs pspan off =
      (do let r ← attributes.read_message_fields_loop.body d bs attrs pspan off
          match r with
          | ControlFlow.cont (a', p', o') => attributes.read_message_fields_loop d a' bs p' o'
          | ControlFlow.done x => ok x) := by
  rw [attributes.read_message_fields_loop, loop.eq_1]
  congr 1; funext r; rcases r with ⟨a', p', o'⟩ | x <;> rfl

private theorem readMessageGD_step (d : Protobuf.Descriptor) (fuel : Nat)
    (acc : Protobuf.WireAttributes × Option Bytes) (x : UInt8) (xs : Bytes) :
    readMessageGD d (fuel + 1) acc (x :: xs) =
      match (readVar 5 (x :: xs)).filter (fun q => keyValid q.1) with
      | none => .error .malformed
      | some (key, rest) =>
        msgFieldStep d acc (key / 8) (key % 8) rest >>= fun p => readMessageGD d fuel p.1 p.2 := by
  rw [readMessageGD]
  cases hv : readVar 5 (x :: xs) with
  | none => rfl
  | some p =>
    obtain ⟨key, rest⟩ := p
    by_cases hk : keyValid key = true
    · simp [need, check, hk, Option.filter, Bind.bind, Except.bind]
    · simp [need, check, hk, Option.filter, Bind.bind, Except.bind]

theorem read_message_fields_loop_spec (d : uri.UriDescriptor) (bs : Slice U8) :
    ∀ (t : Nat) (attrs : attributes.AttrFields) (pspan : Option (Usize × Usize)) (off : Usize)
      (wa : Protobuf.WireAttributes) (pay : Option Bytes) (F : Nat),
      bs.length - off.val = t → off.val ≤ bs.length → bs.length - off.val ≤ F →
      AttrFieldsRel (absDesc d) bs attrs wa →
      pspan.map (fun p => absRange bs p.1.val p.2.val) = pay →
      (∀ p, pspan = some p → p.1.val ≤ p.2.val ∧ p.2.val ≤ bs.length) →
      attributes.read_message_fields_loop d attrs bs pspan off ⦃ r =>
        MsgReadOut (absDesc d) bs r
          (readMessageGD (absDesc d) F (wa, pay) ((absBytes bs).drop off.val)) ⦄ := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro attrs pspan off wa pay F ht hoff hF hrel hpay hpb
  rw [read_message_fields_loop_unfold]
  unfold attributes.read_message_fields_loop.body
  rw [get_from bs off hoff]
  simp only [bind_ok, core.slice.Slice.is_empty, slice_drop_length]
  set L := absBytes bs with hL
  by_cases he : bs.length - off.val = 0
  · have hnil : L.drop off.val = [] := by
      apply List.drop_eq_nil_of_le; rw [hL, absBytes_length]; omega
    simp only [he, decide_true, ↓reduceIte, hnil, bind_ok, WP.spec_ok, MsgReadOut, ne_eq,
      reduceCtorEq, not_false_eq_true, true_and]
    cases F <;> exact ⟨hrel, hpay, hpb⟩
  · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨x, xs, hxs⟩ : ∃ x xs, L.drop off.val = x :: xs := by
      cases h : L.drop off.val with
      | nil =>
        exfalso; have := congrArg List.length h
        simp only [List.length_drop, hL, absBytes_length, List.length_nil] at this; omega
      | cons x xs => exact ⟨x, xs, rfl⟩
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [hxs, readMessageGD_step]
    step with read_tag_spec (bs.drop off) as ⟨o1, ho1, hb1⟩
    rw [absBytes_drop, ← hL, hxs] at ho1
    rw [← ho1]
    cases o1 with
    | none => simp [MsgReadOut, absErr]
    | some p =>
      obtain ⟨kt, kl⟩ := p
      obtain ⟨hwt8, _, _, _, hkl0, hkll⟩ := hb1 (kt, kl) rfl
      simp only at hwt8 hkl0 hkll
      rw [slice_drop_length] at hkll
      simp only [Option.map_some]
      have hdiv : (kt.field_num.val * 8 + kt.kind.val) / 8 = kt.field_num.val := by omega
      have hmod : (kt.field_num.val * 8 + kt.kind.val) % 8 = kt.kind.val := by omega
      rw [hdiv, hmod]
      have hwadd : (core.num.Usize.wrapping_add off kl).val = off.val + kl.val :=
        usize_wadd _ _ (by have := slice_len_le_max bs; omega)
      have hrest : List.drop kl.val (x :: xs) = L.drop (off.val + kl.val) := by
        rw [← hxs, List.drop_drop, Nat.add_comm]
      rw [hrest]
      simp only [lift, bind_ok, tag.WireTag.impl.field_number, tag.WireTag.impl.wire_type,
        uncurry_apply_pair]
      set start := core.num.Usize.wrapping_add off kl with hstart
      have hst_val : start.val = off.val + kl.val := hwadd
      have hsl : start.val ≤ bs.length := by omega
      have hdropst : List.drop (off.val + kl.val) L = L.drop start.val := by rw [hst_val]
      rw [hdropst]
      unfold msgFieldStep
      by_cases h1 : kt.field_num.val = 1
      · have h1' : kt.field_num = 1#u32 := by scalar_tac
        simp only [h1', ↓reduceIte, show (1#u32).val = 1 from rfl]
        obtain ⟨rb, hrb_eq, hrb, hbb⟩ := ok_of_spec (read_block_spec kt.kind bs start hsl)
        have hrmal := read_block_err_is_malformed kt.kind bs start hsl
        rw [hrb_eq, WP.spec_ok] at hrmal
        rw [hrb_eq, bind_ok, ← hrb]
        cases rb with
        | Err err =>
          obtain rfl := hrmal err rfl
          simp [blockOut, MsgReadOut, absErr, Bind.bind, Except.bind]
        | Ok span =>
          obtain ⟨first, stop⟩ := span
          obtain ⟨hsf, hft, hst⟩ := hbb first stop rfl
          simp only [uncurry_apply_pair, blockOut, Bind.bind, Except.bind]
          step with byte_span_spec bs first stop as ⟨osub, hosub⟩
          simp only [hft, hst, and_self, ↓reduceIte] at hosub
          cases osub with
          | none => simp at hosub
          | some sub =>
            dsimp only
            simp only [Option.map_some, Option.some.injEq] at hosub
            have hlen_sub : sub.length = stop.val - first.val := by
              rw [← absBytes_length, hosub, absRange_length bs first.val stop.val hft hst]
            have hlen_rng : (absRange bs first.val stop.val).length = sub.length := by
              rw [← hosub, absBytes_length]
            have hbase_le : first.val + sub.length ≤ bs.length := by rw [hlen_sub]; omega
            have hsub_in : absBytes sub = absRange bs first.val (first.val + sub.length) := by
              rw [hlen_sub, show first.val + (stop.val - first.val) = stop.val by omega, hosub]
            obtain ⟨⟨r1, attrs1⟩, hr1_eq, hniu, hnal, hr1⟩ :=
              ok_of_spec (read_attributes_into_spec d bs attrs wa sub first hbase_le hsub_in hrel)
            rw [hr1_eq, bind_ok]
            simp only [uncurry_apply_pair]
            rw [hlen_rng]
            rw [hosub] at hr1
            cases hra : readAttributesGD (absDesc d) sub.length wa (absRange bs first.val stop.val) with
            | error e' =>
              rw [hra] at hr1
              cases r1 with
              | Ok _ => exact absurd hr1 False.elim
              | Err err =>
                simp only [bind_ok, WP.spec_ok, MsgReadOut]
                cases err with
                | Malformed => exact ⟨by simp, by simp, hr1⟩
                | OutOfRange => exact ⟨by simp, by simp, hr1⟩
                | GroupDepthExceeded => exact ⟨by simp, by simp, hr1⟩
                | InvalidUuid => exact absurd rfl hniu
                | AuthorityTooLong => exact absurd rfl hnal
            | ok wa1 =>
              rw [hra] at hr1
              cases r1 with
              | Err _ => exact absurd hr1 False.elim
              | Ok _ =>
                simp only [bind_ok, Except.pure]
                have hlt : bs.length - stop.val < t := by omega
                have hF' : bs.length - stop.val ≤ F' := by omega
                exact ih (bs.length - stop.val) hlt attrs1 pspan stop wa1 pay F' rfl hst hF' hr1 hpay hpb
      · have h1' : ¬ kt.field_num = 1#u32 := by scalar_tac
        simp only [h1', h1, ↓reduceIte]
        by_cases h2 : kt.field_num.val = 2
        · have h2' : kt.field_num = 2#u32 := by scalar_tac
          simp only [h2', ↓reduceIte, show (2#u32).val = 2 from rfl]
          obtain ⟨rb, hrb_eq, hrb, hbb⟩ := ok_of_spec (read_block_spec kt.kind bs start hsl)
          have hrmal := read_block_err_is_malformed kt.kind bs start hsl
          rw [hrb_eq, WP.spec_ok] at hrmal
          rw [hrb_eq, bind_ok, ← hrb]
          cases rb with
          | Err err =>
            obtain rfl := hrmal err rfl
            simp [blockOut, MsgReadOut, absErr, Bind.bind, Except.bind]
          | Ok span =>
            obtain ⟨first, stop⟩ := span
            obtain ⟨hsf, hft, hst⟩ := hbb first stop rfl
            simp only [uncurry_apply_pair, blockOut, bind_ok, Bind.bind, Except.bind,
              Pure.pure, Except.pure]
            have hlt : bs.length - stop.val < t := by omega
            have hF' : bs.length - stop.val ≤ F' := by omega
            exact ih (bs.length - stop.val) hlt attrs (some (first, stop)) stop wa
              (some (absRange bs first.val stop.val)) F' rfl hst hF' hrel rfl
              (fun p hp => by cases Option.some.inj hp; exact ⟨hft, hst⟩)
        · have h2' : ¬ kt.field_num = 2#u32 := by scalar_tac
          simp only [h2', h2, ↓reduceIte]
          obtain ⟨rsk, hrsk_eq, _, hnor, hniu, hnal, _⟩ :=
            ok_of_spec (skip_unknown_spec kt.field_num kt.kind bs start hsl)
          have hout := skip_unknown_out_spec kt.field_num kt.kind bs start hsl
          rw [hrsk_eq, WP.spec_ok] at hout
          obtain ⟨hrsk, hbsk⟩ := hout
          rw [hrsk_eq, bind_ok, ← hrsk]
          cases rsk with
          | Err err =>
            cases err with
            | Malformed => simp [endOut, MsgReadOut, absErr, Bind.bind, Except.bind]
            | OutOfRange => exact absurd rfl hnor
            | GroupDepthExceeded => simp [endOut, MsgReadOut, absErr, Bind.bind, Except.bind]
            | InvalidUuid => exact absurd rfl hniu
            | AuthorityTooLong => exact absurd rfl hnal
          | Ok stop =>
            obtain ⟨hs1, hs2⟩ := hbsk stop rfl
            simp only [endOut, bind_ok, Bind.bind, Except.bind, Pure.pure, Except.pure]
            have hlt : bs.length - stop.val < t := by omega
            have hF' : bs.length - stop.val ≤ F' := by omega
            exact ih (bs.length - stop.val) hlt attrs pspan stop wa pay F' rfl hs2 hF' hrel hpay hpb

theorem read_message_fields_spec (d : uri.UriDescriptor) (bs : Slice U8) :
    attributes.read_message_fields d attributes.AttrFields.impl.EMPTY bs ⦃ r =>
      MsgReadOut (absDesc d) bs r
        (readMessageGD (absDesc d) bs.length ({}, none) (absBytes bs)) ⦄ := by
  unfold attributes.read_message_fields
  simpa using read_message_fields_loop_spec d bs bs.length
    attributes.AttrFields.impl.EMPTY none 0#usize {} none bs.length
    (by simp) (by simp) (by simp) (attr_fields_empty_rel (absDesc d) bs) rfl (fun _ h => by cases h)

theorem decode_umessage_spec (d : uri.UriDescriptor) (bs : Slice U8) :
    attributes.decode_umessage d bs ⦃ r =>
      (∀ dec, r = .Ok dec → ∃ w, umessageGD (absDesc d) (absBytes bs) = .ok w ∧
        Protobuf.umessage? (absDesc d) (absBytes bs) = some w ∧
        DecodedMessageRel dec w ∧ attrsAuthoritiesFit w.attributes = true) ∧
      (r = .Err .AuthorityTooLong →
        ∃ wa pay, readMessageGD (absDesc d) bs.length ({}, none) (absBytes bs) = .ok (wa, pay) ∧
          wireHasLongAuthority (absDesc d) wa) ∧
      (r = .Err .Malformed → umessageGD (absDesc d) (absBytes bs) = .error .malformed ∧
        Protobuf.umessage? (absDesc d) (absBytes bs) = none) ∧
      (r = .Err .OutOfRange → umessageGD (absDesc d) (absBytes bs) = .error .outOfRange ∧
        Protobuf.umessage? (absDesc d) (absBytes bs) = none) ∧
      (r = .Err .GroupDepthExceeded → umessageGD (absDesc d) (absBytes bs) = .error .depthExceeded) ∧
      r ≠ .Err .InvalidUuid ⦄ := by
  unfold attributes.decode_umessage
  have hag := umessageGD_agrees (absDesc d) (absBytes bs)
  step with read_message_fields_spec d bs as ⟨r1, acc, hr1⟩
  unfold umessageGD finalizeAttributesGD at hag ⊢
  rw [absBytes_length] at hag ⊢
  cases hgd : readMessageGD (absDesc d) bs.length ({}, none) (absBytes bs) with
  | error e' =>
    rw [hgd] at hr1 hag
    simp only [Bind.bind, Except.bind] at hag ⊢
    cases r1 with
    | Ok _ => exact absurd hr1.2.2 False.elim
    | Err err =>
      obtain ⟨hniu, hnal, herr⟩ := hr1
      subst herr
      cases err with
      | Malformed =>
        have hnone : Protobuf.umessage? (absDesc d) (absBytes bs) = none := hag (by decide)
        simp [absErr, hnone]
      | OutOfRange =>
        have hnone : Protobuf.umessage? (absDesc d) (absBytes bs) = none := hag (by decide)
        simp [absErr, hnone]
      | GroupDepthExceeded => simp [absErr]
      | InvalidUuid => exact absurd rfl hniu
      | AuthorityTooLong => exact absurd rfl hnal
  | ok pair =>
    obtain ⟨wa, pay⟩ := pair
    rw [hgd] at hr1 hag
    simp only [Bind.bind, Except.bind] at hag ⊢
    cases r1 with
    | Err _ => exact absurd hr1.2.2 False.elim
    | Ok pspan =>
      obtain ⟨_, _, hrel, hpay, hpb⟩ := hr1
      step with convert_opt_uri_spec d bs acc.source wa.source hrel.source as ⟨rsrc, hrsrc⟩
      cases hms : wa.source.mapM (Protobuf.convert? (absDesc d)) with
      | none =>
        rw [hms] at hrsrc; rw [hrsrc]
        have hf : Protobuf.finalizeAttributes (absDesc d) wa = none := by
          unfold Protobuf.finalizeAttributes; rw [hms]; rfl
        rw [hf] at hag
        have hnone : Protobuf.umessage? (absDesc d) (absBytes bs) = none := hag (by decide)
        simp [hf, need, hnone]
      | some src =>
        rw [hms] at hrsrc; dsimp only at hrsrc
        rcases convert_opt_uri_split hrsrc hms with ⟨rsrc_ok, rfl, hsrc_rel, hsrc_fit⟩ | ⟨rfl, hsrc_long⟩
        · step with convert_opt_uri_spec d bs acc.sink wa.sink hrel.sink as ⟨rdst, hrdst⟩
          cases hmd : wa.sink.mapM (Protobuf.convert? (absDesc d)) with
          | none =>
            rw [hmd] at hrdst; rw [hrdst]
            have hf : Protobuf.finalizeAttributes (absDesc d) wa = none := by
              unfold Protobuf.finalizeAttributes; rw [hms, hmd]; rfl
            rw [hf] at hag
            have hnone : Protobuf.umessage? (absDesc d) (absBytes bs) = none := hag (by decide)
            simp [hf, need, hnone]
          | some dst =>
            rw [hmd] at hrdst; dsimp only at hrdst
            rcases convert_opt_uri_split hrdst hmd with ⟨rdst_ok, rfl, hdst_rel, hdst_fit⟩ | ⟨rfl, hdst_long⟩
            · dsimp only
              obtain ⟨_, hrtok_call, tok_sl, rfl, htok⟩ :=
                ok_of_spec (resolve_span_spec bs acc.token_span hrel.token_bounds)
              rw [hrtok_call, bind_ok]
              dsimp only
              obtain ⟨_, hrtr_call, tr_sl, rfl, htr⟩ :=
                ok_of_spec (resolve_span_spec bs acc.traceparent_span hrel.traceparent_bounds)
              rw [hrtr_call, bind_ok]
              dsimp only
              obtain ⟨_, hrpay_call, pay_sl, rfl, hpay_sl⟩ :=
                ok_of_spec (resolve_span_spec bs pspan hpb)
              rw [hrpay_call, bind_ok]
              dsimp only
              rw [hrel.token] at htok
              rw [hrel.traceparent] at htr
              rw [hpay] at hpay_sl
              set a : Protobuf.DecodedAttributes :=
                ⟨wa.id, wa.kind, src, dst, wa.priority, wa.ttl, wa.permissionLevel,
                  wa.commstatus, wa.requestId, wa.token, wa.traceparent, wa.encoding⟩
              have hfin : Protobuf.finalizeAttributes (absDesc d) wa = some a := by
                unfold Protobuf.finalizeAttributes; simp [hms, hmd, a]
              rw [hfin] at hag
              rw [WP.spec_ok]
              refine ⟨fun dec hdec => ?_, by simp, by simp, by simp, by simp, by simp⟩
              cases core.result.Result.Ok.inj hdec
              refine ⟨{ attributes := a, payload := pay }, by simp [hfin, need, Except.pure],
                hag, ⟨⟨hrel.id, hrel.kind_raw, hsrc_rel, hdst_rel, hrel.priority, hrel.ttl,
                  hrel.permission_level, hrel.commstatus, hrel.request_id, htok, htr, hrel.encoding⟩,
                  hpay_sl⟩, by unfold attrsAuthoritiesFit; rw [Bool.and_eq_true]; exact ⟨hsrc_fit, hdst_fit⟩⟩
            · rw [WP.spec_ok]
              exact ⟨by simp, fun _ => ⟨wa, pay, rfl, .inr hdst_long⟩, by simp, by simp, by simp, by simp⟩
        · rw [WP.spec_ok]
          exact ⟨by simp, fun _ => ⟨wa, pay, rfl, .inl hsrc_long⟩, by simp, by simp, by simp, by simp⟩

end UpWireProtobufCore

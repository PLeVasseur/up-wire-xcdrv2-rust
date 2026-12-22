-- SPDX-License-Identifier: Apache-2.0
import UpWireXcdr2Core.Headline

/-!
# Spec anchors for the A01 obligations

A01 requires each obligation's statement to name a declaration of a blob-verified
`UPProtocol.Spec` module. The `*_refines` statements of the operations below express their result
only in Rust terms or through a local definition. Each `*_anchored` theorem restates that result
unchanged and adds the pinned-spec view it feeds:

* `Clone` and `PartialEq::eq`: the value (or the equality verdict) is the same in the spec's
  vocabulary: `Primitive` and `width`, `Field` and `size`, the `frame` header, `bodyLength` and
  `extent`, `validSchema`, `ready`, `writeLE`, `extract`, and the refusals of `validSchema`,
  `decode` and scalar decoding.
* getters and `Xcdr2Encoded::new`: the returned value is the matching part of the spec's
  `frame`, `bodyLength`, `maxInput` or `ready` view, and `EncodedScalar::as_bytes` is `writeLE`.
* helpers: `Xcdr2Primitive::admits` is exactly the existence of a spec `Scalar`,
  `boolean_octets` is `boolRun` over the whole slice, the name checks are about the spec's
  `Field.name`, a refused member check falsifies `validSchema`, `octet 3` gives the `trailer`,
  and `place` keeps the length of the frame's spec byte image and everything before the written
  octets.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Wires UPProtocol.Wires.XCDR2
open UpWireXcdr2Core

namespace UpWireXcdr2Core.Headline

/-! ## Spec facts used by the anchors -/

theorem absKind_inj {a b : primitive.Xcdr2Primitive} : absKind a = absKind b ↔ a = b := by
  cases a <;> cases b <;> simp [absKind]

theorem boolRun_all : ∀ l : Bytes, boolRun l.length l = l.all (fun b => b == 0 || b == 1)
  | [] => by simp [boolRun]
  | b :: bs => by simp [boolRun, boolRun_all bs]

theorem setupRefusal_some_invalid {limit : Nat} {s : Schema} {e : bounds.SetupError}
    (h : setupRefusal limit s = some e) : validSchema limit s = false := by
  cases hv : validSchema limit s
  · rfl
  · rw [(setupRefusal_none limit s).mpr hv] at h; cases h

theorem memberRefusal_some_invalid {s : Schema} {e : bounds.SetupError}
    (h : memberRefusal s = some e) (limit : Nat) : validSchema limit s = false := by
  apply setupRefusal_some_invalid (e := if 268402688 < s.length then .TooManyFields else e)
  unfold setupRefusal
  split_ifs <;> simp [h]

theorem decodeRefusal_some_none {s : Schema} {limit : Nat} {bs : Bytes} {e : codec.Xcdr2Error}
    (hv : validSchema limit s = true) (h : decodeRefusal s bs = some e) :
    decode (single s limit) bs = none := by
  by_contra hd
  rw [(decodeRefusal_none s limit hv bs).mpr hd] at h; cases h

theorem maxInput_single (s : Schema) (limit : Nat) : maxInput (single s limit) = extent s := by
  simp [maxInput, single, writers]

/-! ## `primitive` -/

theorem xcdr2_primitive_admits_anchored (k : primitive.Xcdr2Primitive) (n : U64) :
    ∃ r, primitive.Xcdr2Primitive.impl.admits k n = ok r ∧ (r = decide (Legal (absKind k) n.val) ∧
      (r = true ↔ ∃ x : Scalar (absKind k), x.bits.toNat = n.val)) := by
  obtain ⟨r, h, hr⟩ := xcdr2_primitive_admits_refines k n
  refine ⟨r, h, hr, ?_⟩
  subst hr
  simp only [decide_eq_true_eq, Legal]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨BitVec.ofNat _ n.val, fun hb => ?_⟩, ?_⟩
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]; exact h2 hb
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  · rintro ⟨x, hx⟩
    rw [← hx]
    exact ⟨x.bits.isLt, x.legal⟩

theorem boolean_octets_anchored (s : Slice U8) :
    ∃ r, primitive.boolean_octets s = ok r ∧ (r = (absBytes s).all (fun b => b == 0 || b == 1) ∧
      r = boolRun (absBytes s).length (absBytes s)) := by
  obtain ⟨r, h, hr⟩ := boolean_octets_refines s
  exact ⟨r, h, hr, by rw [boolRun_all]; exact hr⟩

theorem xcdr2_encoded_new_anchored (n : U64) :
    ∃ r, primitive.Xcdr2Encoded.impl.new n = ok r ∧
      match r with
      | none => 2 ^ 32 ≤ n.val
      | some e => (e.delimiter = n ∧ EncodedOK e) ∧
          ∀ body : Bytes, body.length = n.val → (frame body).take 8 = headerOctets e.delimiter.val := by
  obtain ⟨r, h, hr⟩ := xcdr2_encoded_new_refines n
  refine ⟨r, h, ?_⟩
  cases r with
  | none => exact hr
  | some e =>
    refine ⟨hr, fun body hb => ?_⟩
    rw [frame_take_eight, hb, hr.1]

theorem xcdr2_encoded_body_length_anchored (e : primitive.Xcdr2Encoded) :
    ∃ r, primitive.Xcdr2Encoded.impl.body_length e = ok r ∧ (r = e.delimiter ∧
      ∀ body : Bytes, body.length = r.val → (frame body).take 8 = headerOctets e.delimiter.val) := by
  obtain ⟨r, h, hr⟩ := xcdr2_encoded_body_length_refines e
  exact ⟨r, h, hr, fun body hb => by rw [frame_take_eight, hb, hr]⟩

/-! ## `bounds` -/

theorem pass_ok (c : U64) (p : Prop) [Decidable p] (e : bounds.SetupError) :
    pass c p e = .Ok c ↔ p := by
  unfold pass; split <;> simp_all

theorem names_eq (l : List primitive.Xcdr2Field) :
    (absSchema l).map Field.name = (l.map (·.label)).map absLabel := by
  simp [absSchema, absField, Function.comp_def]

theorem label_absent_step_anchored (fields : Slice primitive.Xcdr2Field) (label : Slice U8)
    (i : Usize) (c : U64) (hin : i.val < fields.val.length) :
    ∃ r, bounds.LabelAbsent.Insts.Up_wire_xcdrv2WalkMemberStepSetupError.step ⟨fields, label⟩ i c = ok r ∧
      (r = pass c (fields.val[i.val].label ≠ label) .DuplicateName ∧
        (r = .Ok c ↔ (absField fields.val[i.val]).name ≠ absLabel label)) := by
  obtain ⟨r, h, hr⟩ := label_absent_step_refines fields label i c hin
  refine ⟨r, h, hr, ?_⟩
  subst hr
  have : (absField fields.val[i.val]).name = absLabel fields.val[i.val].label := rfl
  rw [pass_ok, this, ne_eq, ne_eq, absLabel_inj]

theorem walk_label_absent_anchored (fields : Slice primitive.Xcdr2Field) (label : Slice U8)
    (i : Usize) (c : U64) :
    ∃ r, walk.walk bounds.LabelAbsent.Insts.Up_wire_xcdrv2WalkMemberStepSetupError ⟨fields, label⟩ i (Slice.len fields) c = ok r ∧
      (r = pass c (label ∉ (fields.val.drop i.val).map (·.label)) .DuplicateName ∧
        (r = .Ok c ↔ absLabel label ∉ (absSchema (fields.val.drop i.val)).map Field.name)) := by
  obtain ⟨r, h, hr⟩ := walk_label_absent_refines fields label i c
  refine ⟨r, h, hr, ?_⟩
  subst hr
  have hiff : absLabel label ∉ (absSchema (fields.val.drop i.val)).map Field.name ↔
      label ∉ (fields.val.drop i.val).map (·.label) := by
    rw [names_eq]
    constructor
    · intro hn hm
      exact hn (List.mem_map_of_mem hm)
    · intro hn hm
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
      exact hn (absLabel_inj.mp he ▸ hb)
  rw [hiff, pass_ok]

theorem distinct_names_step_anchored (fields : Slice primitive.Xcdr2Field) (i : Usize) (c : U64)
    (hin : i.val < fields.val.length) :
    ∃ r, bounds.DistinctNames.Insts.Up_wire_xcdrv2WalkMemberStepSetupError.step ⟨fields⟩ i c = ok r ∧
      (r = pass c (fields.val[i.val].label ∉ (fields.val.drop (i.val + 1)).map (·.label))
          .DuplicateName ∧
        (r = .Ok c ↔ (absField fields.val[i.val]).name ∉
          (absSchema (fields.val.drop (i.val + 1))).map Field.name)) := by
  obtain ⟨r, h, hr⟩ := distinct_names_step_refines fields i c hin
  refine ⟨r, h, hr, ?_⟩
  subst hr
  have hiff : (absField fields.val[i.val]).name ∉
        (absSchema (fields.val.drop (i.val + 1))).map Field.name ↔
      fields.val[i.val].label ∉ (fields.val.drop (i.val + 1)).map (·.label) := by
    rw [names_eq]
    constructor
    · intro hn hm
      exact hn (List.mem_map_of_mem hm)
    · intro hn hm
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
      exact hn (absLabel_inj.mp he ▸ hb)
  rw [hiff, pass_ok]

theorem walk_distinct_names_anchored (fields : Slice primitive.Xcdr2Field) (i : Usize) (c : U64) :
    ∃ r, walk.walk bounds.DistinctNames.Insts.Up_wire_xcdrv2WalkMemberStepSetupError ⟨fields⟩ i (Slice.len fields) c = ok r ∧
      (r = pass c ((fields.val.drop i.val).map (·.label)).Nodup .DuplicateName ∧
        (r = .Ok c ↔ ((absSchema (fields.val.drop i.val)).map Field.name).Nodup)) := by
  obtain ⟨r, h, hr⟩ := walk_distinct_names_refines fields i c
  refine ⟨r, h, hr, ?_⟩
  subst hr
  rw [← nodup_names, pass_ok]

theorem member_checks_step_anchored (fields : Slice primitive.Xcdr2Field) (i : Usize) (c : U64)
    (hin : i.val < fields.val.length) :
    ∃ r, bounds.MemberChecks.Insts.Up_wire_xcdrv2WalkMemberStepSetupError.step ⟨fields⟩ i c = ok r ∧
      (r = refusing c (memberRefusal (absSchema [fields.val[i.val]])) ∧
        ∀ e, r = .Err e → ∀ limit, validSchema limit (absSchema [fields.val[i.val]]) = false) := by
  obtain ⟨r, h, hr⟩ := member_checks_step_refines fields i c hin
  refine ⟨r, h, hr, fun e he limit => ?_⟩
  rw [hr] at he
  cases hm : memberRefusal (absSchema [fields.val[i.val]]) with
  | none => rw [hm] at he; cases he
  | some e' => exact memberRefusal_some_invalid hm limit

theorem walk_member_checks_anchored (fields : Slice primitive.Xcdr2Field) (i : Usize) (c : U64) :
    ∃ r, walk.walk bounds.MemberChecks.Insts.Up_wire_xcdrv2WalkMemberStepSetupError ⟨fields⟩ i (Slice.len fields) c = ok r ∧
      (r = refusing c (memberRefusal (absSchema (fields.val.drop i.val))) ∧
        ∀ e, r = .Err e → ∀ limit, validSchema limit (absSchema (fields.val.drop i.val)) = false) := by
  obtain ⟨r, h, hr⟩ := walk_member_checks_refines fields i c
  refine ⟨r, h, hr, fun e he limit => ?_⟩
  rw [hr] at he
  cases hm : memberRefusal (absSchema (fields.val.drop i.val)) with
  | none => rw [hm] at he; cases he
  | some e' => exact memberRefusal_some_invalid hm limit

theorem size_class_body_length_anchored (sc : bounds.SizeClass) :
    ∃ r, bounds.SizeClass.impl.body_length sc = ok r ∧ (r = sc.delimiter ∧
      ∀ s : Schema, sc.delimiter.val = bodyLength 8 s →
        r.val = bodyLength 8 s ∧ ∀ body : Bytes, body.length = r.val →
          (frame body).take 8 = headerOctets (bodyLength 8 s)) := by
  obtain ⟨r, h, hr⟩ := size_class_body_length_refines sc
  refine ⟨r, h, hr, fun s hs => ?_⟩
  subst hr
  exact ⟨hs, fun body hb => by rw [frame_take_eight, hb, hs]⟩

theorem size_class_extent_anchored (sc : bounds.SizeClass) :
    ∃ r, bounds.SizeClass.impl.extent sc = ok r ∧ (r = sc.frame_length ∧
      ∀ (s : Schema) (limit : Nat), sc.frame_length.val = extent s →
        r.val = maxInput (single s limit)) := by
  obtain ⟨r, h, hr⟩ := size_class_extent_refines sc
  exact ⟨r, h, hr, fun s limit hs => by rw [maxInput_single, hr, hs]⟩

/-! ## `codec` -/

theorem xcdr2_wire_fields_anchored (w : codec.Xcdr2Wire) :
    ∃ r, codec.Xcdr2Wire.impl.fields w = ok r ∧ (r = w.members ∧
      ∀ limit, WireOK w limit → ready (single (absSchema r.val) limit) = true) := by
  obtain ⟨r, h, hr⟩ := xcdr2_wire_fields_refines w
  exact ⟨r, h, hr, fun limit hw => by rw [ready_single, hr]; exact hw.1⟩

theorem xcdr2_wire_encoder_anchored (w : codec.Xcdr2Wire) (limit : Nat) (hw : WireOK w limit) :
    ∃ r, codec.Xcdr2Wire.impl.encoder w = ok r ∧ ((r.wire = w ∧ WireOK r.wire limit) ∧
      ready (single (absSchema r.wire.members.val) limit) = true) := by
  obtain ⟨r, h, hr⟩ := xcdr2_wire_encoder_refines w limit hw
  exact ⟨r, h, hr, by rw [ready_single]; exact hr.2.1⟩

theorem xcdr2_wire_decoder_anchored (w : codec.Xcdr2Wire) (limit : Nat) (hw : WireOK w limit) :
    ∃ r, codec.Xcdr2Wire.impl.decoder w = ok r ∧ ((r.wire = w ∧ WireOK r.wire limit) ∧
      ready (single (absSchema r.wire.members.val) limit) = true) := by
  obtain ⟨r, h, hr⟩ := xcdr2_wire_decoder_refines w limit hw
  exact ⟨r, h, hr, by rw [ready_single]; exact hr.2.1⟩

theorem place_anchored (out : Slice U8) (offset : U64) (src : Slice U8)
    (h : offset.val + src.length ≤ out.length) :
    ∃ r, codec.place out offset src = ok r ∧ (r.val = out.val.setSlice! offset.val src.val ∧
      (absBytes r).length = (absBytes out).length ∧
      (absBytes r).take offset.val = (absBytes out).take offset.val) := by
  obtain ⟨r, h', hr⟩ := place_refines out offset src h
  refine ⟨r, h', hr, ?_, ?_⟩
  · simp only [absBytes, octets, List.length_map, hr, List.length_setSlice!]
  · have hi : offset.val ≤ out.val.length := by
      have := h; simp only [Slice.length] at this; omega
    simp only [absBytes, octets, ← List.map_take, hr, List.setSlice!, List.append_assoc]
    rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_self]

theorem octet_anchored (frame : Slice U8) (i : Usize) :
    ∃ r, codec.octet frame i = ok r ∧ (r.val = (((absBytes frame).drop i.val).headD 0).toNat ∧
      (i.val = 3 → r.val % 4 = trailer (absBytes frame))) := by
  obtain ⟨r, h, hr⟩ := octet_refines frame i
  exact ⟨r, h, hr, fun hi => by rw [hr, hi]; rfl⟩

/-! ## `scalar` -/

theorem encoded_scalar_as_bytes_anchored (e : scalar.EncodedScalar) (h : ScalarOK e) :
    ∃ r, scalar.EncodedScalar.impl.as_bytes e = ok r ∧ ((absBytes r = element e ∧
      r.length = e.width.val) ∧ ∀ (k : Primitive) (n : Nat), Legal k n →
        element e = writeLE (width k) n →
          absBytes r = writeLE (width k) n ∧ readLE (absBytes r) = n) := by
  obtain ⟨r, h, hr⟩ := encoded_scalar_as_bytes_refines e h
  refine ⟨r, h, hr, fun k n hl he => ?_⟩
  rw [hr.1, he]
  exact ⟨rfl, readLE_writeLE _ _ hl.1⟩

/-! ## `PartialEq::eq` -/

theorem xcdr2_primitive_eq_anchored (a b : primitive.Xcdr2Primitive) :
    ∃ r, primitive.Xcdr2Primitive.Insts.CoreCmpPartialEqXcdr2Primitive.eq a b = ok r ∧
      ((r = true ↔ a = b) ∧ (r = true ↔ absKind a = absKind b) ∧
        (r = true → width (absKind a) = width (absKind b))) := by
  obtain ⟨r, h, hr⟩ := xcdr2_primitive_eq_refines a b
  refine ⟨r, h, hr, hr.trans absKind_inj.symm, fun ht => ?_⟩
  rw [hr.mp ht]

theorem xcdr2_encoded_eq_anchored (a b : primitive.Xcdr2Encoded) :
    ∃ r, primitive.Xcdr2Encoded.Insts.CoreCmpPartialEqXcdr2Encoded.eq a b = ok r ∧
      ((r = true ↔ a = b) ∧ (r = true → ∀ body : Bytes, body.length = a.delimiter.val →
        (frame body).take 8 = headerOctets b.delimiter.val)) := by
  obtain ⟨r, h, hr⟩ := xcdr2_encoded_eq_refines a b
  refine ⟨r, h, hr, fun ht body hb => ?_⟩
  rw [frame_take_eight, hb, hr.mp ht]

theorem codec_bounds_eq_anchored (a b : bounds.CodecBounds) :
    ∃ r, bounds.CodecBounds.Insts.CoreCmpPartialEqCodecBounds.eq a b = ok r ∧
      ((r = true ↔ a = b) ∧
        (r = true → ∀ s : Schema, validSchema a.max_size.val s = validSchema b.max_size.val s)) := by
  obtain ⟨r, h, hr⟩ := codec_bounds_eq_refines a b
  refine ⟨r, h, hr, fun ht s => ?_⟩
  rw [hr.mp ht]

theorem size_class_eq_anchored (a b : bounds.SizeClass) :
    ∃ r, bounds.SizeClass.Insts.CoreCmpPartialEqSizeClass.eq a b = ok r ∧
      ((r = true ↔ a = b) ∧ (r = true → ∀ s : Schema,
        (a.delimiter.val = bodyLength 8 s ↔ b.delimiter.val = bodyLength 8 s) ∧
        (a.frame_length.val = extent s ↔ b.frame_length.val = extent s))) := by
  obtain ⟨r, h, hr⟩ := size_class_eq_refines a b
  refine ⟨r, h, hr, fun ht s => ?_⟩
  rw [hr.mp ht]; exact ⟨Iff.rfl, Iff.rfl⟩

theorem setup_error_eq_anchored (a b : bounds.SetupError) :
    ∃ r, bounds.SetupError.Insts.CoreCmpPartialEqSetupError.eq a b = ok r ∧
      ((r = true ↔ a = b) ∧ ∀ (limit : Nat) (s : Schema), setupRefusal limit s = some a →
        (r = true ↔ setupRefusal limit s = some b) ∧ validSchema limit s = false) := by
  obtain ⟨r, h, hr⟩ := setup_error_eq_refines a b
  refine ⟨r, h, hr, fun limit s hs => ⟨?_, setupRefusal_some_invalid hs⟩⟩
  rw [hr, hs, Option.some.injEq]

theorem xcdr2_error_eq_anchored (a b : codec.Xcdr2Error) :
    ∃ r, codec.Xcdr2Error.Insts.CoreCmpPartialEqXcdr2Error.eq a b = ok r ∧
      ((r = true ↔ a = b) ∧ ∀ (s : Schema) (limit : Nat) (bs : Bytes), validSchema limit s = true →
        decodeRefusal s bs = some a →
          (r = true ↔ decodeRefusal s bs = some b) ∧ decode (single s limit) bs = none) := by
  obtain ⟨r, h, hr⟩ := xcdr2_error_eq_refines a b
  refine ⟨r, h, hr, fun s limit bs hv hd => ⟨?_, decodeRefusal_some_none hv hd⟩⟩
  rw [hr, hd, Option.some.injEq]

theorem scalar_error_eq_anchored (a b : scalar.ScalarError) :
    ∃ r, scalar.ScalarError.Insts.CoreCmpPartialEqScalarError.eq a b = ok r ∧
      ((r = true ↔ a = b) ∧ ∀ (k : Primitive) (s : Slice U8), DecodesTo k s (.Err a) →
        (r = true ↔ DecodesTo k s (.Err b)) ∧ (a = .LengthMismatch ↔ s.length ≠ width k)) := by
  obtain ⟨r, h, hr⟩ := scalar_error_eq_refines a b
  refine ⟨r, h, hr, fun k s hd => ?_⟩
  rw [hr]
  cases a <;> cases b <;> simp_all [DecodesTo]

/-! ## Derived `Clone` -/

theorem codec_bounds_clone_anchored (x : bounds.CodecBounds) :
    ∃ r, bounds.CodecBounds.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ s : Schema, validSchema r.max_size.val s = validSchema x.max_size.val s) := by
  obtain ⟨r, h, hr⟩ := codec_bounds_clone_refines x
  exact ⟨r, h, hr, fun s => by rw [hr]⟩

theorem size_class_clone_anchored (x : bounds.SizeClass) :
    ∃ r, bounds.SizeClass.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ ∀ s : Schema,
      (r.delimiter.val = bodyLength 8 s ↔ x.delimiter.val = bodyLength 8 s) ∧
      (r.frame_length.val = extent s ↔ x.frame_length.val = extent s)) := by
  obtain ⟨r, h, hr⟩ := size_class_clone_refines x
  exact ⟨r, h, hr, fun s => by rw [hr]; exact ⟨Iff.rfl, Iff.rfl⟩⟩

theorem setup_error_clone_anchored (x : bounds.SetupError) :
    ∃ r, bounds.SetupError.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ (limit : Nat) (s : Schema), setupRefusal limit s = some x →
        setupRefusal limit s = some r ∧ validSchema limit s = false) := by
  obtain ⟨r, h, hr⟩ := setup_error_clone_refines x
  exact ⟨r, h, hr, fun limit s hs => ⟨by rw [hr, hs], setupRefusal_some_invalid hs⟩⟩

theorem xcdr2_error_clone_anchored (x : codec.Xcdr2Error) :
    ∃ r, codec.Xcdr2Error.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ (s : Schema) (limit : Nat) (bs : Bytes), validSchema limit s = true →
        decodeRefusal s bs = some x →
          decodeRefusal s bs = some r ∧ decode (single s limit) bs = none) := by
  obtain ⟨r, h, hr⟩ := xcdr2_error_clone_refines x
  exact ⟨r, h, hr, fun s limit bs hv hd => ⟨by rw [hr, hd], decodeRefusal_some_none hv hd⟩⟩

theorem xcdr2_wire_clone_anchored (x : codec.Xcdr2Wire) :
    ∃ r, codec.Xcdr2Wire.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ limit, WireOK x limit → ready (single (absSchema r.members.val) limit) = true) := by
  obtain ⟨r, h, hr⟩ := xcdr2_wire_clone_refines x
  exact ⟨r, h, hr, fun limit hw => by rw [ready_single, hr]; exact hw.1⟩

theorem xcdr2_encoder_clone_anchored (x : codec.Xcdr2Encoder) :
    ∃ r, codec.Xcdr2Encoder.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ limit, WireOK x.wire limit → ready (single (absSchema r.wire.members.val) limit) = true) := by
  obtain ⟨r, h, hr⟩ := xcdr2_encoder_clone_refines x
  exact ⟨r, h, hr, fun limit hw => by rw [ready_single, hr]; exact hw.1⟩

theorem xcdr2_decoder_clone_anchored (x : codec.Xcdr2Decoder) :
    ∃ r, codec.Xcdr2Decoder.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ limit, WireOK x.wire limit → ready (single (absSchema r.wire.members.val) limit) = true) := by
  obtain ⟨r, h, hr⟩ := xcdr2_decoder_clone_refines x
  exact ⟨r, h, hr, fun limit hw => by rw [ready_single, hr]; exact hw.1⟩

theorem xcdr2_primitive_clone_anchored (x : primitive.Xcdr2Primitive) :
    ∃ r, primitive.Xcdr2Primitive.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      absKind r = absKind x ∧ width (absKind r) = width (absKind x)) := by
  obtain ⟨r, h, hr⟩ := xcdr2_primitive_clone_refines x
  exact ⟨r, h, hr, by rw [hr], by rw [hr]⟩

theorem xcdr2_field_clone_anchored (x : primitive.Xcdr2Field) :
    ∃ r, primitive.Xcdr2Field.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      absField r = absField x ∧ size (absField r) = size (absField x)) := by
  obtain ⟨r, h, hr⟩ := xcdr2_field_clone_refines x
  exact ⟨r, h, hr, by rw [hr], by rw [hr]⟩

theorem xcdr2_encoded_clone_anchored (x : primitive.Xcdr2Encoded) :
    ∃ r, primitive.Xcdr2Encoded.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ body : Bytes, body.length = x.delimiter.val →
        (frame body).take 8 = headerOctets r.delimiter.val) := by
  obtain ⟨r, h, hr⟩ := xcdr2_encoded_clone_refines x
  exact ⟨r, h, hr, fun body hb => by rw [frame_take_eight, hb, hr]⟩

theorem decoded_body_clone_anchored (x : codec.DecodedBody) :
    ∃ r, codec.DecodedBody.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ limit, BodyOK x limit → BodyOK r limit ∧
        scan 8 (absSchema r.wire.members.val) (absBytes r.octets) = true) := by
  obtain ⟨r, h, hr⟩ := decoded_body_clone_refines x
  exact ⟨r, h, hr, fun limit hb => by rw [hr]; exact ⟨hb, hb.2.2⟩⟩

theorem scalar_error_clone_anchored (x : scalar.ScalarError) :
    ∃ r, scalar.ScalarError.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ (k : Primitive) (s : Slice U8), DecodesTo k s (.Err x) →
        DecodesTo k s (.Err r) ∧ (r = .LengthMismatch ↔ s.length ≠ width k)) := by
  obtain ⟨r, h, hr⟩ := scalar_error_clone_refines x
  refine ⟨r, h, hr, fun k s hd => ?_⟩
  subst hr
  refine ⟨hd, ?_⟩
  cases r <;> simp_all [DecodesTo]

theorem encoded_scalar_clone_anchored (x : scalar.EncodedScalar) :
    ∃ r, scalar.EncodedScalar.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ (k : Primitive) (n : Nat), element x = writeLE (width k) n →
        element r = writeLE (width k) n) := by
  obtain ⟨r, h, hr⟩ := encoded_scalar_clone_refines x
  exact ⟨r, h, hr, fun k n he => by rw [hr]; exact he⟩

end UpWireXcdr2Core.Headline

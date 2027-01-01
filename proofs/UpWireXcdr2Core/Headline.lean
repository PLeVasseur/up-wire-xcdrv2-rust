-- SPDX-License-Identifier: Apache-2.0
import UpWireXcdr2Core.WireCodec
import UpWireXcdr2Core.Scalar

/-! Every Rust function of `up-wire-xcdrv2`, public, crate-visible or private, and every derived
`PartialEq::eq` and `Clone` returns successfully in Aeneas (no panic, overflow or divergence) and
satisfies its full postcondition against `UPProtocol.Wires.XCDR2`. Two kinds of item carry no
claim: the compiler-generated `Eq::assert_fields_are_eq`, which returns unit, and the caller-only
trait impls compiled out by `--cfg charon`. Refusals name the exact error variant: `setupRefusal`
and `decodeRefusal` list the spec's conjuncts and checks in the order Rust tests them, and
`firstInvalid` finds the first bad value. The generic loop `walk::walk` is stated once per
one-member step, from an arbitrary member index and cursor. `WireOK`, `BodyOK`, `ViewsOK`,
`EncodedOK` and `ScalarOK` are the invariants of types with private fields; the theorem about each
constructor establishes them. -/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.XCDR2

namespace UpWireXcdr2Core.Headline

/-! ## `primitive` -/

/-- `primitive::usize_to_u64` -/
theorem usize_to_u64_refines (x : Usize) :
    ∃ r, primitive.usize_to_u64 x = ok r ∧ r.val = x.val :=
  ok_of_spec (usize_to_u64_spec x)

/-- `primitive::u64_to_usize` -/
theorem u64_to_usize_refines (x : U64) :
    ∃ r, primitive.u64_to_usize x = ok r ∧
      match r with
      | none => Usize.max < x.val
      | some u => u.val = x.val :=
  ok_of_spec (u64_to_usize_spec x)

/-- `primitive::Xcdr2Primitive::width` -/
theorem xcdr2_primitive_width_refines (k : primitive.Xcdr2Primitive) :
    ∃ r, primitive.Xcdr2Primitive.impl.width k = ok r ∧ r.val = width (absKind k) :=
  ok_of_spec (width_spec k)

/-- `primitive::Xcdr2Primitive::byte_width` (private) -/
theorem xcdr2_primitive_byte_width_refines (k : primitive.Xcdr2Primitive) :
    ∃ r, primitive.Xcdr2Primitive.impl.byte_width k = ok r ∧ r.val = width (absKind k) :=
  ok_of_spec (byte_width_spec k)

/-- `primitive::Xcdr2Primitive::gap` -/
theorem xcdr2_primitive_gap_refines (k : primitive.Xcdr2Primitive) (p : U64) (f : Field)
    (hf : f.kind = absKind k) :
    ∃ r, primitive.Xcdr2Primitive.impl.gap k p = ok r ∧ r.val = gap p.val f :=
  ok_of_spec (gap_spec k p f hf)

/-- `primitive::Xcdr2Primitive::admits` -/
theorem xcdr2_primitive_admits_refines (k : primitive.Xcdr2Primitive) (n : U64) :
    ∃ r, primitive.Xcdr2Primitive.impl.admits k n = ok r ∧ r = decide (Legal (absKind k) n.val) :=
  ok_of_spec (admits_scalar_spec k n)

/-- `primitive::padding` -/
theorem padding_refines (n : U64) :
    ∃ r, primitive.padding n = ok r ∧ r.val = padding n.val :=
  ok_of_spec (padding_spec n)

/-- `primitive::boolean_octets` -/
theorem boolean_octets_refines (s : Slice U8) :
    ∃ r, primitive.boolean_octets s = ok r ∧
      r = (absBytes s).all (fun b => b == 0 || b == 1) :=
  ok_of_spec (boolean_octets_spec s)

/-- `primitive::zero_octets` -/
theorem zero_octets_refines (s : Slice U8) :
    ∃ r, primitive.zero_octets s = ok r ∧
      r = (absBytes s).all (fun b => b == 0) :=
  ok_of_spec (zero_octets_spec s)

/-- `primitive::array_size`, with the width of a member's element -/
theorem array_size_refines (w : U64) (d : Slice U32) (f : Field)
    (hw : w.val = width f.kind) (hd : f.dimensions = d.val.map (·.val)) :
    ∃ r, primitive.array_size w d = ok r ∧
      r.map (·.val) = if Sized f then some (size f) else none := by
  have h8 := width_le_eight f.kind
  obtain ⟨r, h, hr⟩ := ok_of_spec (array_size_spec w d (by omega))
  refine ⟨r, h, ?_⟩
  rw [hr]
  simp only [Sized, size, hd, hw]

/-- `primitive::Xcdr2Field::array` -/
theorem xcdr2_field_array_refines (l : Slice U8) (k : primitive.Xcdr2Primitive) (d : Slice U32) :
    ∃ r, primitive.Xcdr2Field.impl.array l k d = ok r ∧
      r = ⟨l, k, d, false, none⟩ ∧
      absField r = XCDR2.Field.mk (absLabel l) (absKind k) (d.val.map (·.val)) false none :=
  ok_of_spec (array_spec l k d)

/-- `primitive::Xcdr2Field::scalar` -/
theorem xcdr2_field_scalar_refines (l : Slice U8) (k : primitive.Xcdr2Primitive) :
    ∃ r, primitive.Xcdr2Field.impl.scalar l k = ok r ∧
      r.label = l ∧ r.kind = k ∧ r.dimensions.val = [] ∧
      absField r = XCDR2.Field.mk (absLabel l) (absKind k) [] false none :=
  ok_of_spec (scalar_spec l k)

/-- `core::str::{str}::as_bytes` preserves the UTF-8 octets of a field label when constructing
an `UPProtocol.Wires.XCDR2.Field`. -/
theorem str_as_bytes_refines (s : Str) (k : primitive.Xcdr2Primitive) :
    ∃ r, core.str.Str.impl.as_bytes s = ok r ∧ r = s ∧
      ∃ f, primitive.Xcdr2Field.impl.scalar r k = ok f ∧
        absField f = XCDR2.Field.mk (absLabel s) (absKind k) [] false none := by
  obtain ⟨r, hr, hreq⟩ := ok_of_spec (str_as_bytes_spec s)
  obtain ⟨f, hf, _, _, _, haf⟩ := ok_of_spec (scalar_spec r k)
  exact ⟨r, hr, hreq, f, hf, hreq ▸ haf⟩

/-- `primitive::Xcdr2Field::from` (`From<(&str, Xcdr2Primitive)>`) -/
theorem xcdr2_field_from_str_refines (label : Str) (k : primitive.Xcdr2Primitive) :
    ∃ r, primitive.Xcdr2Field.Insts.CoreConvertFromPairSharedAStrXcdr2Primitive.from (label, k) = ok r ∧
      r.label = label ∧ r.kind = k ∧ r.dimensions.val = [] ∧
      absField r = XCDR2.Field.mk (absLabel label) (absKind k) [] false none :=
  ok_of_spec (from_str_spec label k)

/-- `primitive::Xcdr2Field::size` -/
theorem xcdr2_field_size_refines (f : primitive.Xcdr2Field) :
    ∃ r, primitive.Xcdr2Field.impl.size f = ok r ∧
      r.map (·.val) = if Sized (absField f) then some (size (absField f)) else none :=
  ok_of_spec (size_spec f)

/-- `primitive::Xcdr2Field::admits` -/
theorem xcdr2_field_admits_refines (f : primitive.Xcdr2Field) (bits : Slice U8) :
    ∃ r, primitive.Xcdr2Field.impl.admits f bits = ok r ∧
      r = (decide (Sized (absField f)) && validBits (absField f) (absBytes bits)) :=
  ok_of_spec (admits_spec f bits)

/-- `primitive::Xcdr2Field::placement` -/
theorem xcdr2_field_placement_refines (f : primitive.Xcdr2Field) (c : U64) :
    ∃ r, primitive.Xcdr2Field.impl.placement f c = ok r ∧
      match r with
      | none => ¬ (c.val < 2 ^ 32 ∧ Sized (absField f))
      | some (a, b) => c.val < 2 ^ 32 ∧ Sized (absField f) ∧
          a.val = c.val + gap (8 + c.val) (absField f) ∧ b.val = a.val + size (absField f) :=
  ok_of_spec (placement_spec f c)

/-- `primitive::Xcdr2Encoded::new` -/
theorem xcdr2_encoded_new_refines (n : U64) :
    ∃ r, primitive.Xcdr2Encoded.impl.new n = ok r ∧
      match r with
      | none => 2 ^ 32 ≤ n.val
      | some e => e.delimiter = n ∧ EncodedOK e :=
  ok_of_spec (encoded_new_spec n)

/-- `primitive::Xcdr2Encoded::header` -/
theorem xcdr2_encoded_header_refines (e : primitive.Xcdr2Encoded) :
    ∃ a, primitive.Xcdr2Encoded.impl.header e = ok a ∧
      octets a.val = headerOctets e.delimiter.val ∧
      ∀ body : Bytes, body.length = e.delimiter.val → octets a.val = (frame body).take 8 :=
  ok_of_spec (encoded_header_spec e)

/-- `primitive::Xcdr2Encoded::body_length` -/
theorem xcdr2_encoded_body_length_refines (e : primitive.Xcdr2Encoded) :
    ∃ r, primitive.Xcdr2Encoded.impl.body_length e = ok r ∧ r = e.delimiter :=
  ok_of_spec (encoded_body_length_spec e)

/-- `primitive::Xcdr2Encoded::padding` -/
theorem xcdr2_encoded_padding_refines (e : primitive.Xcdr2Encoded) :
    ∃ r, primitive.Xcdr2Encoded.impl.padding e = ok r ∧ r.val = padding e.delimiter.val :=
  ok_of_spec (encoded_padding_spec e)

/-- `primitive::Xcdr2Encoded::length`: exact, with no wrap-around, under the invariant that
`Xcdr2Encoded::new` establishes. -/
theorem xcdr2_encoded_length_refines (e : primitive.Xcdr2Encoded) (h : EncodedOK e) :
    ∃ r, primitive.Xcdr2Encoded.impl.length e = ok r ∧
      r.val = 8 + e.delimiter.val + padding e.delimiter.val ∧
      ∀ body : Bytes, body.length = e.delimiter.val → r.val = (frame body).length :=
  ok_of_spec (encoded_length_spec e h)

/-! ## `bounds` -/

/-- `bounds::Layout::step` -/
theorem layout_step_refines (fields : Slice primitive.Xcdr2Field) (i : Usize) (c : U64)
    (hin : i.val < fields.val.length) :
    ∃ r, bounds.Layout.Insts.Up_wire_xcdrv2WalkMemberStepSetupError.step ⟨fields⟩ i c = ok r ∧
      match r with
      | .Ok d => c.val < 2 ^ 32 ∧ Sized (absField fields.val[i.val]) ∧
          d.val = c.val + bodyLength (8 + c.val) (absSchema [fields.val[i.val]])
      | .Err e => ¬ (c.val < 2 ^ 32 ∧ Sized (absField fields.val[i.val])) ∧ e = .BodyTooLarge :=
  ok_of_spec (layout_step_spec fields i c hin)

/-- `walk::walk` over `bounds::Layout` -/
theorem walk_layout_refines (fields : Slice primitive.Xcdr2Field) (i n : Usize) (c : U64)
    (hn : n.val ≤ fields.length) :
    ∃ r, walk.walk bounds.Layout.Insts.Up_wire_xcdrv2WalkMemberStepSetupError ⟨fields⟩ i n c = ok r ∧
      if (∀ g ∈ absSchema (span fields.val i.val n.val), Sized g) ∧
          c.val + bodyLength (8 + c.val) (absSchema (span fields.val i.val n.val)) < 2 ^ 32
      then ∃ d, r = .Ok d ∧
        d.val = c.val + bodyLength (8 + c.val) (absSchema (span fields.val i.val n.val))
      else ∀ d, r = .Ok d → 2 ^ 32 ≤ d.val :=
  ok_of_spec (layout_walk_spec fields n hn _ i c rfl)

/-- `bounds::body_length` -/
theorem body_length_refines (fields : Slice primitive.Xcdr2Field) (n : Usize)
    (hn : n.val ≤ fields.length) :
    ∃ r, bounds.body_length fields n = ok r ∧
      r.map (·.val) =
        if (∀ g ∈ absSchema (fields.val.take n.val), Sized g) ∧
            bodyLength 8 (absSchema (fields.val.take n.val)) < 2 ^ 32
        then some (bodyLength 8 (absSchema (fields.val.take n.val))) else none :=
  ok_of_spec (body_length_spec fields n hn)

/-- `bounds::LabelAbsent::step` -/
theorem label_absent_step_refines (fields : Slice primitive.Xcdr2Field) (label : Slice U8)
    (i : Usize) (c : U64) (hin : i.val < fields.val.length) :
    ∃ r, bounds.LabelAbsent.Insts.Up_wire_xcdrv2WalkMemberStepSetupError.step ⟨fields, label⟩ i c = ok r ∧
      r = pass c (fields.val[i.val].label ≠ label) .DuplicateName :=
  ok_of_spec (label_absent_step_spec fields label i c hin)

/-- `walk::walk` over `bounds::LabelAbsent` -/
theorem walk_label_absent_refines (fields : Slice primitive.Xcdr2Field) (label : Slice U8)
    (i : Usize) (c : U64) :
    ∃ r, walk.walk bounds.LabelAbsent.Insts.Up_wire_xcdrv2WalkMemberStepSetupError ⟨fields, label⟩ i (Slice.len fields) c = ok r ∧
      r = pass c (label ∉ (fields.val.drop i.val).map (·.label)) .DuplicateName :=
  ok_of_spec (label_absent_walk_spec fields label c _ i rfl)

/-- `bounds::DistinctNames::step` -/
theorem distinct_names_step_refines (fields : Slice primitive.Xcdr2Field) (i : Usize) (c : U64)
    (hin : i.val < fields.val.length) :
    ∃ r, bounds.DistinctNames.Insts.Up_wire_xcdrv2WalkMemberStepSetupError.step ⟨fields⟩ i c = ok r ∧
      r = pass c (fields.val[i.val].label ∉ (fields.val.drop (i.val + 1)).map (·.label))
        .DuplicateName :=
  ok_of_spec (distinct_names_step_spec fields i c hin)

/-- `walk::walk` over `bounds::DistinctNames` -/
theorem walk_distinct_names_refines (fields : Slice primitive.Xcdr2Field) (i : Usize) (c : U64) :
    ∃ r, walk.walk bounds.DistinctNames.Insts.Up_wire_xcdrv2WalkMemberStepSetupError ⟨fields⟩ i (Slice.len fields) c = ok r ∧
      r = pass c ((fields.val.drop i.val).map (·.label)).Nodup .DuplicateName :=
  ok_of_spec (distinct_names_walk_spec fields c _ i rfl)

/-- `bounds::MemberChecks::step` -/
theorem member_checks_step_refines (fields : Slice primitive.Xcdr2Field) (i : Usize) (c : U64)
    (hin : i.val < fields.val.length) :
    ∃ r, bounds.MemberChecks.Insts.Up_wire_xcdrv2WalkMemberStepSetupError.step ⟨fields⟩ i c = ok r ∧
      r = refusing c (memberRefusal (absSchema [fields.val[i.val]])) :=
  ok_of_spec (member_checks_step_spec fields i c hin)

/-- `walk::walk` over `bounds::MemberChecks` -/
theorem walk_member_checks_refines (fields : Slice primitive.Xcdr2Field) (i : Usize) (c : U64) :
    ∃ r, walk.walk bounds.MemberChecks.Insts.Up_wire_xcdrv2WalkMemberStepSetupError ⟨fields⟩ i (Slice.len fields) c = ok r ∧
      r = refusing c (memberRefusal (absSchema (fields.val.drop i.val))) :=
  ok_of_spec (member_checks_walk_spec fields c _ i rfl)

/-- `bounds::SizeClass::new` -/
theorem size_class_new_refines (limits : bounds.CodecBounds)
    (fields : Slice primitive.Xcdr2Field) :
    ∃ r, bounds.SizeClass.impl.new limits fields = ok r ∧
      match r with
      | .Ok sc => validSchema limits.max_size.val (absSchema fields.val) = true ∧
          setupRefusal limits.max_size.val (absSchema fields.val) = none ∧
          sc.delimiter.val = bodyLength 8 (absSchema fields.val) ∧
          sc.frame_length.val = extent (absSchema fields.val)
      | .Err e => validSchema limits.max_size.val (absSchema fields.val) = false ∧
          setupRefusal limits.max_size.val (absSchema fields.val) = some e :=
  ok_of_spec (size_class_new_spec limits fields)

/-- `bounds::SizeClass::body_length` -/
theorem size_class_body_length_refines (sc : bounds.SizeClass) :
    ∃ r, bounds.SizeClass.impl.body_length sc = ok r ∧ r = sc.delimiter :=
  ok_of_spec (size_class_body_length_spec sc)

/-- `bounds::SizeClass::extent` -/
theorem size_class_extent_refines (sc : bounds.SizeClass) :
    ∃ r, bounds.SizeClass.impl.extent sc = ok r ∧ r = sc.frame_length :=
  ok_of_spec (size_class_extent_spec sc)

/-! ## `codec` -/

/-- `codec::Xcdr2Wire::new` -/
theorem xcdr2_wire_new_refines (limits : bounds.CodecBounds)
    (fields : Slice primitive.Xcdr2Field) :
    ∃ r, codec.Xcdr2Wire.impl.new limits fields = ok r ∧
      match r with
      | .Ok w => w.members = fields ∧ WireOK w limits.max_size.val ∧
          ready (single (absSchema fields.val) limits.max_size.val) = true
      | .Err e => ready (single (absSchema fields.val) limits.max_size.val) = false ∧
          setupRefusal limits.max_size.val (absSchema fields.val) = some e :=
  ok_of_spec (wire_new_spec limits fields)

/-- `codec::Xcdr2Wire::fields` -/
theorem xcdr2_wire_fields_refines (w : codec.Xcdr2Wire) :
    ∃ r, codec.Xcdr2Wire.impl.fields w = ok r ∧ r = w.members :=
  ok_of_spec (wire_fields_spec w)

/-- `codec::Xcdr2Wire::size_class` -/
theorem xcdr2_wire_size_class_refines (w : codec.Xcdr2Wire) (limit : Nat) (hw : WireOK w limit) :
    ∃ r, codec.Xcdr2Wire.impl.size_class w = ok r ∧
      r.delimiter.val = bodyLength 8 (absSchema w.members.val) ∧
        r.frame_length.val = extent (absSchema w.members.val) ∧
        r.frame_length.val = maxInput (single (absSchema w.members.val) limit) :=
  ok_of_spec (wire_size_class_spec w limit hw)

/-- `codec::Xcdr2Wire::encoder` -/
theorem xcdr2_wire_encoder_refines (w : codec.Xcdr2Wire) (limit : Nat) (hw : WireOK w limit) :
    ∃ r, codec.Xcdr2Wire.impl.encoder w = ok r ∧ r.wire = w ∧ WireOK r.wire limit :=
  ok_of_spec (wire_encoder_spec w limit hw)

/-- `codec::Xcdr2Wire::decoder` -/
theorem xcdr2_wire_decoder_refines (w : codec.Xcdr2Wire) (limit : Nat) (hw : WireOK w limit) :
    ∃ r, codec.Xcdr2Wire.impl.decoder w = ok r ∧ r.wire = w ∧ WireOK r.wire limit :=
  ok_of_spec (wire_decoder_spec w limit hw)

/-- `codec::MemberValues::step` -/
theorem member_values_step_refines (fields : Slice primitive.Xcdr2Field)
    (values : Slice (Slice U8)) (i : Usize) (c : U64) (hin : i.val < fields.val.length)
    (hin' : i.val < values.val.length) :
    ∃ r, codec.MemberValues.Insts.Up_wire_xcdrv2WalkMemberStepXcdr2Error.step ⟨fields, values⟩ i c = ok r ∧
      r = if Sized (absField fields.val[i.val]) ∧
          validBits (absField fields.val[i.val]) (absBytes values.val[i.val]) = true
        then .Ok c else .Err (.InvalidValue i) :=
  ok_of_spec (member_values_step_spec fields values i c hin hin')

/-- `walk::walk` over `codec::MemberValues`: it accepts exactly the `wellFormed` values of `Sized`
members and otherwise names the first bad one. -/
theorem walk_member_values_refines (fields : Slice primitive.Xcdr2Field)
    (values : Slice (Slice U8)) (hlen : fields.length = values.length) (i : Usize) (c : U64) :
    ∃ r, walk.walk codec.MemberValues.Insts.Up_wire_xcdrv2WalkMemberStepXcdr2Error ⟨fields, values⟩ i (Slice.len fields) c = ok r ∧
      (match firstInvalid i.val (absSchema (fields.val.drop i.val))
          (absValue (values.val.drop i.val)) with
        | none => r = .Ok c
        | some k => ∃ j : Usize, j.val = k ∧ r = .Err (.InvalidValue j)) ∧
      (r = .Ok c ↔ (∀ f ∈ fields.val.drop i.val, Sized (absField f)) ∧
        wellFormed (absSchema (fields.val.drop i.val)) (absValue (values.val.drop i.val)) = true) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (member_values_walk_spec fields values c hlen _ i rfl)
  refine ⟨r, h, hr, ?_⟩
  rw [← admitsAll_iff, ← firstInvalid_none i.val _ _ (by
    simp only [Slice.length] at hlen; simp [hlen])]
  cases hf : firstInvalid i.val (absSchema (fields.val.drop i.val))
      (absValue (values.val.drop i.val)) with
  | none => rw [hf] at hr; simp [hr]
  | some k => rw [hf] at hr; obtain ⟨j, _, rfl⟩ := hr; simp

/-- `codec::place` -/
theorem place_refines (out : Slice U8) (offset : U64) (src : Slice U8)
    (h : offset.val + src.length ≤ out.length) :
    ∃ r, codec.place out offset src = ok r ∧ r.val = out.val.setSlice! offset.val src.val :=
  ok_of_spec (place_spec out offset src h)

/-- `codec::MemberValues::write` -/
theorem member_write_refines (fields : Slice primitive.Xcdr2Field) (values : Slice (Slice U8))
    (i : Usize) (c : U64) (out : Slice U8) (A B : Bytes) (m : Nat)
    (hin : i.val < fields.val.length) (hin' : i.val < values.val.length)
    (hsz : Sized (absField fields.val[i.val]))
    (hvb : validBits (absField fields.val[i.val]) (absBytes values.val[i.val]) = true)
    (hc : c.val + bodyLength (8 + c.val) (absSchema [fields.val[i.val]]) < 2 ^ 32)
    (hA : A.length = 8 + c.val)
    (hm : bodyLength (8 + c.val) (absSchema [fields.val[i.val]]) ≤ m)
    (hout : octets out.val = A ++ List.replicate m 0 ++ B) :
    ∃ r, codec.MemberValues.Insts.Up_wire_xcdrv2WalkMemberWrite.write ⟨fields, values⟩ i c out =
        ok r ∧
      r.1.val = c.val + bodyLength (8 + c.val) (absSchema [fields.val[i.val]]) ∧
      octets r.2.val = A ++ pack (8 + c.val) (absSchema [fields.val[i.val]])
          (absValue [values.val[i.val]]) ++
        List.replicate (m - bodyLength (8 + c.val) (absSchema [fields.val[i.val]])) 0 ++ B :=
  ok_of_spec (member_write_spec fields values i c out A B m hin hin' hsz hvb hc hA hm hout)

/-- `walk::write_members` over `codec::MemberValues` -/
theorem write_members_refines (fields : Slice primitive.Xcdr2Field) (values : Slice (Slice U8))
    (out : Slice U8) (A B : Bytes) (m : Nat) (hlen : fields.length = values.length)
    (hadm : AdmitsAll fields.val values.val)
    (hc : bodyLength 8 (absSchema fields.val) < 2 ^ 32) (hA : A.length = 8)
    (hm : bodyLength 8 (absSchema fields.val) ≤ m)
    (hout : octets out.val = A ++ List.replicate m 0 ++ B) :
    ∃ r, walk.write_members codec.MemberValues.Insts.Up_wire_xcdrv2WalkMemberWrite
        ⟨fields, values⟩ (Slice.len fields) out = ok r ∧
      octets r.val = A ++ pack 8 (absSchema fields.val) (absValue values.val) ++
        List.replicate (m - bodyLength 8 (absSchema fields.val)) 0 ++ B := by
  have h := ok_of_spec (pack_spec fields values fields.length 0#usize 0#u64 out A B m (by simp)
    hlen (by simpa using hadm) (by simpa using hc) (by simpa using hA) (by simpa using hm) hout)
  simpa using h

/-- `codec::Xcdr2Encoder::encode_into` -/
theorem xcdr2_encoder_encode_into_refines (e : codec.Xcdr2Encoder) (limit : Nat)
    (hw : WireOK e.wire limit) (values : Slice (Slice U8)) (out : Slice U8) :
    ∃ p, codec.Xcdr2Encoder.impl.encode_into e values out = ok p ∧
      match p.1 with
      | .Ok n => ∃ bytes,
          encode limit (absSchema e.wire.members.val) (absValue values.val) = some bytes ∧
          n.val = bytes.length ∧ bytes.length = extent (absSchema e.wire.members.val) ∧
          octets p.2.val = bytes ++ octets (out.val.drop bytes.length)
      | .Err .ValueCount =>
          (absSchema e.wire.members.val).length ≠ (absValue values.val).length ∧
          encode limit (absSchema e.wire.members.val) (absValue values.val) = none ∧ p.2 = out
      | .Err (.InvalidValue k) =>
          (absSchema e.wire.members.val).length = (absValue values.val).length ∧
          firstInvalid 0 (absSchema e.wire.members.val) (absValue values.val) = some k.val ∧
          encode limit (absSchema e.wire.members.val) (absValue values.val) = none ∧ p.2 = out
      | .Err .OutputTooSmall => (∃ bytes, encode limit (absSchema e.wire.members.val)
            (absValue values.val) = some bytes ∧ out.length < bytes.length) ∧ p.2 = out
      | .Err _ => False := by
  obtain ⟨⟨r, o⟩, h, hr⟩ := ok_of_spec (encode_spec e limit hw values out)
  refine ⟨_, h, ?_⟩
  cases r with
  | Ok n => exact hr
  | Err e => cases e <;> exact hr

/-- `codec::octet` -/
theorem octet_refines (frame : Slice U8) (i : Usize) :
    ∃ r, codec.octet frame i = ok r ∧ r.val = (((absBytes frame).drop i.val).headD 0).toNat :=
  ok_of_spec (octet_spec frame i)

/-- `codec::delimiter` -/
theorem delimiter_refines (frame : Slice U8) (h : 8 ≤ frame.length) :
    ∃ r, codec.delimiter frame = ok r ∧ r.val = delimiter (absBytes frame) ∧ r.val < 2 ^ 32 :=
  ok_of_spec (delimiter_spec frame h)

/-- `codec::BodyScan::step` -/
theorem body_scan_step_refines (fields : Slice primitive.Xcdr2Field) (body : Slice U8)
    (i : Usize) (c : U64) (hin : i.val < fields.val.length)
    (hsz : Sized (absField fields.val[i.val]))
    (hc : c.val + bodyLength (8 + c.val) (absSchema [fields.val[i.val]]) < 2 ^ 32)
    (hb : c.val + bodyLength (8 + c.val) (absSchema [fields.val[i.val]]) ≤ body.length) :
    ∃ r, codec.BodyScan.Insts.Up_wire_xcdrv2WalkMemberStepXcdr2Error.step ⟨fields, body⟩ i c = ok r ∧
      match scanRefusal (8 + c.val) (absSchema [fields.val[i.val]]) ((absBytes body).drop c.val) with
      | none => ∃ d, r = .Ok d ∧
          d.val = c.val + bodyLength (8 + c.val) (absSchema [fields.val[i.val]])
      | some e => r = .Err e :=
  ok_of_spec (scan_step_spec fields body i c hin hsz hc hb)

/-- `walk::walk` over `codec::BodyScan` -/
theorem walk_body_scan_refines (fields : Slice primitive.Xcdr2Field) (body : Slice U8)
    (i : Usize) (c : U64) (hsz : ∀ g ∈ absSchema (fields.val.drop i.val), Sized g)
    (hc : c.val + bodyLength (8 + c.val) (absSchema (fields.val.drop i.val)) < 2 ^ 32)
    (hb : c.val + bodyLength (8 + c.val) (absSchema (fields.val.drop i.val)) ≤ body.length) :
    ∃ r, walk.walk codec.BodyScan.Insts.Up_wire_xcdrv2WalkMemberStepXcdr2Error ⟨fields, body⟩ i (Slice.len fields) c = ok r ∧
      match scanRefusal (8 + c.val) (absSchema (fields.val.drop i.val)) ((absBytes body).drop c.val) with
      | none => ∃ d, r = .Ok d
      | some e => r = .Err e :=
  ok_of_spec (scan_walk_spec fields body _ i c rfl hsz hc hb)

/-- `codec::Xcdr2Decoder::decode` -/
theorem xcdr2_decoder_decode_refines (d : codec.Xcdr2Decoder) (limit : Nat)
    (hw : WireOK d.wire limit) (frame : Slice U8) :
    ∃ r, codec.Xcdr2Decoder.impl.decode d frame = ok r ∧
      match r with
      | .Ok body => decodeRefusal (absSchema d.wire.members.val) (absBytes frame) = none ∧
          canonicalOptions (absBytes frame) ∧ zeroTrailer (absBytes frame) = true ∧
          body.wire = d.wire ∧ BodyOK body limit ∧
          absBytes body.octets = bodyBytes (absBytes frame) ∧
          decode (single (absSchema d.wire.members.val) limit) (absBytes frame) =
            some (memberViews body)
      | .Err e => decodeRefusal (absSchema d.wire.members.val) (absBytes frame) = some e ∧
          (canonicalOptions (absBytes frame) → zeroTrailer (absBytes frame) = true →
            zeroGaps 8 (absSchema d.wire.members.val) (bodyBytes (absBytes frame)) = true →
            decode (single (absSchema d.wire.members.val) limit) (absBytes frame) = none) :=
  ok_of_spec (decode_spec d limit hw frame)

/-- `codec::DecodedBody::as_bytes` -/
theorem decoded_body_as_bytes_refines (b : codec.DecodedBody) (limit : Nat) (hb : BodyOK b limit) :
    ∃ r, codec.DecodedBody.impl.as_bytes b = ok r ∧ r = b.octets ∧
      r.length = bodyLength 8 (absSchema b.wire.members.val) ∧
      scan 8 (absSchema b.wire.members.val) (absBytes r) = true ∧
      zeroGaps 8 (absSchema b.wire.members.val) (absBytes r) = true :=
  ⟨b.octets, by simp [codec.DecodedBody.impl.as_bytes], rfl, hb.2.1, hb.2.2.1, hb.2.2.2⟩

/-- `codec::DecodedBody::member` -/
theorem decoded_body_member_refines (b : codec.DecodedBody) (limit : Nat) (hb : BodyOK b limit)
    (index : Usize) :
    ∃ r, codec.DecodedBody.impl.member b index = ok r ∧
      r.map absBytes = (extract 8 (absSchema b.wire.members.val).length
        (absSchema b.wire.members.val) (absBytes b.octets))[index.val]? :=
  ok_of_spec (member_spec b limit hb index)

/-- `codec::DecodedBody::members` -/
theorem decoded_body_members_refines (b : codec.DecodedBody) (limit : Nat) (hb : BodyOK b limit) :
    ∃ r, codec.DecodedBody.impl.members b = ok r ∧ r.body = b ∧ r.index.val = 0 ∧
      ViewsOK r limit ∧
      r.cursor.val = bodyLength 8 ((absSchema b.wire.members.val).take r.index.val) := by
  obtain ⟨r, h, h1, h2, h3⟩ := ok_of_spec (members_spec b limit hb)
  exact ⟨r, h, h1, h2, h3, by rw [h3.2.2, h1]; rfl⟩

/-- `codec::MemberViews::remaining` -/
theorem member_views_remaining_refines (v : codec.MemberViews) :
    ∃ r, codec.MemberViews.impl.remaining v = ok r ∧
      r.val = v.body.wire.members.length - v.index.val :=
  ok_of_spec (remaining_spec v)

/-- `codec::MemberViews::next_member` -/
theorem member_views_next_member_refines (v : codec.MemberViews) (limit : Nat)
    (hv : ViewsOK v limit) :
    ∃ p, codec.MemberViews.impl.next_member v = ok p ∧
      p.1.map absBytes = (extract 8 (absSchema v.body.wire.members.val).length
        (absSchema v.body.wire.members.val) (absBytes v.body.octets))[v.index.val]? ∧
      p.2.body = v.body ∧ p.2.index.val = min (v.index.val + 1) v.body.wire.members.length ∧
      ViewsOK p.2 limit :=
  ok_of_spec (next_member_spec v limit hv)

/-! ## `scalar` -/

/-- `scalar::EncodedScalar::as_bytes` -/
theorem encoded_scalar_as_bytes_refines (e : scalar.EncodedScalar) (h : ScalarOK e) :
    ∃ r, scalar.EncodedScalar.impl.as_bytes e = ok r ∧ absBytes r = element e ∧
      r.length = e.width.val :=
  ok_of_spec (as_bytes_spec e h)

/-- `scalar::Xcdr2Primitive::encode_scalar` -/
theorem xcdr2_primitive_encode_scalar_refines (k : primitive.Xcdr2Primitive) (n : U64) :
    ∃ r, scalar.Xcdr2Primitive.impl.encode_scalar k n = ok r ∧
      match r with
      | .Ok e => Legal (absKind k) n.val ∧ ScalarOK e ∧ e.width.val = width (absKind k) ∧
          element e = writeLE (width (absKind k)) n.val
      | .Err e => ¬ Legal (absKind k) n.val ∧ e = .OutOfRange :=
  ok_of_spec (encode_scalar_spec k n)

/-- `scalar::Xcdr2Primitive::decode_scalar` -/
theorem xcdr2_primitive_decode_scalar_refines (k : primitive.Xcdr2Primitive) (s : Slice U8) :
    ∃ r, scalar.Xcdr2Primitive.impl.decode_scalar k s = ok r ∧
      match r with
      | .Ok v => s.length = width (absKind k) ∧ Legal (absKind k) (readLE (absBytes s)) ∧
          v.val = readLE (absBytes s)
      | .Err .LengthMismatch => s.length ≠ width (absKind k)
      | .Err .OutOfRange => s.length = width (absKind k) ∧
          ¬ Legal (absKind k) (readLE (absBytes s))
      | .Err .KindMismatch => False := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (decode_scalar_spec k s)
  refine ⟨r, h, ?_⟩
  cases r with
  | Ok v => exact hr
  | Err e => cases e <;> exact hr

/-- End-to-end scalar round-trip across all eleven primitive kinds: for any legal bit pattern `n`,
composing the extracted `encode_scalar`, `as_bytes` and `decode_scalar` via `readLE_writeLE`
returns the exact original bits `n`, with wire octets `writeLE (width (absKind k)) n.val`. -/
theorem xcdr2_primitive_scalar_roundtrip (k : primitive.Xcdr2Primitive) (n : U64)
    (hl : Legal (absKind k) n.val) :
    ∃ e s,
      scalar.Xcdr2Primitive.impl.encode_scalar k n = ok (.Ok e) ∧
      scalar.EncodedScalar.impl.as_bytes e = ok s ∧
      scalar.Xcdr2Primitive.impl.decode_scalar k s = ok (.Ok n) ∧
      s.length = width (absKind k) ∧
      absBytes s = writeLE (width (absKind k)) n.val ∧
      readLE (absBytes s) = n.val := by
  obtain ⟨r_enc, h_enc, hr_enc⟩ := xcdr2_primitive_encode_scalar_refines k n
  cases r_enc with
  | Err err => exact absurd hl hr_enc.1
  | Ok e =>
    obtain ⟨_, h_ok, h_wd, h_el⟩ := hr_enc
    obtain ⟨s, h_bytes, h_abs, h_len⟩ := encoded_scalar_as_bytes_refines e h_ok
    have h_s_len : s.length = width (absKind k) := by rw [h_len, h_wd]
    have h_s_bytes : absBytes s = writeLE (width (absKind k)) n.val := by rw [h_abs, h_el]
    have h_read : readLE (absBytes s) = n.val := by
      rw [h_s_bytes]
      exact readLE_writeLE (width (absKind k)) n.val hl.1
    obtain ⟨r_dec, h_dec, hr_dec⟩ := xcdr2_primitive_decode_scalar_refines k s
    cases r_dec with
    | Err err =>
      cases err with
      | LengthMismatch => exact absurd h_s_len hr_dec
      | OutOfRange => exact absurd (h_read ▸ hl) hr_dec.2
      | KindMismatch => exact hr_dec.elim
    | Ok v =>
      have hv : v = n := UScalar.eq_of_val_eq (by rw [hr_dec.2.2, h_read])
      subst hv
      exact ⟨e, s, h_enc, h_bytes, h_dec, h_s_len, h_s_bytes, h_read⟩

/-- Monadic pipeline form of `xcdr2_primitive_scalar_roundtrip`: chaining the extracted
`encode_scalar`, `as_bytes` and `decode_scalar` on any legal bit pattern returns `ok (.Ok n)`. -/
theorem xcdr2_primitive_scalar_roundtrip_bind (k : primitive.Xcdr2Primitive) (n : U64)
    (hl : Legal (absKind k) n.val) :
    (do
      let enc ← scalar.Xcdr2Primitive.impl.encode_scalar k n
      match enc with
      | core.result.Result.Ok e =>
        let s ← scalar.EncodedScalar.impl.as_bytes e
        scalar.Xcdr2Primitive.impl.decode_scalar k s
      | core.result.Result.Err err => ok (core.result.Result.Err err)) =
      ok (core.result.Result.Ok n) ∧
    readLE (writeLE (width (absKind k)) n.val) = n.val := by
  obtain ⟨e, s, h_enc, h_bytes, h_dec, _, h_s_bytes, h_read⟩ :=
    xcdr2_primitive_scalar_roundtrip k n hl
  exact ⟨by simp only [h_enc, bind_ok, h_bytes, h_dec], h_s_bytes ▸ h_read⟩

/-- `scalar::Xcdr2Primitive::is_signed` -/
theorem xcdr2_primitive_is_signed_refines (k : primitive.Xcdr2Primitive) :
    ∃ r, scalar.Xcdr2Primitive.impl.is_signed k = ok r ∧
      (r = true ↔ absKind k ∈ [Primitive.i8, .i16, .i32, .i64]) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (is_signed_spec k)
  refine ⟨r, h, ?_⟩
  subst hr
  cases k <;> simp [absKind, Signed]

/-- `scalar::Xcdr2Primitive::is_unsigned` -/
theorem xcdr2_primitive_is_unsigned_refines (k : primitive.Xcdr2Primitive) :
    ∃ r, scalar.Xcdr2Primitive.impl.is_unsigned k = ok r ∧
      (r = true ↔ absKind k ∈ [Primitive.u8, .u16, .u32, .u64]) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (is_unsigned_spec k)
  refine ⟨r, h, ?_⟩
  subst hr
  cases k <;> simp [absKind, Unsigned]

/-- `scalar::Xcdr2Primitive::encode_signed` -/
theorem xcdr2_primitive_encode_signed_refines (k : primitive.Xcdr2Primitive) (v : I64) :
    ∃ r, scalar.Xcdr2Primitive.impl.encode_signed k v = ok r ∧
      match r with
      | .Ok e => Signed (absKind k) = true ∧ ScalarOK e ∧ e.width.val = width (absKind k) ∧
          ∃ x : Scalar (absKind k), signed x = v.val ∧
            element e = writeLE (width (absKind k)) x.bits.toNat
      | .Err .KindMismatch => Signed (absKind k) = false
      | .Err .OutOfRange => Signed (absKind k) = true ∧
          ¬ ∃ x : Scalar (absKind k), signed x = v.val
      | .Err .LengthMismatch => False := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (encode_signed_spec k v)
  refine ⟨r, h, ?_⟩
  cases r with
  | Ok e => exact hr
  | Err e => cases e <;> exact hr

/-- `scalar::Xcdr2Primitive::decode_signed` -/
theorem xcdr2_primitive_decode_signed_refines (k : primitive.Xcdr2Primitive) (s : Slice U8) :
    ∃ r, scalar.Xcdr2Primitive.impl.decode_signed k s = ok r ∧
      match r with
      | .Ok v => Signed (absKind k) = true ∧ s.length = width (absKind k) ∧
          ∃ x : Scalar (absKind k), x.bits.toNat = readLE (absBytes s) ∧ v.val = signed x
      | .Err .KindMismatch => Signed (absKind k) = false
      | .Err .LengthMismatch => Signed (absKind k) = true ∧ s.length ≠ width (absKind k)
      | .Err .OutOfRange => False := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (decode_signed_spec k s)
  refine ⟨r, h, ?_⟩
  cases r with
  | Ok e => exact hr
  | Err e => cases e <;> exact hr

/-- `scalar::Xcdr2Primitive::encode_unsigned` -/
theorem xcdr2_primitive_encode_unsigned_refines (k : primitive.Xcdr2Primitive) (n : U64) :
    ∃ r, scalar.Xcdr2Primitive.impl.encode_unsigned k n = ok r ∧
      match r with
      | .Ok e => Unsigned (absKind k) = true ∧ ScalarOK e ∧ e.width.val = width (absKind k) ∧
          ∃ x : Scalar (absKind k), x.bits.toNat = n.val ∧
            element e = writeLE (width (absKind k)) n.val
      | .Err .KindMismatch => Unsigned (absKind k) = false
      | .Err .OutOfRange => Unsigned (absKind k) = true ∧
          ¬ ∃ x : Scalar (absKind k), x.bits.toNat = n.val
      | .Err .LengthMismatch => False := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (encode_unsigned_spec k n)
  refine ⟨r, h, ?_⟩
  cases r with
  | Ok e => exact hr
  | Err e => cases e <;> exact hr

/-- `scalar::Xcdr2Primitive::decode_unsigned` -/
theorem xcdr2_primitive_decode_unsigned_refines (k : primitive.Xcdr2Primitive) (s : Slice U8) :
    ∃ r, scalar.Xcdr2Primitive.impl.decode_unsigned k s = ok r ∧
      match r with
      | .Ok v => Unsigned (absKind k) = true ∧ s.length = width (absKind k) ∧
          ∃ x : Scalar (absKind k), x.bits.toNat = readLE (absBytes s) ∧ v.val = x.bits.toNat
      | .Err .KindMismatch => Unsigned (absKind k) = false
      | .Err .LengthMismatch => Unsigned (absKind k) = true ∧ s.length ≠ width (absKind k)
      | .Err .OutOfRange => False := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (decode_unsigned_spec k s)
  refine ⟨r, h, ?_⟩
  cases r with
  | Ok e => exact hr
  | Err e => cases e <;> exact hr

/-! ## Derived `PartialEq` implementations: `eq` is value identity -/

/-- `core::slice::cmp::PartialEq<[u8]>` -/
theorem slice_u8_eq_refines (a b : Slice U8) :
    ∃ r, (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8).eq a b = ok r ∧
      (r = true ↔ a = b) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (label_eq_spec a b)
  exact ⟨r, h, by subst hr; simp⟩

/-- `primitive::Xcdr2Primitive::eq` -/
theorem xcdr2_primitive_eq_refines (a b : primitive.Xcdr2Primitive) :
    ∃ r, (primitive.Xcdr2Primitive.Insts.CoreCmpPartialEqXcdr2Primitive).eq a b = ok r ∧
      primitive.Xcdr2Primitive.Insts.CoreCmpPartialEqXcdr2Primitive.eq a b = ok r ∧
      (r = true ↔ a = b) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (xcdr2_primitive_eq_spec a b)
  exact ⟨r, h, h, hr⟩

/-- `primitive::Xcdr2Encoded::eq` -/
theorem xcdr2_encoded_eq_refines (a b : primitive.Xcdr2Encoded) :
    ∃ r, (primitive.Xcdr2Encoded.Insts.CoreCmpPartialEqXcdr2Encoded).eq a b = ok r ∧
      primitive.Xcdr2Encoded.Insts.CoreCmpPartialEqXcdr2Encoded.eq a b = ok r ∧
      (r = true ↔ a = b) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (xcdr2_encoded_eq_spec a b)
  exact ⟨r, h, h, hr⟩

/-- `bounds::CodecBounds::eq` -/
theorem codec_bounds_eq_refines (a b : bounds.CodecBounds) :
    ∃ r, (bounds.CodecBounds.Insts.CoreCmpPartialEqCodecBounds).eq a b = ok r ∧
      bounds.CodecBounds.Insts.CoreCmpPartialEqCodecBounds.eq a b = ok r ∧
      (r = true ↔ a = b) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (codec_bounds_eq_spec a b)
  exact ⟨r, h, h, hr⟩

/-- `bounds::SizeClass::eq` -/
theorem size_class_eq_refines (a b : bounds.SizeClass) :
    ∃ r, (bounds.SizeClass.Insts.CoreCmpPartialEqSizeClass).eq a b = ok r ∧
      bounds.SizeClass.Insts.CoreCmpPartialEqSizeClass.eq a b = ok r ∧
      (r = true ↔ a = b) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (size_class_eq_spec a b)
  exact ⟨r, h, h, hr⟩

/-- `bounds::SetupError::eq` -/
theorem setup_error_eq_refines (a b : bounds.SetupError) :
    ∃ r, (bounds.SetupError.Insts.CoreCmpPartialEqSetupError).eq a b = ok r ∧
      bounds.SetupError.Insts.CoreCmpPartialEqSetupError.eq a b = ok r ∧
      (r = true ↔ a = b) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (setup_error_eq_spec a b)
  exact ⟨r, h, h, hr⟩

/-- `codec::Xcdr2Error::eq` -/
theorem xcdr2_error_eq_refines (a b : codec.Xcdr2Error) :
    ∃ r, (codec.Xcdr2Error.Insts.CoreCmpPartialEqXcdr2Error).eq a b = ok r ∧
      codec.Xcdr2Error.Insts.CoreCmpPartialEqXcdr2Error.eq a b = ok r ∧
      (r = true ↔ a = b) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (xcdr2_error_eq_spec a b)
  exact ⟨r, h, h, hr⟩

/-- `scalar::ScalarError::eq` -/
theorem scalar_error_eq_refines (a b : scalar.ScalarError) :
    ∃ r, (scalar.ScalarError.Insts.CoreCmpPartialEqScalarError).eq a b = ok r ∧
      scalar.ScalarError.Insts.CoreCmpPartialEqScalarError.eq a b = ok r ∧
      (r = true ↔ a = b) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (scalar_error_eq_spec a b)
  exact ⟨r, h, h, hr⟩

/-! ## Derived `Clone` implementations -/

/-- `bounds::CodecBounds::clone` -/
theorem codec_bounds_clone_refines (x : bounds.CodecBounds) :
    ∃ r, bounds.CodecBounds.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ok_of_spec (codec_bounds_clone_spec x)

/-- `bounds::SizeClass::clone` -/
theorem size_class_clone_refines (x : bounds.SizeClass) :
    ∃ r, bounds.SizeClass.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ok_of_spec (size_class_clone_spec x)

/-- `bounds::SetupError::clone` -/
theorem setup_error_clone_refines (x : bounds.SetupError) :
    ∃ r, bounds.SetupError.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ok_of_spec (setup_error_clone_spec x)

/-- `codec::Xcdr2Error::clone` -/
theorem xcdr2_error_clone_refines (x : codec.Xcdr2Error) :
    ∃ r, codec.Xcdr2Error.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ok_of_spec (xcdr2_error_clone_spec x)

/-- `codec::Xcdr2Wire::clone` -/
theorem xcdr2_wire_clone_refines (x : codec.Xcdr2Wire) :
    ∃ r, codec.Xcdr2Wire.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ok_of_spec (xcdr2_wire_clone_spec x)

/-- `codec::Xcdr2Encoder::clone` -/
theorem xcdr2_encoder_clone_refines (x : codec.Xcdr2Encoder) :
    ∃ r, codec.Xcdr2Encoder.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ok_of_spec (xcdr2_encoder_clone_spec x)

/-- `codec::Xcdr2Decoder::clone` -/
theorem xcdr2_decoder_clone_refines (x : codec.Xcdr2Decoder) :
    ∃ r, codec.Xcdr2Decoder.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ok_of_spec (xcdr2_decoder_clone_spec x)

/-- `primitive::Xcdr2Primitive::clone` -/
theorem xcdr2_primitive_clone_refines (x : primitive.Xcdr2Primitive) :
    ∃ r, primitive.Xcdr2Primitive.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ok_of_spec (xcdr2_primitive_clone_spec x)

/-- `primitive::Xcdr2Field::clone` -/
theorem xcdr2_field_clone_refines (x : primitive.Xcdr2Field) :
    ∃ r, primitive.Xcdr2Field.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ok_of_spec (xcdr2_field_clone_spec x)

/-- `primitive::Xcdr2Encoded::clone` -/
theorem xcdr2_encoded_clone_refines (x : primitive.Xcdr2Encoded) :
    ∃ r, primitive.Xcdr2Encoded.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ok_of_spec (xcdr2_encoded_clone_spec x)

/-- `codec::DecodedBody::clone` -/
theorem decoded_body_clone_refines (x : codec.DecodedBody) :
    ∃ r, codec.DecodedBody.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ok_of_spec (decoded_body_clone_spec x)

/-- `scalar::ScalarError::clone` -/
theorem scalar_error_clone_refines (x : scalar.ScalarError) :
    ∃ r, scalar.ScalarError.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ok_of_spec (scalar_error_clone_spec x)

/-- `scalar::EncodedScalar::clone` -/
theorem encoded_scalar_clone_refines (x : scalar.EncodedScalar) :
    ∃ r, scalar.EncodedScalar.Insts.CoreCloneClone.clone x = ok r ∧ r = x :=
  ok_of_spec (encoded_scalar_clone_spec x)

/-! ## `up_core::WireCodec` adapter (`Xcdr2BodyBuf`, `Xcdr2Codec`) -/

/-- `up_core::status::UCode::to_i32` -/
theorem up_core_ucode_to_i32_refines (c : up_core.status.UCode) :
    ∃ r, up_core.status.UCode.impl.to_i32 c = ok r ∧ r.val = ((absUCode c).toNat : Int) :=
  ok_of_spec (up_core_ucode_to_i32_spec c)

/-- `up_core::status::UStatusCode::from_code` -/
theorem up_core_ustatus_from_code_refines (c : up_core.status.UCode) :
    ∃ r, up_core.status.UStatusCode.impl.from_code c = ok r ∧
      r.raw.val = ((absUCode c).toNat : Int) :=
  ok_of_spec (up_core_ustatus_from_code_spec c)

/-- `codec::Xcdr2Error::to_status_code` -/
theorem xcdr2_error_to_status_code_refines (e : codec.Xcdr2Error) :
    ∃ r, codec.Xcdr2Error.impl.to_status_code e = ok r ∧
      r.raw.val = ((absErrorFailure e).status.toNat : Int) ∧ r.raw ≠ 0#i32 :=
  ok_of_spec (xcdr2_error_to_status_code_spec e)

/-- `codec::Xcdr2BodyBuf::new` -/
theorem xcdr2_body_buf_new_refines (MAX_BODY : Usize) :
    ∃ r, codec.Xcdr2BodyBuf.impl.new MAX_BODY = ok r ∧
      r.len.val = 0 ∧ octets r.bytes.val = List.replicate MAX_BODY.val 0 ∧
      activeBytes r = [] ∧ BodyBufOK r :=
  ok_of_spec (body_buf_new_spec MAX_BODY)

/-- `codec::Xcdr2BodyBuf::default` -/
theorem xcdr2_body_buf_default_refines (MAX_BODY : Usize) :
    ∃ r, codec.Xcdr2BodyBuf.Insts.CoreDefaultDefault.default MAX_BODY = ok r ∧
      r.len.val = 0 ∧ octets r.bytes.val = List.replicate MAX_BODY.val 0 ∧
      activeBytes r = [] ∧ BodyBufOK r :=
  ok_of_spec (body_buf_default_spec MAX_BODY)

/-- `codec::Xcdr2BodyBuf::len` -/
theorem xcdr2_body_buf_len_refines {MAX_BODY : Usize} (b : codec.Xcdr2BodyBuf MAX_BODY) :
    ∃ r, codec.Xcdr2BodyBuf.impl.len b = ok r ∧ r = b.len :=
  ok_of_spec (body_buf_len_spec b)

/-- `codec::Xcdr2BodyBuf::is_empty` -/
theorem xcdr2_body_buf_is_empty_refines {MAX_BODY : Usize} (b : codec.Xcdr2BodyBuf MAX_BODY) :
    ∃ r, codec.Xcdr2BodyBuf.impl.is_empty b = ok r ∧ (r = true ↔ b.len.val = 0) :=
  ok_of_spec (body_buf_is_empty_spec b)

/-- `codec::Xcdr2BodyBuf::as_bytes` -/
theorem xcdr2_body_buf_as_bytes_refines {MAX_BODY : Usize} (b : codec.Xcdr2BodyBuf MAX_BODY)
    (hb : BodyBufOK b) :
    ∃ r, codec.Xcdr2BodyBuf.impl.as_bytes b = ok r ∧
      absBytes r = activeBytes b ∧ r.length = b.len.val :=
  ok_of_spec (body_buf_as_bytes_spec b hb)

/-- `codec::Xcdr2BodyBuf::clear` -/
theorem xcdr2_body_buf_clear_refines {MAX_BODY : Usize} (b : codec.Xcdr2BodyBuf MAX_BODY) :
    ∃ r, codec.Xcdr2BodyBuf.impl.clear b = ok r ∧
      r.len.val = 0 ∧ octets r.bytes.val = List.replicate MAX_BODY.val 0 ∧
      activeBytes r = [] ∧ BodyBufOK r :=
  ok_of_spec (body_buf_clear_spec b)

/-- `codec::Xcdr2BodyBuf::clone` -/
theorem xcdr2_body_buf_clone_refines {MAX_BODY : Usize} (b : codec.Xcdr2BodyBuf MAX_BODY) :
    ∃ r, codec.Xcdr2BodyBuf.Insts.CoreCloneClone.clone b = ok r ∧ r = b :=
  ok_of_spec (body_buf_clone_spec b)

/-- `codec::Xcdr2BodyBuf::eq` -/
theorem xcdr2_body_buf_eq_refines {MAX_BODY : Usize} (a b : codec.Xcdr2BodyBuf MAX_BODY)
    (ha : BodyBufOK a) (hb : BodyBufOK b) :
    ∃ r, (codec.Xcdr2BodyBuf.Insts.CoreCmpPartialEqXcdr2BodyBuf MAX_BODY).eq a b = ok r ∧
      codec.Xcdr2BodyBuf.Insts.CoreCmpPartialEqXcdr2BodyBuf.eq a b = ok r ∧
      (r = true ↔ a.len = b.len ∧ activeBytes a = activeBytes b) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (body_buf_eq_spec a b ha hb)
  exact ⟨r, h, h, hr⟩

/-- `codec::BodyPack::write` -/
theorem body_pack_write_refines (fields : Slice primitive.Xcdr2Field) (values : Slice (Slice U8))
    (i : Usize) (c : U64) (out : Slice U8) (A B : Bytes) (m : Nat)
    (hin : i.val < fields.val.length) (hin' : i.val < values.val.length)
    (hsz : Sized (absField fields.val[i.val]))
    (hvb : validBits (absField fields.val[i.val]) (absBytes values.val[i.val]) = true)
    (hc : c.val + bodyLength (8 + c.val) (absSchema [fields.val[i.val]]) < 2 ^ 32)
    (hA : A.length = c.val)
    (hm : bodyLength (8 + c.val) (absSchema [fields.val[i.val]]) ≤ m)
    (hout : octets out.val = A ++ List.replicate m 0 ++ B) :
    ∃ r, codec.BodyPack.Insts.Up_wire_xcdrv2WalkMemberWrite.write ⟨fields, values⟩ i c out =
        ok r ∧
      r.1.val = c.val + bodyLength (8 + c.val) (absSchema [fields.val[i.val]]) ∧
      octets r.2.val = A ++ pack (8 + c.val) (absSchema [fields.val[i.val]])
          (absValue [values.val[i.val]]) ++
        List.replicate (m - bodyLength (8 + c.val) (absSchema [fields.val[i.val]])) 0 ++ B :=
  ok_of_spec (body_pack_write_spec fields values i c out A B m hin hin' hsz hvb hc hA hm hout)

/-- `walk::write_members` over `codec::BodyPack` -/
theorem write_members_body_pack_refines (fields : Slice primitive.Xcdr2Field)
    (values : Slice (Slice U8)) (out : Slice U8) (B : Bytes) (m : Nat)
    (hlen : fields.length = values.length) (hadm : AdmitsAll fields.val values.val)
    (hc : bodyLength 8 (absSchema fields.val) < 2 ^ 32)
    (hm : bodyLength 8 (absSchema fields.val) ≤ m)
    (hout : octets out.val = List.replicate m 0 ++ B) :
    ∃ r, walk.write_members codec.BodyPack.Insts.Up_wire_xcdrv2WalkMemberWrite
        ⟨fields, values⟩ (Slice.len fields) out = ok r ∧
      octets r.val = pack 8 (absSchema fields.val) (absValue values.val) ++
        List.replicate (m - bodyLength 8 (absSchema fields.val)) 0 ++ B := by
  have h := ok_of_spec (body_pack_members_spec fields values fields.length 0#usize 0#u64 out [] B m
    (by simp) hlen (by simpa using hadm) (by simpa using hc) rfl (by simpa using hm)
    (by simpa using hout))
  simpa using h

/-- `codec::Xcdr2Codec::new` -/
theorem xcdr2_codec_new_refines (MAX_BODY : Usize) (wire : codec.Xcdr2Wire)
    (format : up_core.frame.WireFormatId) (limit : Nat) (hw : WireOK wire limit) :
    ∃ r, codec.Xcdr2Codec.impl.new MAX_BODY wire format = ok r ∧
      match r with
      | .Ok c => c.wire = wire ∧ c.format = format ∧ CodecOK c limit ∧
          Rpc.isPrivateId format.val = true ∧
          bodyLength 8 (absSchema wire.members.val) ≤ MAX_BODY.val
      | .Err code => code.raw ≠ 0#i32 ∧
          if Rpc.isPrivateId format.val = false then
            code.raw.val = (UCode.invalidArgument.toNat : Int)
          else
            MAX_BODY.val < bodyLength 8 (absSchema wire.members.val) ∧
            code.raw.val = (UCode.outOfRange.toNat : Int) :=
  ok_of_spec (xcdr2_codec_new_spec MAX_BODY wire format limit hw)

/-- `codec::Xcdr2Codec::wire` -/
theorem xcdr2_codec_wire_refines {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY) :
    ∃ r, codec.Xcdr2Codec.impl.wire c = ok r ∧ r = c.wire :=
  ok_of_spec (xcdr2_codec_wire_spec c)

/-- `codec::Xcdr2Codec::format` -/
theorem xcdr2_codec_format_refines {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY) :
    ∃ r, codec.Xcdr2Codec.impl.format c = ok r ∧ r = c.format :=
  ok_of_spec (xcdr2_codec_format_spec c)

/-- `codec::Xcdr2Codec::clone` -/
theorem xcdr2_codec_clone_refines {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY) :
    ∃ r, codec.Xcdr2Codec.Insts.CoreCloneClone.clone c = ok r ∧ r = c :=
  ok_of_spec (xcdr2_codec_clone_spec c)

/-- `codec::Xcdr2Codec::pack` -/
theorem xcdr2_codec_pack_refines {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY)
    (limit : Nat) (hc : CodecOK c limit) (values : Slice (Slice U8))
    (out : codec.Xcdr2BodyBuf MAX_BODY) :
    ∃ p, codec.Xcdr2Codec.impl.pack c values out = ok p ∧
      match p.1 with
      | .Ok () =>
          wellFormed (absSchema c.wire.members.val) (absValue values.val) = true ∧
          BodyBufOK p.2 ∧
          p.2.len.val = bodyLength 8 (absSchema c.wire.members.val) ∧
          activeBytes p.2 = pack 8 (absSchema c.wire.members.val) (absValue values.val) ∧
          octets p.2.bytes.val = pack 8 (absSchema c.wire.members.val) (absValue values.val) ++
            List.replicate (MAX_BODY.val - bodyLength 8 (absSchema c.wire.members.val)) 0
      | .Err .ValueCount =>
          (absSchema c.wire.members.val).length ≠ (absValue values.val).length ∧ p.2 = out
      | .Err (.InvalidValue k) =>
          (absSchema c.wire.members.val).length = (absValue values.val).length ∧
          firstInvalid 0 (absSchema c.wire.members.val) (absValue values.val) = some k.val ∧ p.2 = out
      | .Err _ => False :=
  ok_of_spec (xcdr2_codec_pack_spec c limit hc values out)

/-- `codec::Xcdr2Codec::view` -/
theorem xcdr2_codec_view_refines {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY)
    (limit : Nat) (hc : CodecOK c limit) (body : codec.Xcdr2BodyBuf MAX_BODY) :
    ∃ r, codec.Xcdr2Codec.impl.view c body = ok r ∧
      match r with
      | .Ok db =>
          BodyBufOK body ∧
          body.len.val = bodyLength 8 (absSchema c.wire.members.val) ∧
          db.wire = c.wire ∧ BodyOK db limit ∧
          absBytes db.octets = activeBytes body ∧
          scanRefusal 8 (absSchema c.wire.members.val) (activeBytes body) = none
      | .Err .LengthMismatch =>
          body.len.val ≠ bodyLength 8 (absSchema c.wire.members.val) ∨ MAX_BODY.val < body.len.val
      | .Err e =>
          BodyBufOK body ∧
          body.len.val = bodyLength 8 (absSchema c.wire.members.val) ∧
          scanRefusal 8 (absSchema c.wire.members.val) (activeBytes body) = some e :=
  ok_of_spec (xcdr2_codec_view_spec c limit hc body)

/-- `up_core::WireCodec::wire_format` for `Xcdr2Codec` -/
theorem wire_codec_wire_format_refines {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY)
    (limit : Nat) (hc : CodecOK c limit) :
    ∃ r, (codec.Xcdr2Codec.Insts.Up_coreWireWireCodecXcdr2BodyBuf MAX_BODY).wire_format c = ok r ∧
      codec.Xcdr2Codec.Insts.Up_coreWireWireCodecXcdr2BodyBuf.wire_format c = ok r ∧
      r = c.format ∧ Rpc.isPrivateId r.val = true := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (wire_codec_wire_format_spec c limit hc)
  exact ⟨r, h, h, hr⟩

/-- `up_core::WireCodec::encode` for `Xcdr2Codec` -/
theorem wire_codec_encode_refines {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY)
    (limit : Nat) (hc : CodecOK c limit) (msg : codec.Xcdr2BodyBuf MAX_BODY) (out : Slice U8) :
    ∃ p, (codec.Xcdr2Codec.Insts.Up_coreWireWireCodecXcdr2BodyBuf MAX_BODY).encode c msg out = ok p ∧
      codec.Xcdr2Codec.Insts.Up_coreWireWireCodecXcdr2BodyBuf.encode c msg out = ok p ∧
      p.2.length = out.length ∧
      match p.1 with
      | .Ok n =>
          BodyBufOK msg ∧
          msg.len.val = bodyLength 8 (absSchema c.wire.members.val) ∧
          scanRefusal 8 (absSchema c.wire.members.val) (activeBytes msg) = none ∧
          n.val = extent (absSchema c.wire.members.val) ∧
          n.val = (frame (activeBytes msg)).length ∧
          octets p.2.val = frame (activeBytes msg) ++ octets (out.val.drop n.val)
      | .Err code =>
          code.raw ≠ 0#i32 ∧ p.2 = out ∧
          ((BodyBufOK msg ∧ msg.len.val = bodyLength 8 (absSchema c.wire.members.val) ∧
              scanRefusal 8 (absSchema c.wire.members.val) (activeBytes msg) = none) →
            out.length < extent (absSchema c.wire.members.val) ∧
            code.raw.val = (UCode.outOfRange.toNat : Int)) ∧
          (¬ (BodyBufOK msg ∧ msg.len.val = bodyLength 8 (absSchema c.wire.members.val) ∧
              scanRefusal 8 (absSchema c.wire.members.val) (activeBytes msg) = none) →
            code.raw.val = (UCode.invalidArgument.toNat : Int)) := by
  obtain ⟨p, h, hp⟩ := ok_of_spec (wire_codec_encode_spec c limit hc msg out)
  exact ⟨p, h, h, hp⟩

/-- `up_core::WireCodec::decode_into` for `Xcdr2Codec` -/
theorem wire_codec_decode_into_refines {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY)
    (limit : Nat) (hc : CodecOK c limit) (bytes : Slice U8) (out : codec.Xcdr2BodyBuf MAX_BODY) :
    ∃ p, (codec.Xcdr2Codec.Insts.Up_coreWireWireCodecXcdr2BodyBuf MAX_BODY).decode_into c bytes out = ok p ∧
      codec.Xcdr2Codec.Insts.Up_coreWireWireCodecXcdr2BodyBuf.decode_into c bytes out = ok p ∧
      match p.1 with
      | .Ok () =>
          decodeRefusal (absSchema c.wire.members.val) (absBytes bytes) = none ∧
          canonicalOptions (absBytes bytes) ∧ zeroTrailer (absBytes bytes) = true ∧
          BodyBufOK p.2 ∧
          p.2.len.val = bodyLength 8 (absSchema c.wire.members.val) ∧
          activeBytes p.2 = bodyBytes (absBytes bytes) ∧
          octets p.2.bytes.val = bodyBytes (absBytes bytes) ++
            List.replicate (MAX_BODY.val - bodyLength 8 (absSchema c.wire.members.val)) 0 ∧
          decode (single (absSchema c.wire.members.val) limit) (absBytes bytes) =
            some (extract 8 (absSchema c.wire.members.val).length
              (absSchema c.wire.members.val) (bodyBytes (absBytes bytes)))
      | .Err code =>
          code.raw ≠ 0#i32 ∧ p.2 = out ∧
          code.raw.val = (UCode.invalidArgument.toNat : Int) ∧
          (∃ e, decodeRefusal (absSchema c.wire.members.val) (absBytes bytes) = some e) ∧
          (canonicalOptions (absBytes bytes) → zeroTrailer (absBytes bytes) = true →
            zeroGaps 8 (absSchema c.wire.members.val) (bodyBytes (absBytes bytes)) = true →
            decode (single (absSchema c.wire.members.val) limit) (absBytes bytes) = none) := by
  obtain ⟨p, h, hp⟩ := ok_of_spec (wire_codec_decode_into_spec c limit hc bytes out)
  exact ⟨p, h, h, hp⟩

/-- End-to-end `up_core::WireCodec` round-trip over `Xcdr2Codec` and `Xcdr2BodyBuf`. -/
theorem xcdr2_wire_codec_roundtrip_refines {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY)
    (limit : Nat) (hc : CodecOK c limit) (values : Slice (Slice U8))
    (buf0 buf1 : codec.Xcdr2BodyBuf MAX_BODY) (out : Slice U8)
    (hwf : wellFormed (absSchema c.wire.members.val) (absValue values.val) = true)
    (hout : extent (absSchema c.wire.members.val) ≤ out.length) :
    ∃ packed written wireBuf decoded db,
      codec.Xcdr2Codec.impl.pack c values buf0 = ok (.Ok (), packed) ∧
      codec.Xcdr2Codec.Insts.Up_coreWireWireCodecXcdr2BodyBuf.encode c packed out =
        ok (.Ok written, wireBuf) ∧
      written.val = extent (absSchema c.wire.members.val) ∧
      octets (wireBuf.val.take written.val) =
        frame (pack 8 (absSchema c.wire.members.val) (absValue values.val)) ∧
      encode limit (absSchema c.wire.members.val) (absValue values.val) =
        some (octets (wireBuf.val.take written.val)) ∧
      ∀ frameSlice : Slice U8, frameSlice.val = wireBuf.val.take written.val →
        codec.Xcdr2Codec.Insts.Up_coreWireWireCodecXcdr2BodyBuf.decode_into c frameSlice buf1 =
          ok (.Ok (), decoded) ∧
        decoded = packed ∧
        codec.Xcdr2Codec.impl.view c decoded = ok (.Ok db) ∧
        decode (single (absSchema c.wire.members.val) limit) (absBytes frameSlice) =
          some (memberViews db) :=
  xcdr2_wire_codec_roundtrip c limit hc values buf0 buf1 out hwf hout

end UpWireXcdr2Core.Headline

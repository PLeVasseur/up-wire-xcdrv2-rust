-- SPDX-License-Identifier: Apache-2.0
import UpWireXcdr2Core.Decode

/-!
# `Xcdr2Wire::new` refines `ready`; accessors, equality and derived clones

`Xcdr2Wire::new` accepts a declaration exactly when the spec endpoint whose reader is the only
approved writer is `ready`, and every accepted wire satisfies `WireOK`, the hypothesis of the
encoder and decoder theorems. The accessors hand out that same wire, so encoders and decoders
obtained from an accepted wire also satisfy it.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Wires UPProtocol.Wires.XCDR2

namespace UpWireXcdr2Core

@[step]
theorem wire_new_spec (limits : bounds.CodecBounds) (fields : Slice primitive.Xcdr2Field) :
    codec.Xcdr2Wire.impl.new limits fields ⦃ r =>
      match r with
      | .Ok w => w.members = fields ∧ WireOK w limits.max_size.val ∧
          ready (single (absSchema fields.val) limits.max_size.val) = true
      | .Err e => ready (single (absSchema fields.val) limits.max_size.val) = false ∧
          setupRefusal limits.max_size.val (absSchema fields.val) = some e ⦄ := by
  unfold codec.Xcdr2Wire.impl.new
  apply WP.spec_bind (size_class_new_spec limits fields)
  intro r hr
  rw [ready_single]
  cases r with
  | Ok sc =>
    apply (WP.spec_ok _).mpr
    obtain ⟨hv, _, hb, he⟩ := hr
    exact ⟨rfl, ⟨hv, hb, he⟩, hv⟩
  | Err e =>
    apply (WP.spec_ok _).mpr
    exact hr

@[step]
theorem wire_fields_spec (w : codec.Xcdr2Wire) :
    codec.Xcdr2Wire.impl.fields w ⦃ r => r = w.members ⦄ := by
  simp [codec.Xcdr2Wire.impl.fields]

@[step]
theorem wire_size_class_spec (w : codec.Xcdr2Wire) (limit : Nat) (hw : WireOK w limit) :
    codec.Xcdr2Wire.impl.size_class w ⦃ r =>
      r.delimiter.val = bodyLength 8 (absSchema w.members.val) ∧
        r.frame_length.val = extent (absSchema w.members.val) ∧
        r.frame_length.val = maxInput (single (absSchema w.members.val) limit) ⦄ := by
  simp only [codec.Xcdr2Wire.impl.size_class, WP.spec_ok]
  refine ⟨hw.2.1, hw.2.2, ?_⟩
  rw [hw.2.2]
  simp [maxInput, single, writers]

@[step]
theorem wire_encoder_spec (w : codec.Xcdr2Wire) (limit : Nat) (hw : WireOK w limit) :
    codec.Xcdr2Wire.impl.encoder w ⦃ r => r.wire = w ∧ WireOK r.wire limit ⦄ := by
  simp [codec.Xcdr2Wire.impl.encoder, hw]

@[step]
theorem wire_decoder_spec (w : codec.Xcdr2Wire) (limit : Nat) (hw : WireOK w limit) :
    codec.Xcdr2Wire.impl.decoder w ⦃ r => r.wire = w ∧ WireOK r.wire limit ⦄ := by
  simp [codec.Xcdr2Wire.impl.decoder, hw]

/-! ## Equality and derived `Clone` implementations -/

theorem xcdr2_error_eq_spec (a b : codec.Xcdr2Error) :
    codec.Xcdr2Error.Insts.CoreCmpPartialEqXcdr2Error.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  cases a <;> cases b <;> simp [codec.Xcdr2Error.Insts.CoreCmpPartialEqXcdr2Error.eq,
    codec.Xcdr2Error.read_discriminant, core.cmp.impls.PartialEqUsize.eq, lift]


theorem codec_bounds_clone_spec (x : bounds.CodecBounds) :
    bounds.CodecBounds.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  simp [bounds.CodecBounds.Insts.CoreCloneClone.clone]

theorem size_class_clone_spec (x : bounds.SizeClass) :
    bounds.SizeClass.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  simp [bounds.SizeClass.Insts.CoreCloneClone.clone]

theorem setup_error_clone_spec (x : bounds.SetupError) :
    bounds.SetupError.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  simp [bounds.SetupError.Insts.CoreCloneClone.clone]

theorem xcdr2_error_clone_spec (x : codec.Xcdr2Error) :
    codec.Xcdr2Error.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  simp [codec.Xcdr2Error.Insts.CoreCloneClone.clone]

theorem xcdr2_wire_clone_spec (x : codec.Xcdr2Wire) :
    codec.Xcdr2Wire.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  simp [codec.Xcdr2Wire.Insts.CoreCloneClone.clone]

theorem xcdr2_encoder_clone_spec (x : codec.Xcdr2Encoder) :
    codec.Xcdr2Encoder.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  simp [codec.Xcdr2Encoder.Insts.CoreCloneClone.clone]

theorem xcdr2_decoder_clone_spec (x : codec.Xcdr2Decoder) :
    codec.Xcdr2Decoder.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  simp [codec.Xcdr2Decoder.Insts.CoreCloneClone.clone]

theorem decoded_body_clone_spec (x : codec.DecodedBody) :
    codec.DecodedBody.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  simp [codec.DecodedBody.Insts.CoreCloneClone.clone]

theorem scalar_error_clone_spec (x : scalar.ScalarError) :
    scalar.ScalarError.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  simp [scalar.ScalarError.Insts.CoreCloneClone.clone]

theorem encoded_scalar_clone_spec (x : scalar.EncodedScalar) :
    scalar.EncodedScalar.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  simp [scalar.EncodedScalar.Insts.CoreCloneClone.clone]

theorem xcdr2_primitive_clone_spec (x : primitive.Xcdr2Primitive) :
    primitive.Xcdr2Primitive.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  simp [primitive.Xcdr2Primitive.Insts.CoreCloneClone.clone]

theorem xcdr2_field_clone_spec (x : primitive.Xcdr2Field) :
    primitive.Xcdr2Field.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  simp [primitive.Xcdr2Field.Insts.CoreCloneClone.clone]

theorem xcdr2_encoded_clone_spec (x : primitive.Xcdr2Encoded) :
    primitive.Xcdr2Encoded.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  simp [primitive.Xcdr2Encoded.Insts.CoreCloneClone.clone]

end UpWireXcdr2Core

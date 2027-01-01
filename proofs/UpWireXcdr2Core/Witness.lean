-- SPDX-License-Identifier: Apache-2.0
import UpWireXcdr2Core.Headline

/-!
# Non-vacuity witnesses

Every refinement theorem in `UpWireXcdr2Core.Headline` is applied to concrete extracted values:
one declaration with a single scalar `u16` member named `"a"` (body 2 octets, extent 12) within a
64-octet bound, its wire, encoder and decoder, the value `01 02`, its 12-octet frame
`00 09 00 02 02 00 00 00 01 02 00 00`, and a 12-octet zeroed output. Each premise
(`WireOK`, `BodyOK`, `ViewsOK`, `EncodedOK`, `ScalarOK`, arity, bounds and layout facts) is proved,
so no theorem is vacuous.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Wires UPProtocol.Wires.XCDR2
open UpWireXcdr2Core UpWireXcdr2Core.Headline

namespace UpWireXcdr2Core.Witness

/-- The member name `"a"`. -/
def lblA : Slice U8 := Slice.from [97#u8] (by scalar_tac)
/-- No dimensions: a scalar member. -/
def dims0 : Slice U32 := Slice.from [] (by scalar_tac)
/-- The value `01 02`. -/
def bits0 : Slice U8 := Slice.from [1#u8, 2#u8] (by scalar_tac)
/-- One scalar `u16` member `"a"` without a default. -/
def f0 : primitive.Xcdr2Field :=
  { label := lblA, kind := .U16, dimensions := dims0, mandatory := false, default_bits := none }
/-- The declaration `[f0]`. -/
def fields0 : Slice primitive.Xcdr2Field := Slice.from [f0] (by scalar_tac)
/-- One value per member. -/
def values0 : Slice (Slice U8) := Slice.from [bits0] (by scalar_tac)
/-- A 64-octet local bound. -/
def limits0 : bounds.CodecBounds := { max_size := 64#u64 }
/-- The size class of `fields0`: body 2, extent 12. -/
def sc0 : bounds.SizeClass := { delimiter := 2#u64, frame_length := 12#u64 }
/-- The wire `Xcdr2Wire::new limits0 fields0` builds. -/
def w0 : codec.Xcdr2Wire := { members := fields0, sizes := sc0 }
def enc0 : codec.Xcdr2Encoder := { wire := w0 }
def dec0 : codec.Xcdr2Decoder := { wire := w0 }
/-- The body `01 02` bound to `w0`. -/
def body0 : codec.DecodedBody := { wire := w0, octets := bits0 }
/-- The members of `body0`, none read yet. -/
def views0 : codec.MemberViews := { body := body0, index := 0#usize, cursor := 0#u64 }
/-- The element `01 02`. -/
def element0 : scalar.EncodedScalar :=
  { octets := Array.make 8#usize [1#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8], width := 2#u8 }
/-- The header of a 2-octet body. -/
def e0 : primitive.Xcdr2Encoded := { delimiter := 2#u64 }
/-- Twelve zero octets. -/
def zeros12 : Slice U8 := Slice.from (List.replicate 12 0#u8) (by scalar_tac)
/-- The frame of `values0`: header, body `01 02`, two padding octets. -/
def frame0 : Slice U8 :=
  Slice.from [0#u8, 9#u8, 0#u8, 2#u8, 2#u8, 0#u8, 0#u8, 0#u8, 1#u8, 2#u8, 0#u8, 0#u8] (by scalar_tac)

theorem lblA_val : lblA.val = [97#u8] := rfl
theorem dims0_val : dims0.val = [] := rfl
theorem bits0_val : bits0.val = [1#u8, 2#u8] := rfl
theorem fields0_val : fields0.val = [f0] := rfl
theorem values0_val : values0.val = [bits0] := rfl

theorem absLabelA : absLabel lblA = "a" := by
  simp only [absLabel, lblA_val, List.map_cons, List.map_nil]; decide

/-- The spec view of `f0`. -/
def fieldA : Field := ⟨"a", .u16, [], false, none⟩

theorem absField0 : absField f0 = fieldA := by
  simp only [absField, f0, absLabelA, dims0_val, absKind, List.map_nil, Option.map_none, fieldA]

theorem absSchema0 : absSchema fields0.val = [fieldA] := by
  simp only [fields0_val, absSchema, List.map_cons, List.map_nil, absField0]

theorem absBits0 : absBytes bits0 = [1, 2] := by
  simp only [absBytes, octets, bits0_val, List.map_cons, List.map_nil]; rfl

theorem bodyLen0 : bodyLength 8 (absSchema fields0.val) = 2 := by
  rw [absSchema0]; decide

theorem extent0 : extent (absSchema fields0.val) = 12 := by
  rw [absSchema0]; decide

theorem valid0 : validSchema 64 (absSchema fields0.val) = true := by
  rw [absSchema0]; decide

theorem wireOK0 : WireOK w0 64 := by
  refine ⟨valid0, ?_, ?_⟩
  · show (2#u64 : U64).val = bodyLength 8 (absSchema fields0.val)
    rw [bodyLen0]; rfl
  · show (12#u64 : U64).val = extent (absSchema fields0.val)
    rw [extent0]; rfl

theorem sized0 : ∀ g ∈ absSchema (fields0.val.drop 0), Sized g := by
  rw [List.drop_zero, absSchema0]; decide

theorem admits0 : AdmitsAll (fields0.val.drop 0) (values0.val.drop 0) := by
  rw [List.drop_zero, List.drop_zero, fields0_val, values0_val]
  refine ⟨⟨?_, ?_⟩, trivial⟩
  · rw [absField0]; decide
  · rw [absField0, absBits0]; decide

theorem bound0 : (0#u64 : U64).val + bodyLength (8 + (0#u64 : U64).val) (absSchema (fields0.val.drop 0)) < 2 ^ 32 := by
  rw [List.drop_zero]
  show 0 + bodyLength (8 + 0) (absSchema fields0.val) < 2 ^ 32
  rw [Nat.add_zero, bodyLen0]; decide

theorem encOK0 : EncodedOK e0 := by
  show (2#u64 : U64).val < 2 ^ 32; decide

theorem hlen0 : fields0.length = values0.length := rfl

theorem zeros12_val : zeros12.val = List.replicate 12 0#u8 := rfl

theorem frame0_len : frame0.length = 12 := rfl

theorem bits0_len : bits0.length = 2 := rfl

theorem place0 : (0#u64 : U64).val + bits0.length ≤ zeros12.length := by
  show 0 + 2 ≤ 12; decide

theorem hin0 : (0#usize : Usize).val < fields0.val.length := by
  show 0 < 1; decide

theorem hinv0 : (0#usize : Usize).val < values0.val.length := by
  show 0 < 1; decide

theorem get0 : absField (fields0.val[(0#usize : Usize).val]'hin0) = fieldA := absField0

theorem getv0 : absBytes (values0.val[(0#usize : Usize).val]'hinv0) = [1, 2] := absBits0

theorem size0 : Sized (absField (fields0.val[(0#usize : Usize).val]'hin0)) := by
  rw [get0]; decide

theorem legal0 : validBits (absField (fields0.val[(0#usize : Usize).val]'hin0))
    (absBytes (values0.val[(0#usize : Usize).val]'hinv0)) = true := by
  rw [get0, getv0]; decide

theorem one0 : bodyLength (8 + (0#u64 : U64).val)
    (absSchema [fields0.val[(0#usize : Usize).val]'hin0]) = 2 := by
  show bodyLength (8 + 0) [absField (fields0.val[(0#usize : Usize).val]'hin0)] = 2
  rw [get0]; decide

theorem step0 : (0#u64 : U64).val + bodyLength (8 + (0#u64 : U64).val)
    (absSchema [fields0.val[(0#usize : Usize).val]'hin0]) < 2 ^ 32 := by
  rw [one0]; show 0 + 2 < 2 ^ 32; decide

theorem stepB0 : (0#u64 : U64).val + bodyLength (8 + (0#u64 : U64).val)
    (absSchema [fields0.val[(0#usize : Usize).val]'hin0]) ≤ bits0.length := by
  rw [one0, bits0_len]; show 0 + 2 ≤ 2; decide

theorem writeA0 : (List.replicate 8 (0 : Octet)).length = 8 + (0#u64 : U64).val := by
  show 8 = 8 + 0; rfl

theorem writeM0 : bodyLength (8 + (0#u64 : U64).val)
    (absSchema [fields0.val[(0#usize : Usize).val]'hin0]) ≤ 4 := by
  rw [one0]; decide

theorem packOut0 : octets zeros12.val = List.replicate 8 (0 : Octet) ++ List.replicate 4 0 ++ [] := by
  rw [zeros12_val]; rfl

theorem admitsAll0 : AdmitsAll fields0.val values0.val := by
  have := admits0; rwa [List.drop_zero, List.drop_zero] at this

theorem small0 : bodyLength 8 (absSchema fields0.val) < 2 ^ 32 := by rw [bodyLen0]; decide

theorem fits0 : bodyLength 8 (absSchema fields0.val) ≤ 4 := by rw [bodyLen0]; decide

theorem count0 : (1#usize : Usize).val ≤ fields0.length := by show 1 ≤ 1; decide

theorem frame8 : 8 ≤ frame0.length := by rw [frame0_len]; decide

theorem scanB0 : (0#u64 : U64).val + bodyLength (8 + (0#u64 : U64).val)
    (absSchema (fields0.val.drop (0#usize : Usize).val)) ≤ bits0.length := by
  show 0 + bodyLength (8 + 0) (absSchema (fields0.val.drop 0)) ≤ bits0.length
  rw [Nat.add_zero, List.drop_zero, bodyLen0, bits0_len]

theorem bodyOK0 : BodyOK body0 64 := by
  refine ⟨wireOK0, ?_, ?_, ?_⟩
  · show bits0.length = bodyLength 8 (absSchema fields0.val)
    rw [bodyLen0, bits0_len]
  · show scan 8 (absSchema fields0.val) (absBytes bits0) = true
    rw [absSchema0, absBits0]; decide
  · show zeroGaps 8 (absSchema fields0.val) (absBytes bits0) = true
    rw [absSchema0, absBits0]; decide

theorem viewsOK0 : ViewsOK views0 64 := by
  refine ⟨bodyOK0, ?_, ?_⟩
  · show 0 ≤ fields0.length; exact Nat.zero_le _
  · show 0 = offsetOf (absSchema fields0.val) 0
    simp [offsetOf, bodyLength]

theorem scalarOK0 : ScalarOK element0 := by show 2 ≤ 8; decide

theorem width0 : (2#u64 : U64).val = width fieldA.kind := rfl

theorem dimsA : fieldA.dimensions = dims0.val.map (·.val) := rfl

theorem usize_to_u64_w : type_of% (usize_to_u64_refines 2#usize) :=
  usize_to_u64_refines 2#usize

theorem u64_to_usize_w : type_of% (u64_to_usize_refines 2#u64) :=
  u64_to_usize_refines 2#u64

theorem xcdr2_primitive_width_w : type_of% (xcdr2_primitive_width_refines .U16) :=
  xcdr2_primitive_width_refines .U16

theorem xcdr2_primitive_byte_width_w : type_of% (xcdr2_primitive_byte_width_refines .F64) :=
  xcdr2_primitive_byte_width_refines .F64

theorem xcdr2_primitive_gap_w : type_of% (xcdr2_primitive_gap_refines .U16 3#u64 fieldA rfl) :=
  xcdr2_primitive_gap_refines .U16 3#u64 fieldA rfl

theorem xcdr2_primitive_admits_w : type_of% (xcdr2_primitive_admits_refines .U16 513#u64) :=
  xcdr2_primitive_admits_refines .U16 513#u64

theorem padding_w : type_of% (padding_refines 2#u64) :=
  padding_refines 2#u64

theorem boolean_octets_w : type_of% (boolean_octets_refines bits0) :=
  boolean_octets_refines bits0

theorem zero_octets_w : type_of% (zero_octets_refines zeros12) :=
  zero_octets_refines zeros12

theorem array_size_w : type_of% (array_size_refines 2#u64 dims0 fieldA width0 dimsA) :=
  array_size_refines 2#u64 dims0 fieldA width0 dimsA

theorem xcdr2_field_array_w : type_of% (xcdr2_field_array_refines lblA .U16 dims0) :=
  xcdr2_field_array_refines lblA .U16 dims0

theorem xcdr2_field_scalar_w : type_of% (xcdr2_field_scalar_refines lblA .U16) :=
  xcdr2_field_scalar_refines lblA .U16

theorem xcdr2_field_size_w : type_of% (xcdr2_field_size_refines f0) :=
  xcdr2_field_size_refines f0

theorem xcdr2_field_admits_w : type_of% (xcdr2_field_admits_refines f0 bits0) :=
  xcdr2_field_admits_refines f0 bits0

theorem xcdr2_field_placement_w : type_of% (xcdr2_field_placement_refines f0 1#u64) :=
  xcdr2_field_placement_refines f0 1#u64

theorem xcdr2_encoded_new_w : type_of% (xcdr2_encoded_new_refines 2#u64) :=
  xcdr2_encoded_new_refines 2#u64

theorem xcdr2_encoded_header_w : type_of% (xcdr2_encoded_header_refines e0) :=
  xcdr2_encoded_header_refines e0

theorem xcdr2_encoded_body_length_w : type_of% (xcdr2_encoded_body_length_refines e0) :=
  xcdr2_encoded_body_length_refines e0

theorem xcdr2_encoded_padding_w : type_of% (xcdr2_encoded_padding_refines e0) :=
  xcdr2_encoded_padding_refines e0

theorem xcdr2_encoded_length_w : type_of% (xcdr2_encoded_length_refines e0 encOK0) :=
  xcdr2_encoded_length_refines e0 encOK0

theorem layout_step_w : type_of% (layout_step_refines fields0 0#usize 0#u64 hin0) :=
  layout_step_refines fields0 0#usize 0#u64 hin0

theorem walk_layout_w : type_of% (walk_layout_refines fields0 0#usize 1#usize 0#u64 count0) :=
  walk_layout_refines fields0 0#usize 1#usize 0#u64 count0

theorem body_length_w : type_of% (body_length_refines fields0 1#usize count0) :=
  body_length_refines fields0 1#usize count0

theorem label_absent_step_w : type_of% (label_absent_step_refines fields0 lblA 0#usize 0#u64 hin0) :=
  label_absent_step_refines fields0 lblA 0#usize 0#u64 hin0

theorem walk_label_absent_w : type_of% (walk_label_absent_refines fields0 lblA 0#usize 0#u64) :=
  walk_label_absent_refines fields0 lblA 0#usize 0#u64

theorem distinct_names_step_w : type_of% (distinct_names_step_refines fields0 0#usize 0#u64 hin0) :=
  distinct_names_step_refines fields0 0#usize 0#u64 hin0

theorem walk_distinct_names_w : type_of% (walk_distinct_names_refines fields0 0#usize 0#u64) :=
  walk_distinct_names_refines fields0 0#usize 0#u64

theorem member_checks_step_w : type_of% (member_checks_step_refines fields0 0#usize 0#u64 hin0) :=
  member_checks_step_refines fields0 0#usize 0#u64 hin0

theorem walk_member_checks_w : type_of% (walk_member_checks_refines fields0 0#usize 0#u64) :=
  walk_member_checks_refines fields0 0#usize 0#u64

theorem size_class_new_w : type_of% (size_class_new_refines limits0 fields0) :=
  size_class_new_refines limits0 fields0

theorem size_class_body_length_w : type_of% (size_class_body_length_refines sc0) :=
  size_class_body_length_refines sc0

theorem size_class_extent_w : type_of% (size_class_extent_refines sc0) :=
  size_class_extent_refines sc0

theorem xcdr2_wire_new_w : type_of% (xcdr2_wire_new_refines limits0 fields0) :=
  xcdr2_wire_new_refines limits0 fields0

theorem xcdr2_wire_fields_w : type_of% (xcdr2_wire_fields_refines w0) :=
  xcdr2_wire_fields_refines w0

theorem xcdr2_wire_size_class_w : type_of% (xcdr2_wire_size_class_refines w0 64 wireOK0) :=
  xcdr2_wire_size_class_refines w0 64 wireOK0

theorem xcdr2_wire_encoder_w : type_of% (xcdr2_wire_encoder_refines w0 64 wireOK0) :=
  xcdr2_wire_encoder_refines w0 64 wireOK0

theorem xcdr2_wire_decoder_w : type_of% (xcdr2_wire_decoder_refines w0 64 wireOK0) :=
  xcdr2_wire_decoder_refines w0 64 wireOK0

theorem member_values_step_w : type_of% (member_values_step_refines fields0 values0 0#usize 0#u64 hin0 hinv0) :=
  member_values_step_refines fields0 values0 0#usize 0#u64 hin0 hinv0

theorem walk_member_values_w : type_of% (walk_member_values_refines fields0 values0 hlen0 0#usize 0#u64) :=
  walk_member_values_refines fields0 values0 hlen0 0#usize 0#u64

theorem place_w : type_of% (place_refines zeros12 0#u64 bits0 place0) :=
  place_refines zeros12 0#u64 bits0 place0

theorem member_write_w : type_of% (member_write_refines fields0 values0 0#usize 0#u64 zeros12 (List.replicate 8 0) [] 4 hin0 hinv0 size0 legal0 step0 writeA0 writeM0 packOut0) :=
  member_write_refines fields0 values0 0#usize 0#u64 zeros12 (List.replicate 8 0) [] 4 hin0 hinv0 size0 legal0 step0 writeA0 writeM0 packOut0

theorem write_members_w : type_of% (write_members_refines fields0 values0 zeros12 (List.replicate 8 0) [] 4 hlen0 admitsAll0 small0 rfl fits0 packOut0) :=
  write_members_refines fields0 values0 zeros12 (List.replicate 8 0) [] 4 hlen0 admitsAll0 small0 rfl fits0 packOut0

theorem xcdr2_encoder_encode_into_w : type_of% (xcdr2_encoder_encode_into_refines enc0 64 wireOK0 values0 zeros12) :=
  xcdr2_encoder_encode_into_refines enc0 64 wireOK0 values0 zeros12

theorem octet_w : type_of% (octet_refines frame0 3#usize) :=
  octet_refines frame0 3#usize

theorem delimiter_w : type_of% (delimiter_refines frame0 frame8) :=
  delimiter_refines frame0 frame8

private abbrev zeroUsize : Usize := 0#usize
private abbrev zeroU64 : U64 := 0#u64

theorem body_scan_step_w : type_of% (body_scan_step_refines fields0 bits0 zeroUsize zeroU64 hin0 size0 step0 stepB0) :=
  body_scan_step_refines fields0 bits0 zeroUsize zeroU64 hin0 size0 step0 stepB0

theorem walk_body_scan_w : type_of% (walk_body_scan_refines fields0 bits0 zeroUsize zeroU64 sized0 bound0 scanB0) :=
  walk_body_scan_refines fields0 bits0 zeroUsize zeroU64 sized0 bound0 scanB0

theorem xcdr2_decoder_decode_w : type_of% (xcdr2_decoder_decode_refines dec0 64 wireOK0 frame0) :=
  xcdr2_decoder_decode_refines dec0 64 wireOK0 frame0

theorem decoded_body_as_bytes_w : type_of% (decoded_body_as_bytes_refines body0 64 bodyOK0) :=
  decoded_body_as_bytes_refines body0 64 bodyOK0

theorem decoded_body_member_w : type_of% (decoded_body_member_refines body0 64 bodyOK0 0#usize) :=
  decoded_body_member_refines body0 64 bodyOK0 0#usize

theorem decoded_body_members_w : type_of% (decoded_body_members_refines body0 64 bodyOK0) :=
  decoded_body_members_refines body0 64 bodyOK0

theorem member_views_next_member_w : type_of% (member_views_next_member_refines views0 64 viewsOK0) :=
  member_views_next_member_refines views0 64 viewsOK0

theorem encoded_scalar_as_bytes_w : type_of% (encoded_scalar_as_bytes_refines element0 scalarOK0) :=
  encoded_scalar_as_bytes_refines element0 scalarOK0

theorem xcdr2_primitive_encode_scalar_w : type_of% (xcdr2_primitive_encode_scalar_refines .U16 513#u64) :=
  xcdr2_primitive_encode_scalar_refines .U16 513#u64

theorem xcdr2_primitive_decode_scalar_w : type_of% (xcdr2_primitive_decode_scalar_refines .U16 bits0) :=
  xcdr2_primitive_decode_scalar_refines .U16 bits0

theorem xcdr2_primitive_is_signed_w : type_of% (xcdr2_primitive_is_signed_refines .I16) :=
  xcdr2_primitive_is_signed_refines .I16

theorem xcdr2_primitive_is_unsigned_w : type_of% (xcdr2_primitive_is_unsigned_refines .U16) :=
  xcdr2_primitive_is_unsigned_refines .U16

theorem xcdr2_primitive_encode_signed_w : type_of% (xcdr2_primitive_encode_signed_refines .I16 (-2)#i64) :=
  xcdr2_primitive_encode_signed_refines .I16 (-2)#i64

theorem xcdr2_primitive_decode_signed_w : type_of% (xcdr2_primitive_decode_signed_refines .I16 bits0) :=
  xcdr2_primitive_decode_signed_refines .I16 bits0

theorem xcdr2_primitive_encode_unsigned_w : type_of% (xcdr2_primitive_encode_unsigned_refines .U16 513#u64) :=
  xcdr2_primitive_encode_unsigned_refines .U16 513#u64

theorem xcdr2_primitive_decode_unsigned_w : type_of% (xcdr2_primitive_decode_unsigned_refines .U16 bits0) :=
  xcdr2_primitive_decode_unsigned_refines .U16 bits0

theorem slice_u8_eq_w : type_of% (slice_u8_eq_refines lblA lblA) :=
  slice_u8_eq_refines lblA lblA

theorem xcdr2_primitive_eq_w : type_of% (xcdr2_primitive_eq_refines .U16 .Boolean) :=
  xcdr2_primitive_eq_refines .U16 .Boolean

theorem xcdr2_encoded_eq_w : type_of% (xcdr2_encoded_eq_refines e0 e0) :=
  xcdr2_encoded_eq_refines e0 e0

theorem codec_bounds_eq_w : type_of% (codec_bounds_eq_refines limits0 limits0) :=
  codec_bounds_eq_refines limits0 limits0

theorem size_class_eq_w : type_of% (size_class_eq_refines sc0 sc0) :=
  size_class_eq_refines sc0 sc0

theorem setup_error_eq_w : type_of% (setup_error_eq_refines .DuplicateName .BodyTooLarge) :=
  setup_error_eq_refines .DuplicateName .BodyTooLarge

theorem xcdr2_error_eq_w : type_of% (xcdr2_error_eq_refines .Truncated .NonZeroPadding) :=
  xcdr2_error_eq_refines .Truncated .NonZeroPadding

theorem scalar_error_eq_w : type_of% (scalar_error_eq_refines .OutOfRange .LengthMismatch) :=
  scalar_error_eq_refines .OutOfRange .LengthMismatch

theorem codec_bounds_clone_w : type_of% (codec_bounds_clone_refines limits0) :=
  codec_bounds_clone_refines limits0

theorem size_class_clone_w : type_of% (size_class_clone_refines sc0) :=
  size_class_clone_refines sc0

theorem setup_error_clone_w : type_of% (setup_error_clone_refines .DuplicateName) :=
  setup_error_clone_refines .DuplicateName

theorem xcdr2_error_clone_w : type_of% (xcdr2_error_clone_refines .InvalidBoolean) :=
  xcdr2_error_clone_refines .InvalidBoolean

theorem xcdr2_wire_clone_w : type_of% (xcdr2_wire_clone_refines w0) :=
  xcdr2_wire_clone_refines w0

theorem xcdr2_encoder_clone_w : type_of% (xcdr2_encoder_clone_refines enc0) :=
  xcdr2_encoder_clone_refines enc0

theorem xcdr2_decoder_clone_w : type_of% (xcdr2_decoder_clone_refines dec0) :=
  xcdr2_decoder_clone_refines dec0

theorem decoded_body_clone_w : type_of% (decoded_body_clone_refines body0) :=
  decoded_body_clone_refines body0

theorem xcdr2_primitive_clone_w : type_of% (xcdr2_primitive_clone_refines .Boolean) :=
  xcdr2_primitive_clone_refines .Boolean

theorem xcdr2_field_clone_w : type_of% (xcdr2_field_clone_refines f0) :=
  xcdr2_field_clone_refines f0

theorem xcdr2_encoded_clone_w : type_of% (xcdr2_encoded_clone_refines e0) :=
  xcdr2_encoded_clone_refines e0

theorem scalar_error_clone_w : type_of% (scalar_error_clone_refines .LengthMismatch) :=
  scalar_error_clone_refines .LengthMismatch

theorem encoded_scalar_clone_w : type_of% (encoded_scalar_clone_refines element0) :=
  encoded_scalar_clone_refines element0

/-! ## End-to-end scalar round-trip witnesses (all eleven primitive kinds) -/

theorem legal_i8_w : Legal (absKind .I8) (255#u64 : U64).val := by
  unfold Legal absKind width; decide

theorem legal_u8_w : Legal (absKind .U8) (255#u64 : U64).val := by
  unfold Legal absKind width; decide

theorem legal_i16_w : Legal (absKind .I16) (32768#u64 : U64).val := by
  unfold Legal absKind width; decide

theorem legal_u16_513_w : Legal (absKind .U16) (513#u64 : U64).val := by
  unfold Legal absKind width; decide

theorem legal_u16_max_w : Legal (absKind .U16) (65535#u64 : U64).val := by
  unfold Legal absKind width; decide

theorem legal_i32_w : Legal (absKind .I32) (2147483648#u64 : U64).val := by
  unfold Legal absKind width; decide

theorem legal_u32_w : Legal (absKind .U32) (67305985#u64 : U64).val := by
  unfold Legal absKind width; decide

theorem legal_i64_w : Legal (absKind .I64) (9223372036854775808#u64 : U64).val := by
  refine ⟨?_, fun h => by cases h⟩
  simp only [absKind, width]; scalar_tac

theorem legal_u64_w : Legal (absKind .U64) (18446744073709551615#u64 : U64).val := by
  refine ⟨?_, fun h => by cases h⟩
  simp only [absKind, width]; scalar_tac

theorem legal_f32_nan_w : Legal (absKind .F32) (2143294004#u64 : U64).val := by
  unfold Legal absKind width; decide

theorem legal_f32_neg_zero_w : Legal (absKind .F32) (2147483648#u64 : U64).val := by
  unfold Legal absKind width; decide

theorem legal_f64_nan_w : Legal (absKind .F64) (9221120315524085914#u64 : U64).val := by
  refine ⟨?_, fun h => by cases h⟩
  simp only [absKind, width]; scalar_tac

theorem legal_f64_neg_zero_w : Legal (absKind .F64) (9223372036854775808#u64 : U64).val := by
  refine ⟨?_, fun h => by cases h⟩
  simp only [absKind, width]; scalar_tac

theorem legal_boolean_false_w : Legal (absKind .Boolean) (0#u64 : U64).val := by
  unfold Legal absKind width; decide

theorem legal_boolean_true_w : Legal (absKind .Boolean) (1#u64 : U64).val := by
  unfold Legal absKind width; decide

theorem xcdr2_primitive_scalar_roundtrip_w :
    type_of% (xcdr2_primitive_scalar_roundtrip .U16 513#u64 legal_u16_513_w) :=
  xcdr2_primitive_scalar_roundtrip .U16 513#u64 legal_u16_513_w

theorem xcdr2_primitive_scalar_roundtrip_bind_w :
    type_of% (xcdr2_primitive_scalar_roundtrip_bind .U16 513#u64 legal_u16_513_w) :=
  xcdr2_primitive_scalar_roundtrip_bind .U16 513#u64 legal_u16_513_w

theorem xcdr2_primitive_scalar_roundtrip_i8_w :
    type_of% (xcdr2_primitive_scalar_roundtrip .I8 255#u64 legal_i8_w) :=
  xcdr2_primitive_scalar_roundtrip .I8 255#u64 legal_i8_w

theorem xcdr2_primitive_scalar_roundtrip_u8_w :
    type_of% (xcdr2_primitive_scalar_roundtrip .U8 255#u64 legal_u8_w) :=
  xcdr2_primitive_scalar_roundtrip .U8 255#u64 legal_u8_w

theorem xcdr2_primitive_scalar_roundtrip_i16_w :
    type_of% (xcdr2_primitive_scalar_roundtrip .I16 32768#u64 legal_i16_w) :=
  xcdr2_primitive_scalar_roundtrip .I16 32768#u64 legal_i16_w

theorem xcdr2_primitive_scalar_roundtrip_u16_w :
    type_of% (xcdr2_primitive_scalar_roundtrip .U16 65535#u64 legal_u16_max_w) :=
  xcdr2_primitive_scalar_roundtrip .U16 65535#u64 legal_u16_max_w

theorem xcdr2_primitive_scalar_roundtrip_i32_w :
    type_of% (xcdr2_primitive_scalar_roundtrip .I32 2147483648#u64 legal_i32_w) :=
  xcdr2_primitive_scalar_roundtrip .I32 2147483648#u64 legal_i32_w

theorem xcdr2_primitive_scalar_roundtrip_u32_w :
    type_of% (xcdr2_primitive_scalar_roundtrip .U32 67305985#u64 legal_u32_w) :=
  xcdr2_primitive_scalar_roundtrip .U32 67305985#u64 legal_u32_w

theorem xcdr2_primitive_scalar_roundtrip_i64_w :
    type_of% (xcdr2_primitive_scalar_roundtrip .I64 9223372036854775808#u64 legal_i64_w) :=
  xcdr2_primitive_scalar_roundtrip .I64 9223372036854775808#u64 legal_i64_w

theorem xcdr2_primitive_scalar_roundtrip_u64_w :
    type_of% (xcdr2_primitive_scalar_roundtrip .U64 18446744073709551615#u64 legal_u64_w) :=
  xcdr2_primitive_scalar_roundtrip .U64 18446744073709551615#u64 legal_u64_w

theorem xcdr2_primitive_scalar_roundtrip_f32_nan_w :
    type_of% (xcdr2_primitive_scalar_roundtrip .F32 2143294004#u64 legal_f32_nan_w) :=
  xcdr2_primitive_scalar_roundtrip .F32 2143294004#u64 legal_f32_nan_w

theorem xcdr2_primitive_scalar_roundtrip_f32_neg_zero_w :
    type_of% (xcdr2_primitive_scalar_roundtrip .F32 2147483648#u64 legal_f32_neg_zero_w) :=
  xcdr2_primitive_scalar_roundtrip .F32 2147483648#u64 legal_f32_neg_zero_w

theorem xcdr2_primitive_scalar_roundtrip_f64_nan_w :
    type_of% (xcdr2_primitive_scalar_roundtrip .F64 9221120315524085914#u64 legal_f64_nan_w) :=
  xcdr2_primitive_scalar_roundtrip .F64 9221120315524085914#u64 legal_f64_nan_w

theorem xcdr2_primitive_scalar_roundtrip_f64_neg_zero_w :
    type_of% (xcdr2_primitive_scalar_roundtrip .F64 9223372036854775808#u64 legal_f64_neg_zero_w) :=
  xcdr2_primitive_scalar_roundtrip .F64 9223372036854775808#u64 legal_f64_neg_zero_w

theorem xcdr2_primitive_scalar_roundtrip_boolean_false_w :
    type_of% (xcdr2_primitive_scalar_roundtrip .Boolean 0#u64 legal_boolean_false_w) :=
  xcdr2_primitive_scalar_roundtrip .Boolean 0#u64 legal_boolean_false_w

theorem xcdr2_primitive_scalar_roundtrip_boolean_true_w :
    type_of% (xcdr2_primitive_scalar_roundtrip .Boolean 1#u64 legal_boolean_true_w) :=
  xcdr2_primitive_scalar_roundtrip .Boolean 1#u64 legal_boolean_true_w

/-! ## `From<(&str, Xcdr2Primitive)>`, `MemberViews::remaining`, and `up_core::WireCodec` witnesses -/

def buf0 : codec.Xcdr2BodyBuf 4#usize :=
  { bytes := Array.make 4#usize [1#u8, 2#u8, 0#u8, 0#u8], len := 2#usize }

def bufEmpty : codec.Xcdr2BodyBuf 4#usize :=
  { bytes := Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8], len := 0#usize }

def codec0 : codec.Xcdr2Codec 4#usize :=
  { wire := w0, format := 61440#u16 }

def zeros4 : Slice U8 := Slice.from (List.replicate 4 0#u8) (by scalar_tac)

theorem bodyBufOK0 : BodyBufOK buf0 := by show 2 ≤ 4; decide

theorem codecOK0 : CodecOK codec0 64 := by
  refine ⟨wireOK0, ?_, ?_⟩
  · show Rpc.isPrivateId (61440#u16 : U16).val = true
    unfold Rpc.isPrivateId; decide
  · show bodyLength 8 (absSchema fields0.val) ≤ 4
    rw [bodyLen0]; decide

theorem packBufOut0 : octets zeros4.val = [] ++ List.replicate 4 0 ++ [] := rfl

theorem packBufOut0' : octets zeros4.val = List.replicate 4 0 ++ [] := rfl

theorem wellFormed0 : wellFormed (absSchema fields0.val) (absValue values0.val) = true := by
  rw [absSchema0, values0_val, absValue_cons, absBits0]; decide

theorem outExtent0 : extent (absSchema fields0.val) ≤ zeros12.length := by
  rw [extent0]; show 12 ≤ 12; decide

theorem str_as_bytes_w : type_of% (str_as_bytes_refines lblA) :=
  str_as_bytes_refines lblA

theorem xcdr2_field_from_str_w : type_of% (xcdr2_field_from_str_refines lblA .U16) :=
  xcdr2_field_from_str_refines lblA .U16

theorem member_views_remaining_w : type_of% (member_views_remaining_refines views0) :=
  member_views_remaining_refines views0

theorem up_core_ucode_to_i32_w : type_of% (up_core_ucode_to_i32_refines .InvalidArgument) :=
  up_core_ucode_to_i32_refines .InvalidArgument

theorem up_core_ustatus_from_code_w : type_of% (up_core_ustatus_from_code_refines .OutOfRange) :=
  up_core_ustatus_from_code_refines .OutOfRange

theorem xcdr2_error_to_status_code_w :
    type_of% (xcdr2_error_to_status_code_refines .OutputTooSmall) :=
  xcdr2_error_to_status_code_refines .OutputTooSmall

theorem xcdr2_body_buf_new_w : type_of% (xcdr2_body_buf_new_refines 4#usize) :=
  xcdr2_body_buf_new_refines 4#usize

theorem xcdr2_body_buf_default_w : type_of% (xcdr2_body_buf_default_refines 4#usize) :=
  xcdr2_body_buf_default_refines 4#usize

theorem xcdr2_body_buf_len_w : type_of% (xcdr2_body_buf_len_refines buf0) :=
  xcdr2_body_buf_len_refines buf0

theorem xcdr2_body_buf_is_empty_w : type_of% (xcdr2_body_buf_is_empty_refines buf0) :=
  xcdr2_body_buf_is_empty_refines buf0

theorem xcdr2_body_buf_as_bytes_w : type_of% (xcdr2_body_buf_as_bytes_refines buf0 bodyBufOK0) :=
  xcdr2_body_buf_as_bytes_refines buf0 bodyBufOK0

theorem xcdr2_body_buf_clear_w : type_of% (xcdr2_body_buf_clear_refines buf0) :=
  xcdr2_body_buf_clear_refines buf0

theorem xcdr2_body_buf_clone_w : type_of% (xcdr2_body_buf_clone_refines buf0) :=
  xcdr2_body_buf_clone_refines buf0

theorem xcdr2_body_buf_eq_w : type_of% (xcdr2_body_buf_eq_refines buf0 buf0 bodyBufOK0 bodyBufOK0) :=
  xcdr2_body_buf_eq_refines buf0 buf0 bodyBufOK0 bodyBufOK0

theorem body_pack_write_w :
    type_of% (body_pack_write_refines fields0 values0 0#usize 0#u64 zeros4 [] [] 4 hin0 hinv0 size0 legal0 step0 rfl writeM0 packBufOut0) :=
  body_pack_write_refines fields0 values0 0#usize 0#u64 zeros4 [] [] 4 hin0 hinv0 size0 legal0 step0 rfl writeM0 packBufOut0

theorem write_members_body_pack_w :
    type_of% (write_members_body_pack_refines fields0 values0 zeros4 [] 4 hlen0 admitsAll0 small0 fits0 packBufOut0') :=
  write_members_body_pack_refines fields0 values0 zeros4 [] 4 hlen0 admitsAll0 small0 fits0 packBufOut0'

theorem xcdr2_codec_new_w : type_of% (xcdr2_codec_new_refines 4#usize w0 61440#u16 64 wireOK0) :=
  xcdr2_codec_new_refines 4#usize w0 61440#u16 64 wireOK0

theorem xcdr2_codec_wire_w : type_of% (xcdr2_codec_wire_refines codec0) :=
  xcdr2_codec_wire_refines codec0

theorem xcdr2_codec_format_w : type_of% (xcdr2_codec_format_refines codec0) :=
  xcdr2_codec_format_refines codec0

theorem xcdr2_codec_clone_w : type_of% (xcdr2_codec_clone_refines codec0) :=
  xcdr2_codec_clone_refines codec0

theorem xcdr2_codec_pack_w : type_of% (xcdr2_codec_pack_refines codec0 64 codecOK0 values0 bufEmpty) :=
  xcdr2_codec_pack_refines codec0 64 codecOK0 values0 bufEmpty

theorem xcdr2_codec_view_w : type_of% (xcdr2_codec_view_refines codec0 64 codecOK0 buf0) :=
  xcdr2_codec_view_refines codec0 64 codecOK0 buf0

theorem wire_codec_wire_format_w : type_of% (wire_codec_wire_format_refines codec0 64 codecOK0) :=
  wire_codec_wire_format_refines codec0 64 codecOK0

theorem wire_codec_encode_w : type_of% (wire_codec_encode_refines codec0 64 codecOK0 buf0 zeros12) :=
  wire_codec_encode_refines codec0 64 codecOK0 buf0 zeros12

theorem wire_codec_decode_into_w :
    type_of% (wire_codec_decode_into_refines codec0 64 codecOK0 frame0 bufEmpty) :=
  wire_codec_decode_into_refines codec0 64 codecOK0 frame0 bufEmpty

theorem xcdr2_wire_codec_roundtrip_w :
    type_of% (xcdr2_wire_codec_roundtrip_refines codec0 64 codecOK0 values0 bufEmpty bufEmpty zeros12 wellFormed0 outExtent0) :=
  xcdr2_wire_codec_roundtrip_refines codec0 64 codecOK0 values0 bufEmpty bufEmpty zeros12 wellFormed0 outExtent0

end UpWireXcdr2Core.Witness

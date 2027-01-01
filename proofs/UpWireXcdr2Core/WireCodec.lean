-- SPDX-License-Identifier: Apache-2.0
import UpWireXcdr2Core.Wire
import UPProtocol.Spec.Wires.Serialized

/-!
# `up_core::WireCodec` adapter (`Xcdr2BodyBuf`, `Xcdr2Codec`)

Proves functional refinement of the `up-core` status helpers, `Xcdr2Error::to_status_code`,
`Xcdr2BodyBuf`, `BodyPack`, `Xcdr2Codec`, and the `up_core::WireCodec` trait implementation
against `UPProtocol.Wires.XCDR2`, `UPProtocol.Wires.Rpc.isPrivateId`, and
`UPProtocol.Wires.Serialized.Failure.status`, together with an end-to-end `WireCodec` round-trip
composition (`xcdr2_wire_codec_roundtrip`).
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.XCDR2

namespace UpWireXcdr2Core

/-! ## `up_core` status mapping -/

/-- Rust `up_core::status::UCode` as `UPProtocol.Basics.UCode`. -/
def absUCode : up_core.status.UCode → UCode
  | .Ok => .ok
  | .Cancelled => .cancelled
  | .Unknown => .unknown
  | .InvalidArgument => .invalidArgument
  | .DeadlineExceeded => .deadlineExceeded
  | .NotFound => .notFound
  | .AlreadyExists => .alreadyExists
  | .PermissionDenied => .permissionDenied
  | .ResourceExhausted => .resourceExhausted
  | .FailedPrecondition => .failedPrecondition
  | .Aborted => .aborted
  | .OutOfRange => .outOfRange
  | .Unimplemented => .unimplemented
  | .Internal => .internal
  | .Unavailable => .unavailable
  | .DataLoss => .dataLoss
  | .Unauthenticated => .unauthenticated

@[step]
theorem up_core_ucode_to_i32_spec (c : up_core.status.UCode) :
    up_core.status.UCode.impl.to_i32 c ⦃ r => r.val = ((absUCode c).toNat : Int) ⦄ := by
  cases c <;> simp [up_core.status.UCode.impl.to_i32, absUCode, UCode.toNat]

@[step]
theorem up_core_ustatus_from_code_spec (c : up_core.status.UCode) :
    up_core.status.UStatusCode.impl.from_code c ⦃ r => r.raw.val = ((absUCode c).toNat : Int) ⦄ := by
  unfold up_core.status.UStatusCode.impl.from_code
  step with up_core_ucode_to_i32_spec as ⟨i, hi⟩
  exact hi

@[step]
theorem up_core_invalid_argument_spec :
    up_core.status.UStatusCode.impl.INVALID_ARGUMENT ⦃ r =>
      r.raw = 3#i32 ∧ r.raw.val = (UCode.invalidArgument.toNat : Int) ∧ r.raw ≠ 0#i32 ⦄ := by
  simp [up_core.status.UStatusCode.impl.INVALID_ARGUMENT,
    up_core.status.UStatusCode.impl.from_code, up_core.status.UCode.impl.to_i32, UCode.toNat]

@[step]
theorem up_core_out_of_range_spec :
    up_core.status.UStatusCode.impl.OUT_OF_RANGE ⦃ r =>
      r.raw = 11#i32 ∧ r.raw.val = (UCode.outOfRange.toNat : Int) ∧ r.raw ≠ 0#i32 ⦄ := by
  simp [up_core.status.UStatusCode.impl.OUT_OF_RANGE,
    up_core.status.UStatusCode.impl.from_code, up_core.status.UCode.impl.to_i32, UCode.toNat]

/-- Spec `Serialized.Failure` corresponding to each `Xcdr2Error`. -/
def absErrorFailure : codec.Xcdr2Error → Serialized.Failure
  | .OutputTooSmall => .tooLarge
  | .ValueCount | .InvalidValue _ => .unrepresentable
  | .Truncated | .Encapsulation | .LengthMismatch | .Misaligned
  | .UnknownWriter | .NonZeroPadding | .InvalidBoolean => .invalidInput

/-- `Xcdr2Error::to_status_code` refines `Serialized.Failure.status` and never returns `OK`. -/
@[step]
theorem xcdr2_error_to_status_code_spec (e : codec.Xcdr2Error) :
    codec.Xcdr2Error.impl.to_status_code e ⦃ r =>
      r.raw.val = ((absErrorFailure e).status.toNat : Int) ∧ r.raw ≠ 0#i32 ⦄ := by
  cases e <;>
    simp [codec.Xcdr2Error.impl.to_status_code, absErrorFailure, Serialized.Failure.status,
      up_core.status.UStatusCode.impl.INVALID_ARGUMENT,
      up_core.status.UStatusCode.impl.OUT_OF_RANGE,
      up_core.status.UStatusCode.impl.from_code, up_core.status.UCode.impl.to_i32, UCode.toNat]

/-! ## `Xcdr2BodyBuf` -/

/-- Invariant of every `Xcdr2BodyBuf`: the active length never exceeds capacity. -/
def BodyBufOK {MAX_BODY : Usize} (b : codec.Xcdr2BodyBuf MAX_BODY) : Prop :=
  b.len.val ≤ MAX_BODY.val

/-- Active body octets stored in `b`. -/
def activeBytes {MAX_BODY : Usize} (b : codec.Xcdr2BodyBuf MAX_BODY) : Bytes :=
  (octets b.bytes.val).take b.len.val

@[step]
theorem body_buf_new_spec (MAX_BODY : Usize) :
    codec.Xcdr2BodyBuf.impl.new MAX_BODY ⦃ r =>
      r.len.val = 0 ∧ octets r.bytes.val = List.replicate MAX_BODY.val 0 ∧
      activeBytes r = [] ∧ BodyBufOK r ⦄ := by
  simp only [codec.Xcdr2BodyBuf.impl.new, WP.spec_ok, BodyBufOK, activeBytes, Array.repeat_val,
    octets_replicate]
  exact ⟨rfl, trivial, by simp, Nat.zero_le _⟩

@[step]
theorem body_buf_default_spec (MAX_BODY : Usize) :
    codec.Xcdr2BodyBuf.Insts.CoreDefaultDefault.default MAX_BODY ⦃ r =>
      r.len.val = 0 ∧ octets r.bytes.val = List.replicate MAX_BODY.val 0 ∧
      activeBytes r = [] ∧ BodyBufOK r ⦄ :=
  body_buf_new_spec MAX_BODY

@[step]
theorem body_buf_len_spec {MAX_BODY : Usize} (b : codec.Xcdr2BodyBuf MAX_BODY) :
    codec.Xcdr2BodyBuf.impl.len b ⦃ r => r = b.len ⦄ := by
  simp [codec.Xcdr2BodyBuf.impl.len]

@[step]
theorem body_buf_is_empty_spec {MAX_BODY : Usize} (b : codec.Xcdr2BodyBuf MAX_BODY) :
    codec.Xcdr2BodyBuf.impl.is_empty b ⦃ r => (r = true ↔ b.len.val = 0) ⦄ := by
  unfold codec.Xcdr2BodyBuf.impl.is_empty
  simp only [WP.spec_ok, decide_eq_true_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩

@[step]
theorem body_buf_as_bytes_spec {MAX_BODY : Usize} (b : codec.Xcdr2BodyBuf MAX_BODY)
    (hb : BodyBufOK b) :
    codec.Xcdr2BodyBuf.impl.as_bytes b ⦃ r =>
      absBytes r = activeBytes b ∧ r.length = b.len.val ⦄ := by
  unfold codec.Xcdr2BodyBuf.impl.as_bytes
  simp only [lift, bind_ok, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get]
  have hlen : (Array.to_slice b.bytes).length = MAX_BODY.val := by simp [Array.to_slice]
  rw [ite_eq_left (by rw [hlen]; exact hb)]
  simp only [bind_ok, WP.spec_ok]
  constructor
  · simp [absBytes, activeBytes, Array.to_slice, octets, List.slice, List.map_take]
  · simp [Slice.length, Array.to_slice]
    unfold BodyBufOK at hb
    omega

@[step]
theorem body_buf_clear_spec {MAX_BODY : Usize} (b : codec.Xcdr2BodyBuf MAX_BODY) :
    codec.Xcdr2BodyBuf.impl.clear b ⦃ r =>
      r.len.val = 0 ∧ octets r.bytes.val = List.replicate MAX_BODY.val 0 ∧
      activeBytes r = [] ∧ BodyBufOK r ⦄ := by
  unfold codec.Xcdr2BodyBuf.impl.clear
  simp only [lift, Array.to_slice_mut, bind_ok]
  apply WP.spec_bind (core.slice.Slice.fill.spec core.clone.CloneU8 (Array.to_slice b.bytes) 0#u8 (by
    simp [core.clone.impls.CloneU8.clone]))
  intro s1 ⟨hs1len, hs1val⟩
  have hsl : s1.val.length = MAX_BODY.val := by
    have h1 : s1.length = (Array.to_slice b.bytes).length := hs1len
    simpa [Slice.length, Array.to_slice] using h1
  simp only [WP.spec_ok, Array.from_slice_val _ _ hsl, BodyBufOK, activeBytes]
  refine ⟨rfl, ?_, ?_, Nat.zero_le _⟩
  · rw [hs1val, octets_replicate]; simp [Array.to_slice]
  · simp

theorem body_buf_clone_spec {MAX_BODY : Usize} (b : codec.Xcdr2BodyBuf MAX_BODY) :
    codec.Xcdr2BodyBuf.Insts.CoreCloneClone.clone b ⦃ r => r = b ⦄ := by
  unfold codec.Xcdr2BodyBuf.Insts.CoreCloneClone.clone
  apply WP.spec_bind (core.array.CloneArray.clone_spec core.clone.CloneU8 b.bytes (by
    intro x _; simp [core.clone.impls.CloneU8.clone]))
  intro a ha
  subst ha
  simp [lift, core.clone.impls.CloneUsize.clone]

theorem body_buf_eq_spec {MAX_BODY : Usize} (a b : codec.Xcdr2BodyBuf MAX_BODY)
    (ha : BodyBufOK a) (hb : BodyBufOK b) :
    codec.Xcdr2BodyBuf.Insts.CoreCmpPartialEqXcdr2BodyBuf.eq a b ⦃ r =>
      (r = true ↔ a.len = b.len ∧ activeBytes a = activeBytes b) ⦄ := by
  unfold codec.Xcdr2BodyBuf.Insts.CoreCmpPartialEqXcdr2BodyBuf.eq
  by_cases hlen : a.len = b.len
  · rw [ite_eq_left hlen]
    apply WP.spec_bind (body_buf_as_bytes_spec a ha)
    rintro sa ⟨hsa, _⟩
    apply WP.spec_bind (body_buf_as_bytes_spec b hb)
    rintro sb ⟨hsb, _⟩
    apply WP.spec_mono (label_eq_spec sa sb)
    intro r hr
    subst hr
    simp only [decide_eq_true_eq]
    constructor
    · intro h; subst h; exact ⟨hlen, hsa.symm.trans hsb⟩
    · intro ⟨_, h⟩
      apply Slice.ext
      apply octets_inj
      exact hsa.trans (h.trans hsb.symm)
  · rw [ite_eq_right hlen]
    apply (WP.spec_ok _).mpr
    exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h.1 hlen⟩

/-! ## `BodyPack` -/

/-- `BodyPack::write` places member `i` at its body offset (offset 0) inside a zeroed buffer. -/
theorem body_pack_write_spec (fields : Slice primitive.Xcdr2Field) (values : Slice (Slice U8))
    (i : Usize) (c : U64) (out : Slice U8) (A B : Bytes) (m : Nat)
    (hin : i.val < fields.val.length) (hin' : i.val < values.val.length)
    (hsz : Sized (absField fields.val[i.val]))
    (hvb : validBits (absField fields.val[i.val]) (absBytes values.val[i.val]) = true)
    (hc : c.val + bodyLength (8 + c.val) (absSchema [fields.val[i.val]]) < 2 ^ 32)
    (hA : A.length = c.val)
    (hm : bodyLength (8 + c.val) (absSchema [fields.val[i.val]]) ≤ m)
    (hout : octets out.val = A ++ List.replicate m 0 ++ B) :
    codec.BodyPack.Insts.Up_wire_xcdrv2WalkMemberWrite.write ⟨fields, values⟩ i c out ⦃ r =>
      r.1.val = c.val + bodyLength (8 + c.val) (absSchema [fields.val[i.val]]) ∧
      octets r.2.val = A ++ pack (8 + c.val) (absSchema [fields.val[i.val]])
          (absValue [values.val[i.val]]) ++
        List.replicate (m - bodyLength (8 + c.val) (absSchema [fields.val[i.val]])) 0 ++ B ⦄ := by
  unfold codec.BodyPack.Insts.Up_wire_xcdrv2WalkMemberWrite.write
  rw [get_usize_eq, List.getElem?_eq_getElem hin, get_usize_eq, List.getElem?_eq_getElem hin']
  simp only [bind_ok]
  set f := fields.val[i.val]
  set v := values.val[i.val]
  have hone : bodyLength (8 + c.val) (absSchema [f]) =
      gap (8 + c.val) (absField f) + size (absField f) := by
    simp only [absSchema, List.map_cons, List.map_nil, bodyLength]; omega
  rw [hone] at hc hm ⊢
  have hvl : v.length = size (absField f) := by
    have : (absBytes v).length = size (absField f) := by
      simpa [validBits] using (Bool.and_eq_true _ _).mp hvb |>.1
    simpa using this
  have hvo : (octets v.val).length = size (absField f) := by
    rw [← absBytes_length v] at hvl; exact hvl
  step with placement_spec as ⟨o, ho⟩
  cases o with
  | none => exfalso; exact ho ⟨by omega, hsz⟩
  | some p =>
    obtain ⟨a, b⟩ := p
    obtain ⟨_, _, ha, hb⟩ := ho
    simp only [uncurry_apply_pair]
    have hfit : a.val + v.length ≤ out.length := by
      have : out.length = A.length + m + B.length := by
        have := congrArg List.length hout; simp at this; simp [Slice.length]; omega
      rw [ha, hvl, this, hA]
      omega
    apply WP.spec_bind (place_spec out a v hfit)
    intro out1 hout1
    simp only [WP.spec_ok]
    refine ⟨by omega, ?_⟩
    have ha' : a.val = A.length + gap (8 + c.val) (absField f) := by omega
    rw [hout1, octets_setSlice, hout, ha',
      setSlice_zeros _ _ _ _ _ _ (by rw [hvo]; omega), hvo]
    simp only [absSchema, absValue, List.map_cons, List.map_nil, pack_cons, pack, List.append_nil,
      List.append_assoc]
    rw [show m - gap (8 + c.val) (absField f) - size (absField f) =
      m - (gap (8 + c.val) (absField f) + size (absField f)) by omega]
    rfl

/-- Writing all members with `BodyPack` into a zeroed body buffer yields `pack 8`. -/
theorem body_pack_members_spec (fields : Slice primitive.Xcdr2Field) (values : Slice (Slice U8)) :
    ∀ (t : Nat) (i : Usize) (c : U64) (out : Slice U8) (A B : Bytes) (m : Nat),
      fields.length - i.val = t → fields.length = values.length →
      AdmitsAll (fields.val.drop i.val) (values.val.drop i.val) →
      c.val + bodyLength (8 + c.val) (absSchema (fields.val.drop i.val)) < 2 ^ 32 →
      A.length = c.val →
      bodyLength (8 + c.val) (absSchema (fields.val.drop i.val)) ≤ m →
      octets out.val = A ++ List.replicate m 0 ++ B →
      walk.write_members_loop codec.BodyPack.Insts.Up_wire_xcdrv2WalkMemberWrite
        ⟨fields, values⟩ (Slice.len fields) out i c ⦃ r =>
        octets r.val = A ++ pack (8 + c.val) (absSchema (fields.val.drop i.val))
          (absValue (values.val.drop i.val)) ++
          List.replicate (m - bodyLength (8 + c.val) (absSchema (fields.val.drop i.val))) 0 ++ B ⦄ := by
  have hl : (Slice.len fields).val = fields.val.length := by simp
  have hfl : fields.length = fields.val.length := rfl
  have hvl : values.length = values.val.length := rfl
  intro t
  induction t with
  | zero =>
    intro i c out A B m ht hlen hadm hc hA hm hout
    rw [write_end _ _ _ _ _ _ (by omega)]
    simp only [WP.spec_ok, List.drop_eq_nil_of_le (show fields.val.length ≤ i.val by omega),
      absSchema, List.map_nil, pack, bodyLength, Nat.sub_zero, List.append_nil, hout]
  | succ t ih =>
    intro i c out A B m ht hlen hadm hc hA hm hout
    have hlt : i.val < fields.val.length := by omega
    have hlt' : i.val < values.val.length := by omega
    rw [write_next _ _ _ _ _ _ (by omega)]
    rw [drop_cons _ _ hlt] at hadm hc hm ⊢
    rw [drop_cons _ _ hlt'] at hadm ⊢
    simp only [AdmitsAll] at hadm
    obtain ⟨⟨hsz, hvb⟩, hrest⟩ := hadm
    set f := fields.val[i.val] with hf
    set v := values.val[i.val] with hv
    have hone : bodyLength (8 + c.val) (absSchema [f]) =
        gap (8 + c.val) (absField f) + size (absField f) := by
      simp only [absSchema, List.map_cons, List.map_nil, bodyLength]; omega
    have hvlen : (absBytes v).length = size (absField f) := by
      simpa [validBits] using (Bool.and_eq_true _ _).mp hvb |>.1
    simp only [absSchema_cons, bodyLength_cons] at hc hm
    apply WP.spec_bind (body_pack_write_spec fields values i c out A B m hlt hlt' hsz hvb
      (by rw [hone]; omega) hA (by rw [hone]; omega) hout)
    rintro ⟨d, out1⟩ ⟨hd, hout1⟩
    simp only [hone, ← hf, ← hv] at hd hout1
    simp only [uncurry_apply_pair]
    have hj := usize_succ i (n := fields.length) (by omega) (slice_len_le_max fields)
    have hpos : 8 + d.val = 8 + c.val + (gap (8 + c.val) (absField f) + size (absField f)) := by
      omega
    have hp1 : pack (8 + c.val) (absSchema [f]) (absValue [v]) =
        List.replicate (gap (8 + c.val) (absField f)) 0 ++ absBytes v := by
      simp only [absSchema, absValue, List.map_cons, List.map_nil, pack_cons, pack, List.append_nil]
    rw [hp1] at hout1
    have h := ih (core.num.Usize.wrapping_add i 1#usize) d out1
      (A ++ (List.replicate (gap (8 + c.val) (absField f)) 0 ++ absBytes v)) B
      (m - (gap (8 + c.val) (absField f) + size (absField f)))
      (by rw [hj]; omega) hlen (by rw [hj]; exact hrest) (by rw [hj, hpos]; omega)
      (by simp only [List.length_append, List.length_replicate, hvlen, hA]; omega)
      (by rw [hj, hpos]; omega) hout1
    apply WP.spec_mono h
    intro r hr
    rw [hr, hj, hpos]
    simp only [absSchema_cons, absValue_cons, pack_cons, bodyLength_cons, List.append_assoc]
    rw [Nat.sub_sub]

/-! ## `Xcdr2Codec` and `up_core::WireCodec` -/

/-- Invariant of every `Xcdr2Codec` constructed by `Xcdr2Codec::new`. -/
def CodecOK {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY) (limit : Nat) : Prop :=
  WireOK c.wire limit ∧ Rpc.isPrivateId c.format.val = true ∧
    bodyLength 8 (absSchema c.wire.members.val) ≤ MAX_BODY.val

@[step]
theorem xcdr2_codec_new_spec (MAX_BODY : Usize) (wire : codec.Xcdr2Wire)
    (format : up_core.frame.WireFormatId) (limit : Nat) (hw : WireOK wire limit) :
    codec.Xcdr2Codec.impl.new MAX_BODY wire format ⦃ r =>
      match r with
      | .Ok c => c.wire = wire ∧ c.format = format ∧ CodecOK c limit ∧
          Rpc.isPrivateId format.val = true ∧
          bodyLength 8 (absSchema wire.members.val) ≤ MAX_BODY.val
      | .Err code => code.raw ≠ 0#i32 ∧
          if Rpc.isPrivateId format.val = false then
            code.raw.val = (UCode.invalidArgument.toNat : Int)
          else
            MAX_BODY.val < bodyLength 8 (absSchema wire.members.val) ∧
            code.raw.val = (UCode.outOfRange.toNat : Int) ⦄ := by
  unfold codec.Xcdr2Codec.impl.new
  have hmin : codec.XCDR2_FORMAT_ID_MIN.val = 0xf000 := by simp [codec.XCDR2_FORMAT_ID_MIN]
  have hmax : codec.XCDR2_FORMAT_ID_MAX.val = 0xfffe := by simp [codec.XCDR2_FORMAT_ID_MAX]
  by_cases hlt : format < codec.XCDR2_FORMAT_ID_MIN
  · simp only [hlt, ↓reduceIte]
    step with up_core_invalid_argument_spec as ⟨uc, _, hraw, hne⟩
    have hpriv : Rpc.isPrivateId format.val = false := by
      unfold Rpc.isPrivateId; simp only [decide_eq_false_iff_not]; scalar_tac
    simp [hpriv, hraw, hne]
  · simp only [hlt, ↓reduceIte]
    by_cases hgt : format > codec.XCDR2_FORMAT_ID_MAX
    · simp only [hgt, ↓reduceIte]
      step with up_core_invalid_argument_spec as ⟨uc, _, hraw, hne⟩
      have hpriv : Rpc.isPrivateId format.val = false := by
        unfold Rpc.isPrivateId; simp only [decide_eq_false_iff_not]; scalar_tac
      simp [hpriv, hraw, hne]
    · simp only [hgt, ↓reduceIte]
      have hpriv : Rpc.isPrivateId format.val = true := by
        unfold Rpc.isPrivateId; simp only [decide_eq_true_eq]; scalar_tac
      step with size_class_body_length_spec as ⟨bl, hbl⟩
      step with usize_to_u64_spec as ⟨cap64, hcap64⟩
      have hblv : bl.val = bodyLength 8 (absSchema wire.members.val) := by rw [hbl, hw.2.1]
      by_cases hbig : bl > cap64
      · simp only [hbig, ↓reduceIte]
        step with up_core_out_of_range_spec as ⟨uc, _, hraw, hne⟩
        have hltcap : MAX_BODY.val < bodyLength 8 (absSchema wire.members.val) := by
          rw [← hblv, ← hcap64]; scalar_tac
        simp [hpriv, hraw, hne, hltcap]
      · simp only [hbig, ↓reduceIte, WP.spec_ok]
        have hlecap : bodyLength 8 (absSchema wire.members.val) ≤ MAX_BODY.val := by
          rw [← hblv, ← hcap64]; scalar_tac
        exact ⟨trivial, trivial, ⟨hw, hpriv, hlecap⟩, hpriv, hlecap⟩

@[step]
theorem xcdr2_codec_wire_spec {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY) :
    codec.Xcdr2Codec.impl.wire c ⦃ r => r = c.wire ⦄ := by
  simp [codec.Xcdr2Codec.impl.wire]

@[step]
theorem xcdr2_codec_format_spec {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY) :
    codec.Xcdr2Codec.impl.format c ⦃ r => r = c.format ⦄ := by
  simp [codec.Xcdr2Codec.impl.format]

theorem xcdr2_codec_clone_spec {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY) :
    codec.Xcdr2Codec.Insts.CoreCloneClone.clone c ⦃ r => r = c ⦄ := by
  simp [codec.Xcdr2Codec.Insts.CoreCloneClone.clone]

/-- Packed bytes of well-formed values pass `zeroGaps` and `scan`. -/
theorem pack_zeroGaps_scan : ∀ (p : Nat) (s : Schema) (v : Value),
    wellFormed s v = true →
    zeroGaps p s (pack p s v) = true ∧ scan p s (pack p s v) = true
  | _, [], [], _ => by simp [zeroGaps, scan]
  | _, [], _ :: _, h => by simp [wellFormed] at h
  | _, _ :: _, [], h => by simp [wellFormed] at h
  | p, f :: fs, b :: bs, h => by
    simp only [wellFormed, Bool.and_eq_true] at h
    obtain ⟨hvb, hwf⟩ := h
    have hblen : b.length = size f := by
      simpa [validBits] using (Bool.and_eq_true _ _).mp hvb |>.1
    have hbool : (decide (f.kind ≠ .boolean) || b.all (fun x => x == 0 || x == 1)) = true := by
      simpa [validBits] using (Bool.and_eq_true _ _).mp hvb |>.2
    have ih := pack_zeroGaps_scan (p + (gap p f + size f)) fs bs hwf
    rw [pack_cons, zeroGaps, scan]
    have htake : ((List.replicate (gap p f) (0 : Octet) ++ (b ++ pack (p + (gap p f + size f)) fs bs)).take
        (gap p f)) = List.replicate (gap p f) 0 := by
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hdrop1 : ((List.replicate (gap p f) (0 : Octet) ++ (b ++ pack (p + (gap p f + size f)) fs bs)).drop
        (gap p f)) = b ++ pack (p + (gap p f + size f)) fs bs := by
      rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp), List.nil_append]
    have hdrop2 : ((List.replicate (gap p f) (0 : Octet) ++ (b ++ pack (p + (gap p f + size f)) fs bs)).drop
        (gap p f + size f)) = pack (p + (gap p f + size f)) fs bs := by
      rw [← List.drop_drop, hdrop1, List.drop_append_of_le_length (by omega),
        List.drop_of_length_le (by omega), List.nil_append]
    have hbr : boolRun (size f) (b ++ pack (p + (gap p f + size f)) fs bs) =
        b.all (fun x => x == 0 || x == 1) := by
      rw [boolRun_eq (size f) _ (by simp [hblen]),
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    rw [htake, hdrop1, hdrop2, hbr]
    refine ⟨?_, ?_⟩
    · simp [ih.1]
    · rw [hbool, ih.2]; rfl

/-- `Xcdr2Codec::pack` packs well-formed values into `out` with zero gaps and zeroed tail. -/
@[step]
theorem xcdr2_codec_pack_spec {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY) (limit : Nat)
    (hc : CodecOK c limit) (values : Slice (Slice U8)) (out : codec.Xcdr2BodyBuf MAX_BODY) :
    codec.Xcdr2Codec.impl.pack c values out ⦃ p =>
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
      | .Err _ => False ⦄ := by
  obtain ⟨⟨hv, hbody, _⟩, _, hcap⟩ := hc
  obtain ⟨_, _, hn, _, hsz⟩ := validSchema_facts hv
  set fields := c.wire.members with hfields
  set s := absSchema fields.val with hs
  have h0 : ((0#usize : Usize).val) = 0 := by simp
  have hsz' : ∀ f ∈ fields.val, Sized (absField f) := fun f hf =>
    hsz _ (by rw [hs]; exact List.mem_map.mpr ⟨f, hf, rfl⟩)
  unfold codec.Xcdr2Codec.impl.pack
  rw [← hfields]
  by_cases hlen : fields.length = values.length
  · have hne : (Slice.len fields != Slice.len values) = false := by
      simp only [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq; simpa using hlen
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hlen' : s.length = (absValue values.val).length := by
      simpa [hs, absSchema, absValue, Slice.length] using hlen
    apply WP.spec_bind (member_values_walk_spec fields values 0#u64 hlen fields.length 0#usize
      (by simp))
    intro r hr
    rw [h0, List.drop_zero, List.drop_zero, ← hs] at hr
    have hwf : AdmitsAll fields.val values.val ↔ wellFormed s (absValue values.val) = true := by
      rw [admitsAll_iff]; exact ⟨fun h => h.2, fun h => ⟨hsz', h⟩⟩
    have hfi := firstInvalid_none 0 fields.val values.val hlen
    rw [← hs] at hfi
    cases hbad : firstInvalid 0 s (absValue values.val) with
    | some k =>
      rw [hbad] at hr
      obtain ⟨j, hjk, rfl⟩ := hr
      apply (WP.spec_ok _).mpr
      exact ⟨hlen', by rw [hjk], rfl⟩
    | none =>
      rw [hbad] at hr
      subst hr
      simp only
      have hadm := hfi.mp hbad
      have hwfs := hwf.mp hadm
      have hP := pack_length 8 s _ hwfs
      step with size_class_body_length_spec as ⟨bl, hbl⟩
      have hblv : bl.val = bodyLength 8 s := by rw [hbl, hbody]
      apply WP.spec_bind (u64_to_usize_small_spec bl (by rw [hblv]; exact hn))
      rintro _ ⟨body_len, rfl, hblen⟩
      have hnotgt : ¬ body_len > MAX_BODY := by
        have : body_len.val ≤ MAX_BODY.val := by rw [hblen, hblv]; exact hcap
        scalar_tac
      simp only [hnotgt, ↓reduceIte, lift, Array.to_slice_mut, bind_ok]
      apply WP.spec_bind (core.slice.Slice.fill.spec core.clone.CloneU8
        (Array.to_slice out.bytes) 0#u8 (by simp [core.clone.impls.CloneU8.clone]))
      intro st1 ⟨hst1len, hst1val⟩
      have hst1cap : st1.length = MAX_BODY.val := by
        have : st1.length = (Array.to_slice out.bytes).length := hst1len
        simpa [Array.to_slice] using this
      have hoct1 : octets st1.val = [] ++ List.replicate MAX_BODY.val 0 ++ [] := by
        rw [hst1val, octets_replicate]; simp [Array.to_slice]
      apply WP.spec_bind (body_pack_members_spec fields values fields.length 0#usize 0#u64 st1
        [] [] MAX_BODY.val (by simp) hlen
        (by rw [h0, List.drop_zero, List.drop_zero]; exact hadm)
        (by rw [h0, List.drop_zero]; simp; rw [← hs]; exact hn)
        rfl
        (by rw [h0, List.drop_zero]; simp; rw [← hs]; exact hcap) hoct1)
      intro st2 hst2
      rw [h0, List.drop_zero, List.drop_zero, show ((0#u64 : U64).val) = 0 by simp,
        Nat.add_zero, List.nil_append, List.append_nil, ← hs] at hst2
      have hst2len : st2.val.length = MAX_BODY.val := by
        have := congrArg List.length hst2
        simp only [octets_length, List.length_append, List.length_replicate, hP] at this
        omega
      simp only [WP.spec_ok, BodyBufOK, activeBytes, Array.from_slice_val _ _ hst2len]
      refine ⟨hwfs, by rw [hblen, hblv]; exact hcap, by rw [hblen, hblv], ?_, hst2⟩
      rw [hst2, hblen, hblv, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
  · have hne : (Slice.len fields != Slice.len values) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h; apply hlen; simpa using congrArg UScalar.val h
    simp only [hne, ↓reduceIte, WP.spec_ok]
    exact ⟨by simpa [hs, absSchema, absValue, Slice.length] using hlen, trivial⟩

/-- `Xcdr2Codec::view` validates length, zero alignment gaps and Booleans, returning a `BodyOK`
view bound to `c.wire`. -/
@[step]
theorem xcdr2_codec_view_spec {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY) (limit : Nat)
    (hc : CodecOK c limit) (body : codec.Xcdr2BodyBuf MAX_BODY) :
    codec.Xcdr2Codec.impl.view c body ⦃ r =>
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
          scanRefusal 8 (absSchema c.wire.members.val) (activeBytes body) = some e ⦄ := by
  have hwire : WireOK c.wire limit := hc.1
  obtain ⟨hv, hbody, _⟩ := hc.1
  obtain ⟨_, _, hn, _, hsz⟩ := validSchema_facts hv
  set fields := c.wire.members with hfields
  set s := absSchema fields.val with hs
  unfold codec.Xcdr2Codec.impl.view
  rw [← hfields]
  step with usize_to_u64_spec as ⟨len64, hlen64⟩
  step with size_class_body_length_spec as ⟨bl, hbl⟩
  have hblv : bl.val = bodyLength 8 s := by rw [hbl, hbody]
  by_cases hlen : body.len.val = bodyLength 8 s
  · have hne : (len64 != bl) = false := by
      simp only [bne_eq_false_iff_eq]
      apply UScalar.eq_of_val_eq
      rw [hlen64, hblv, hlen]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, core.slice.Slice.get,
      core.slice.index.SliceIndexRangeToUsizeSlice.get]
    have hcaplen : (Array.to_slice body.bytes).length = MAX_BODY.val := by simp [Array.to_slice]
    by_cases hfit : body.len.val ≤ MAX_BODY.val
    · rw [ite_eq_left (by rw [hcaplen]; exact hfit)]
      simp only [bind_ok]
      set octSlice : Slice U8 :=
        Slice.from ((Array.to_slice body.bytes).val.slice 0 body.len.val)
          (by scalar_tac) with hoctDef
      have hoctAbs : absBytes octSlice = activeBytes body := by
        simp [hoctDef, absBytes, activeBytes, Array.to_slice, octets, List.slice, List.map_take]
      have hoctLen : octSlice.length = bodyLength 8 s := by
        have := congrArg List.length hoctAbs
        rw [absBytes_length, activeBytes, List.length_take, octets_length] at this
        have hbl : body.bytes.val.length = MAX_BODY.val := by simp
        rw [hbl] at this
        omega
      have h0u : ((0#usize : Usize).val) = 0 := by simp
      have h0v : ((0#u64 : U64).val) = 0 := by simp
      apply WP.spec_bind (scan_walk_spec fields octSlice fields.length 0#usize 0#u64
        (by simp) (by rw [h0u, List.drop_zero]; exact hsz)
        (by rw [h0u, h0v, List.drop_zero]; simpa using hn)
        (by rw [h0u, h0v, List.drop_zero, hoctLen, ← hs]; simp))
      intro r hr
      rw [h0u, h0v, List.drop_zero, List.drop_zero, Nat.add_zero, ← hs, hoctAbs] at hr
      cases hsr : scanRefusal 8 s (activeBytes body) with
      | none =>
        rw [hsr] at hr
        obtain ⟨_, rfl⟩ := hr
        obtain ⟨hzg, hsc⟩ := (scanRefusal_none 8 s (activeBytes body)).mp hsr
        simp only [WP.spec_ok]
        refine ⟨hfit, hlen, trivial, ⟨hwire, hoctLen, ?_, ?_⟩, hoctAbs, trivial⟩
        · show scan 8 s (absBytes octSlice) = true; rw [hoctAbs]; exact hsc
        · show zeroGaps 8 s (absBytes octSlice) = true; rw [hoctAbs]; exact hzg
      | some e =>
        rw [hsr] at hr
        subst hr
        cases e with
        | LengthMismatch =>
          exfalso
          have hno : ∀ (p : Nat) (sch : Schema) (bs : Bytes),
              scanRefusal p sch bs ≠ some .LengthMismatch := by
            intro p sch bs
            induction sch generalizing p bs with
            | nil => simp [scanRefusal]
            | cons f fs ih =>
              unfold scanRefusal
              split_ifs
              · simp
              · simp
              · exact ih _ _
          exact hno 8 s (activeBytes body) hsr
        | _ =>
          simp only [WP.spec_ok]
          exact ⟨hfit, hlen, trivial⟩
    · rw [ite_eq_right (by rw [hcaplen]; exact hfit)]
      simp only [bind_ok, WP.spec_ok]
      right; omega
  · have hne : (len64 != bl) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h; apply hlen
      have := congrArg UScalar.val h
      rw [hlen64, hblv] at this
      exact this
    simp only [hne, ↓reduceIte, WP.spec_ok]
    left; exact hlen

/-- `WireCodec::wire_format` returns the validated private-use identifier. -/
@[step]
theorem wire_codec_wire_format_spec {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY)
    (limit : Nat) (hc : CodecOK c limit) :
    codec.Xcdr2Codec.Insts.Up_coreWireWireCodecXcdr2BodyBuf.wire_format c ⦃ r =>
      r = c.format ∧ Rpc.isPrivateId r.val = true ⦄ := by
  simp [codec.Xcdr2Codec.Insts.Up_coreWireWireCodecXcdr2BodyBuf.wire_format, hc.2.1]

/-- `WireCodec::encode` frames a validated `Xcdr2BodyBuf` into `out` matching `XCDR2.frame`,
leaving trailing bytes untouched on success and all of `out` untouched on refusal. -/
@[step]
theorem wire_codec_encode_spec {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY) (limit : Nat)
    (hc : CodecOK c limit) (msg : codec.Xcdr2BodyBuf MAX_BODY) (out : Slice U8) :
    codec.Xcdr2Codec.Insts.Up_coreWireWireCodecXcdr2BodyBuf.encode c msg out ⦃ p =>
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
            code.raw.val = (UCode.invalidArgument.toNat : Int)) ⦄ := by
  have hcodec := hc
  obtain ⟨⟨hv, hbody, hext⟩, _, _⟩ := hc
  obtain ⟨_, _, hn, _, _⟩ := validSchema_facts hv
  set s := absSchema c.wire.members.val with hs
  unfold codec.Xcdr2Codec.Insts.Up_coreWireWireCodecXcdr2BodyBuf.encode
  apply WP.spec_bind (xcdr2_codec_view_spec c limit hcodec msg)
  intro r hr
  cases r with
  | Err err =>
    step with xcdr2_error_to_status_code_spec as ⟨uc, huc, hne⟩
    have hnot : ¬ (BodyBufOK msg ∧ msg.len.val = bodyLength 8 s ∧
        scanRefusal 8 s (activeBytes msg) = none) := by
      rintro ⟨h1, h2, h3⟩
      cases err with
      | LengthMismatch =>
        rcases hr with h | h
        · exact h h2
        · unfold BodyBufOK at h1; omega
      | _ =>
        have hsr := hr.2.2
        rw [h3] at hsr
        cases hsr
    have hnotOts : err ≠ .OutputTooSmall := by
      intro h; subst h
      have hno : ∀ (p : Nat) (sch : Schema) (bs : Bytes),
          scanRefusal p sch bs ≠ some .OutputTooSmall := by
        intro p sch bs
        induction sch generalizing p bs with
        | nil => simp [scanRefusal]
        | cons f fs ih =>
          unfold scanRefusal; split_ifs <;> simp [ih]
      exact hno 8 s (activeBytes msg) hr.2.2
    have hcode : uc.raw.val = (UCode.invalidArgument.toNat : Int) := by
      rw [huc]
      cases err <;> first | exact absurd rfl hnotOts | rfl
    exact ⟨hne, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hnot, fun _ => hcode⟩
  | Ok db =>
    obtain ⟨hbuf, hmlen, hdbw, hdbok, hdbabs, hsr⟩ := hr
    have hvalid : BodyBufOK msg ∧ msg.len.val = bodyLength 8 s ∧
        scanRefusal 8 s (activeBytes msg) = none := ⟨hbuf, hmlen, hsr⟩
    have hactLen : (activeBytes msg).length = bodyLength 8 s := by
      rw [← hdbabs, absBytes_length, hdbok.2.1, hdbw]
    have hflen : (frame (activeBytes msg)).length = extent s := by
      rw [frame_length, hactLen, extent]
    step with size_class_extent_spec as ⟨x, hx⟩
    have hxv : x.val = extent s := by rw [hx, hext]
    apply WP.spec_bind (u64_to_usize_spec x)
    intro olen holen
    cases olen with
    | none =>
      step with up_core_out_of_range_spec as ⟨uc, _, hraw, hne⟩
      have hmax := slice_len_le_max out
      exact ⟨hne, fun _ _ _ => ⟨by omega, hraw⟩, fun h => absurd hvalid h⟩
    | some length =>
      simp only at holen
      by_cases hgt : length > Slice.len out
      · simp only [hgt, ↓reduceIte]
        step with up_core_out_of_range_spec as ⟨uc, _, hraw, hne⟩
        have hlt : out.length < extent s := by
          have : (Slice.len out).val < length.val := by scalar_tac
          simp only [Slice.len_val] at this
          omega
        exact ⟨hne, fun _ _ _ => ⟨hlt, hraw⟩, fun h => absurd hvalid h⟩
      · simp only [hgt, ↓reduceIte]
        have hxle : x.val ≤ out.length := by
          have : length.val ≤ (Slice.len out).val := by scalar_tac
          simpa [holen] using this
        step with size_class_body_length_spec as ⟨bl, hbl⟩
        step with encoded_new_spec as ⟨oenc, hoenc⟩
        cases oenc with
        | none => exfalso; rw [hbl, hbody] at hoenc; omega
        | some enc =>
          obtain ⟨hblEnc, _⟩ := hoenc
          have hblv : enc.delimiter.val = bodyLength 8 s := by rw [hblEnc, hbl, hbody]
          simp only [core.slice.Slice.get_mut,
            core.slice.index.SliceIndexRangeToUsizeSlice.get_mut]
          rw [ite_eq_left (by rw [holen]; exact hxle)]
          simp only [bind_ok, uncurry_apply_pair]
          apply WP.spec_bind (core.slice.Slice.fill.spec core.clone.CloneU8 _ 0#u8 (by
            simp [core.clone.impls.CloneU8.clone]))
          intro frame1 ⟨hfl1, hfv1⟩
          have hfl1' : frame1.length = length.val := by
            rw [hfl1]; simp [Slice.length, holen]; omega
          simp only [hfl1', ↓reduceDIte]
          set out1 : Slice U8 := Slice.from (out.val.setSlice! 0 frame1.val) (by simp) with hout1
          have hext8 : 8 ≤ x.val := by rw [hxv, extent]; omega
          have hlen1 : out1.length = out.length := by simp [hout1, Slice.length]
          have hoct1 : octets out1.val = [] ++ List.replicate x.val 0 ++ octets (out.val.drop x.val) := by
            simp only [hout1, Slice.from_val]
            have hf1 : frame1.val.length = x.val := hfl1'.trans holen
            have hol : out.val.length = out.length := rfl
            rw [setSlice_eq _ _ _ (by rw [hf1]; omega), hfv1, octets_append, octets_append]
            simp [octets, Slice.length, holen, Nat.min_eq_left hxle]
          step with encoded_header_spec as ⟨hd, hhd, _⟩
          have hhead : octets hd.val = headerOctets (bodyLength 8 s) := by rw [hhd, hblv]
          have hh8 : (Array.to_slice hd).length = 8 := by simp [Array.to_slice]
          simp only [lift, bind_ok]
          apply WP.spec_bind (place_spec out1 0#u64 (Array.to_slice hd) (by
            rw [show ((0#u64 : U64).val) = 0 by simp, hh8, hlen1]; omega))
          intro out2 hout2
          have hlen2 : out2.length = out.length := by
            have := congrArg List.length hout2
            simp only [List.length_setSlice!] at this
            simpa [Slice.length, hlen1] using this
          have hoct2 : octets out2.val = octets hd.val ++
              List.replicate (x.val - 8) 0 ++ octets (out.val.drop x.val) := by
            rw [hout2, octets_setSlice, hoct1]
            have := setSlice_zeros ([] : Bytes) (octets (out.val.drop x.val))
              (octets (Array.to_slice hd).val) 0 x.val 0 (by simp [Array.to_slice]; omega)
            simp only [List.length_nil, Nat.add_zero, List.replicate_zero, List.append_nil,
              List.nil_append] at this
            simp only [show ((0#u64 : U64).val) = 0 by simp, List.nil_append]
            rw [this]
            simp [Array.to_slice]
          simp only [codec.DecodedBody.impl.as_bytes, bind_ok]
          have hblDb : db.octets.length = bodyLength 8 s := by rw [hdbok.2.1, hdbw]
          have hfitBody : (8#u64 : U64).val + db.octets.length ≤ out2.length := by
            have : (8#u64 : U64).val = 8 := by simp
            rw [this, hblDb, hlen2]; rw [hxv, extent] at hxle; omega
          apply WP.spec_bind (place_spec out2 8#u64 db.octets hfitBody)
          intro out3 hout3
          have hlen3 : out3.length = out.length := by
            have := congrArg List.length hout3
            simp only [List.length_setSlice!] at this
            simpa [Slice.length, hlen2] using this
          apply (WP.spec_ok _).mpr
          refine ⟨hlen3, hbuf, hmlen, hsr, by rw [holen, hxv], by rw [holen, hxv, hflen], ?_⟩
          rw [hout3, octets_setSlice, hoct2, holen, hxv]
          have hhdLen : (octets hd.val).length = 8 := by rw [hhead]; simp [headerOctets, writeLE]
          have hset := setSlice_zeros (octets hd.val) (octets (out.val.drop (extent s)))
            (octets db.octets.val) 0 (extent s - 8) 0 (by
              rw [octets_length, Nat.zero_add]; change db.octets.length ≤ extent s - 8
              rw [hblDb, extent]; omega)
          simp only [Nat.add_zero, List.replicate_zero, List.append_nil, Nat.sub_zero] at hset
          rw [show ((8#u64 : U64).val) = (octets hd.val).length by rw [hhdLen]; rfl]
          rw [hset, hhead, show octets db.octets.val = activeBytes msg from hdbabs, frame_eq,
            hactLen, show extent s - 8 - bodyLength 8 s = padding (bodyLength 8 s) by
              simp [extent]; omega]
          simp [List.append_assoc]

/-- `WireCodec::decode_into` validates the entire XCDR2 frame via `Xcdr2Decoder::decode`, copies
the body into `out` with zeroed tail, and leaves `out` untouched on any refusal. -/
@[step]
theorem wire_codec_decode_into_spec {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY)
    (limit : Nat) (hc : CodecOK c limit) (bytes : Slice U8) (out : codec.Xcdr2BodyBuf MAX_BODY) :
    codec.Xcdr2Codec.Insts.Up_coreWireWireCodecXcdr2BodyBuf.decode_into c bytes out ⦃ p =>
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
            decode (single (absSchema c.wire.members.val) limit) (absBytes bytes) = none) ⦄ := by
  obtain ⟨hwire, _, hcap⟩ := hc
  set s := absSchema c.wire.members.val with hs
  unfold codec.Xcdr2Codec.Insts.Up_coreWireWireCodecXcdr2BodyBuf.decode_into
  step with wire_decoder_spec c.wire limit hwire as ⟨dec, hdecw, hdecok⟩
  apply WP.spec_bind (decode_spec dec limit hdecok bytes)
  intro r hr
  rw [hdecw] at hr
  cases r with
  | Err err =>
    step with xcdr2_error_to_status_code_spec as ⟨uc, huc, hne⟩
    have hnotOts : err ≠ .OutputTooSmall := by
      intro h; subst h
      have hno : decodeRefusal s (absBytes bytes) ≠ some .OutputTooSmall := by
        unfold decodeRefusal
        split_ifs <;> simp
        have hscan : ∀ (p : Nat) (sch : Schema) (bs : Bytes),
            scanRefusal p sch bs ≠ some .OutputTooSmall := by
          intro p sch bs
          induction sch generalizing p bs with
          | nil => simp [scanRefusal]
          | cons f fs ih => unfold scanRefusal; split_ifs <;> simp [ih]
        exact hscan 8 s (bodyBytes (absBytes bytes))
      exact hno hr.1
    have hcode : uc.raw.val = (UCode.invalidArgument.toNat : Int) := by
      rw [huc]
      cases err <;> first | exact absurd rfl hnotOts | rfl
    exact ⟨hne, hcode, ⟨err, hr.1⟩, hr.2⟩
  | Ok db =>
    obtain ⟨href, hcan, htr, hdbw, hdbok, hdbabs, hdec⟩ := hr
    simp only [codec.DecodedBody.impl.as_bytes, bind_ok]
    have hbl : db.octets.length = bodyLength 8 s := by rw [hdbok.2.1, hdbw]
    have hle : (Slice.len db.octets).val ≤ MAX_BODY.val := by rw [Slice.len_val, hbl]; exact hcap
    have hnotgt : ¬ Slice.len db.octets > MAX_BODY := by scalar_tac
    simp only [hnotgt, ↓reduceIte, lift, Array.to_slice_mut, bind_ok]
    apply WP.spec_bind (core.slice.Slice.fill.spec core.clone.CloneU8
      (Array.to_slice out.bytes) 0#u8 (by simp [core.clone.impls.CloneU8.clone]))
    intro st1 ⟨hst1len, hst1val⟩
    have hst1cap : st1.length = MAX_BODY.val := by
      have : st1.length = (Array.to_slice out.bytes).length := hst1len
      simpa [Array.to_slice] using this
    simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut]
    rw [ite_eq_left (by rw [hst1cap]; exact hle)]
    simp only [bind_ok, uncurry_apply_pair]
    unfold core.slice.Slice.copy_from_slice
    have hclen : (Slice.from (st1.val.slice 0 (Slice.len db.octets).val)
        (by scalar_tac)).len = db.octets.len := by
      apply UScalar.eq_of_val_eq
      simp only [Slice.len_val, Slice.length, Slice.from_val, List.slice_length]
      have hst1v : st1.val.length = MAX_BODY.val := hst1cap
      have hdbv : db.octets.val.length = bodyLength 8 s := hbl
      omega
    simp only [hclen, ↓reduceIte, bind_ok]
    have hlenEq : db.octets.val.length = (Slice.len db.octets).val := by simp
    simp only [Slice.length, hlenEq, ↓reduceDIte]
    have hresLen : (Slice.from (st1.val.setSlice! 0 db.octets.val)
        (by scalar_tac)).val.length = MAX_BODY.val := by
      simp only [Slice.from_val, List.length_setSlice!]; exact hst1cap
    simp only [WP.spec_ok, BodyBufOK, activeBytes, Array.from_slice_val _ _ hresLen,
      Slice.from_val]
    have hoctFinal : octets (st1.val.setSlice! 0 db.octets.val) =
        bodyBytes (absBytes bytes) ++ List.replicate (MAX_BODY.val - bodyLength 8 s) 0 := by
      have hst1v : st1.val = List.replicate MAX_BODY.val 0#u8 := by
        simpa [Array.to_slice] using hst1val
      rw [hst1v, setSlice_eq _ _ _ (by simp; rw [show db.octets.val.length = bodyLength 8 s from hbl]; exact hcap)]
      simp only [List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate, octets_append,
        octets_replicate]
      rw [show octets db.octets.val = bodyBytes (absBytes bytes) from hdbabs,
        show db.octets.val.length = bodyLength 8 s from hbl]
    refine ⟨href, hcan, htr, hle, by rw [Slice.len_val, hbl], ?_, hoctFinal, ?_⟩
    · rw [hoctFinal, Slice.len_val, hbl, List.take_append_of_le_length (by
          rw [← hdbabs, absBytes_length, hbl]),
        List.take_of_length_le (by rw [← hdbabs, absBytes_length, hbl])]
    · rw [hdec]; unfold memberViews; rw [hdbw, hdbabs]

/-- End-to-end `WireCodec` round-trip: packing well-formed values into `Xcdr2BodyBuf`, encoding
into a caller frame buffer via `WireCodec::encode`, decoding back into `Xcdr2BodyBuf` via
`WireCodec::decode_into`, and viewing via `Xcdr2Codec::view` produces the exact `XCDR2.encode`
frame, recovers the identical `Xcdr2BodyBuf`, and yields the spec's `XCDR2.decode` members. -/
theorem xcdr2_wire_codec_roundtrip {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY)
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
          some (memberViews db) := by
  set s := absSchema c.wire.members.val with hs
  have hlenv : s.length = (absValue values.val).length := wellFormed_length s _ hwf
  obtain ⟨⟨rp, packed⟩, hpack, hrp⟩ := ok_of_spec (xcdr2_codec_pack_spec c limit hc values buf0)
  cases rp with
  | Err err =>
    cases err with
    | ValueCount => exact absurd hlenv hrp.1
    | InvalidValue k =>
      have hsz := (validSchema_facts hc.1.1).2.2.2.2
      have hsz' : ∀ f ∈ c.wire.members.val, Sized (absField f) := fun f hf =>
        hsz _ (List.mem_map.mpr ⟨f, hf, rfl⟩)
      have hadm : AdmitsAll c.wire.members.val values.val := (admitsAll_iff _ _).mpr ⟨hsz', hwf⟩
      have hfi := (firstInvalid_none 0 c.wire.members.val values.val (by
        simpa [hs, absSchema, absValue, Slice.length] using hlenv)).mpr hadm
      have hbad := hrp.2.1
      rw [hfi] at hbad
      cases hbad
    | _ => exact hrp.elim
  | Ok u =>
    cases u
    obtain ⟨_, hpbok, hplen, hpact, hpoct⟩ := hrp
    have hzgsc := pack_zeroGaps_scan 8 s (absValue values.val) hwf
    have hsrp : scanRefusal 8 s (activeBytes packed) = none := by
      rw [hpact, scanRefusal_none]; exact hzgsc
    obtain ⟨⟨re, wireBuf⟩, henc, _, hre⟩ := ok_of_spec (wire_codec_encode_spec c limit hc packed out)
    cases re with
    | Err code =>
      have hvalid : BodyBufOK packed ∧ packed.len.val = bodyLength 8 s ∧
          scanRefusal 8 s (activeBytes packed) = none := ⟨hpbok, hplen, hsrp⟩
      exact absurd (hre.2.2.1 hvalid).1 (by rw [← hs]; omega)
    | Ok written =>
      obtain ⟨_, _, _, hwext, hwfl, hwoct⟩ := hre
      have htake : octets (wireBuf.val.take written.val) =
          frame (pack 8 s (absValue values.val)) := by
        rw [octets_take, hwoct,
          List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), hpact]
      have hencEq : encode limit s (absValue values.val) =
          some (octets (wireBuf.val.take written.val)) := by
        rw [htake, encode_some hc.1.1 hwf]
      have hPackLen : (pack 8 s (absValue values.val)).length = bodyLength 8 s :=
        pack_length 8 s _ hwf
      have hFrameOk : ∀ (fbytes : Bytes), fbytes = frame (pack 8 s (absValue values.val)) →
          canonicalOptions fbytes ∧ zeroTrailer fbytes = true ∧
          bodyBytes fbytes = pack 8 s (absValue values.val) ∧
          decode (single s limit) fbytes =
            some (extract 8 s.length s (pack 8 s (absValue values.val))) := by
        intro fbytes hf
        subst hf
        have hpad4 := padding_lt (bodyLength 8 s)
        have hbodyLt : bodyLength 8 s < 2 ^ 32 := (validSchema_facts hc.1.1).2.2.1
        have hdelim : delimiter (frame (pack 8 s (absValue values.val))) = bodyLength 8 s := by
          unfold delimiter frame
          simp only [List.drop_succ_cons, List.drop_zero, hPackLen]
          rw [List.take_append_of_le_length (by rw [writeLE_length]),
            List.take_of_length_le (by rw [writeLE_length]), readLE_writeLE 4 _ (by omega)]
        have hbb : bodyBytes (frame (pack 8 s (absValue values.val))) =
            pack 8 s (absValue values.val) := by
          unfold bodyBytes
          rw [hdelim]
          unfold frame
          have hdrop8 : (0 :: 9 :: 0 :: BitVec.ofNat 8 (padding (pack 8 s (absValue values.val)).length) ::
              (writeLE 4 (pack 8 s (absValue values.val)).length ++
                (pack 8 s (absValue values.val) ++ List.replicate (padding (pack 8 s (absValue values.val)).length) 0))).drop 8 =
              pack 8 s (absValue values.val) ++ List.replicate (padding (pack 8 s (absValue values.val)).length) 0 := by
            simp only [List.drop_succ_cons]
            rw [List.drop_append_of_le_length (by rw [writeLE_length]),
              List.drop_of_length_le (by rw [writeLE_length]), List.nil_append]
          rw [hdrop8, List.take_append_of_le_length (by omega),
            List.take_of_length_le (by omega)]
        have hcan : canonicalOptions (frame (pack 8 s (absValue values.val))) := by
          unfold canonicalOptions frame
          simp only [List.drop_succ_cons, hPackLen]
          refine ⟨rfl, ?_⟩
          change (BitVec.ofNat 8 (padding (bodyLength 8 s))).toNat < 4
          rw [BitVec.toNat_ofNat]
          omega
        have htr : zeroTrailer (frame (pack 8 s (absValue values.val))) = true := by
          unfold zeroTrailer
          rw [hdelim]
          have hdrop : (frame (pack 8 s (absValue values.val))).drop (8 + bodyLength 8 s) =
              List.replicate (padding (bodyLength 8 s)) 0 := by
            have hstep : ∀ l : Bytes, l.drop (8 + bodyLength 8 s) = (l.drop 8).drop (bodyLength 8 s) := by
              intro l; rw [List.drop_drop, Nat.add_comm]
            have h8 : (headerOctets (bodyLength 8 s)).length = 8 := by
              simp [headerOctets, writeLE_length]
            have hdropH : (headerOctets (bodyLength 8 s) ++
                (pack 8 s (absValue values.val) ++ List.replicate (padding (bodyLength 8 s)) 0)).drop 8 =
                pack 8 s (absValue values.val) ++ List.replicate (padding (bodyLength 8 s)) 0 := by
              rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
                List.nil_append]
            rw [hstep, frame_eq, hPackLen, hdropH,
              List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
              List.nil_append]
          rw [hdrop]
          simp
        have hdec : decode (single s limit) (frame (pack 8 s (absValue values.val))) =
            some (extract 8 s.length s (pack 8 s (absValue values.val))) := by
          rw [decode_single s limit hc.1.1]
          have hlenf : (frame (pack 8 s (absValue values.val))).length =
              8 + bodyLength 8 s + padding (bodyLength 8 s) := by
            rw [frame_length, hPackLen]
          have htrl : trailer (frame (pack 8 s (absValue values.val))) = padding (bodyLength 8 s) := by
            unfold trailer frame
            simp only [List.drop_succ_cons, hPackLen]
            change (BitVec.ofNat 8 (padding (bodyLength 8 s))).toNat % 4 = padding (bodyLength 8 s)
            rw [BitVec.toNat_ofNat]
            omega
          have hmod4 : (8 + bodyLength 8 s + padding (bodyLength 8 s)) % 4 = 0 := by
            unfold padding; omega
          have ht2 : (frame (pack 8 s (absValue values.val))).take 2 = [0, 9] := by
            simp [frame]
          have hge8 : ¬ (8 + bodyLength 8 s + padding (bodyLength 8 s) < 8) := by omega
          simp [hlenf, hge8, hdelim, htrl, hmod4, ht2, hbb, hzgsc.2]
        exact ⟨hcan, htr, hbb, hdec⟩
      obtain ⟨hcanF, htrF, hbbF, hdecF⟩ := hFrameOk _ rfl
      obtain ⟨rv, hview, hrv⟩ := ok_of_spec (xcdr2_codec_view_spec c limit hc packed)
      cases rv with
      | Err err =>
        exfalso
        cases err with
        | LengthMismatch =>
          rcases hrv with h | h
          · exact h hplen
          · unfold BodyBufOK at hpbok; omega
        | _ =>
          have hsr := hrv.2.2
          rw [hsrp] at hsr
          cases hsr
      | Ok db =>
        obtain ⟨_, _, hdbw, _, hdbabs, _⟩ := hrv
        refine ⟨packed, written, wireBuf, packed, db, hpack, henc, hwext, htake, hencEq, ?_⟩
        intro frameSlice hfs
        have hfsAbs : absBytes frameSlice = frame (pack 8 s (absValue values.val)) := by
          rw [absBytes, hfs, htake]
        obtain ⟨⟨rd, decoded⟩, hdecInto, hrd⟩ :=
          ok_of_spec (wire_codec_decode_into_spec c limit hc frameSlice buf1)
        cases rd with
        | Err code =>
          exfalso
          have hnone := hrd.2.2.2.2 (hfsAbs ▸ hcanF) (hfsAbs ▸ htrF)
            (by rw [hfsAbs, hbbF]; exact hzgsc.1)
          rw [hfsAbs, hdecF] at hnone
          cases hnone
        | Ok u =>
          cases u
          obtain ⟨_, _, _, _, hdlen, _, hdoct, _⟩ := hrd
          have hdecEq : decoded = packed := by
            cases decoded with
            | mk dbytes dlen =>
              cases packed with
              | mk pbytes plen =>
                have hl : dlen = plen := UScalar.eq_of_val_eq (hdlen.trans hplen.symm)
                have hlist : dbytes.val = pbytes.val := octets_inj (by
                  show octets dbytes.val = octets pbytes.val
                  rw [hdoct, hpoct, hfsAbs, hbbF])
                have hb : dbytes = pbytes := Aeneas.Std.Array.ext dbytes pbytes hlist
                rw [hl, hb]
          subst hdecEq
          refine ⟨hdecInto, rfl, hview, ?_⟩
          rw [hfsAbs, hdecF]
          unfold memberViews
          rw [hdbw, hdbabs, hpact]

end UpWireXcdr2Core

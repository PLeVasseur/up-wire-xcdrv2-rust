-- SPDX-License-Identifier: Apache-2.0
import UpWireXcdr2Core.Primitive

/-!
# `up_wire_xcdrv2::scalar` refines `writeLE`, `readLE`, `Scalar` and `signed`

Raw conversions carry the bit pattern of a legal `Scalar`. The signed ones carry the mathematical
integer `signed x` of a `Scalar x`, and the unsigned ones its unsigned value.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Wires UPProtocol.Wires.XCDR2

namespace UpWireXcdr2Core
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false

theorem decode_scalar_loop_unfold (k : primitive.Xcdr2Primitive) (s : Slice U8) (v : U64)
    (i : Usize) :
    scalar.Xcdr2Primitive.impl.decode_scalar_loop k s v i =
      (do let r ← scalar.Xcdr2Primitive.impl.decode_scalar_loop.body k s v i
          match r with
          | ControlFlow.cont (v', j) => scalar.Xcdr2Primitive.impl.decode_scalar_loop k s v' j
          | ControlFlow.done x => ok x) := by
  rw [scalar.Xcdr2Primitive.impl.decode_scalar_loop, loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨v', j⟩ | x <;> rfl

/-! ## Little-endian scalars -/

theorem octets_toLEBytes : ∀ (m w : Nat) (b : BitVec w), w = 8 * m →
    (BitVec.toLEBytes b).map (fun y => y) = writeLE m b.toNat
  | 0, w, b, h => by subst h; simp [BitVec.toLEBytes, writeLE]
  | m + 1, w, b, h => by
    rw [BitVec.toLEBytes, ite_eq_left_of_eq_true _ _ (eq_true (show w > 0 by omega)), List.map_cons,
      writeLE]
    have ih := octets_toLEBytes m (w - 8) ((b >>> 8).setWidth (w - 8)) (by omega)
    rw [List.map_id'] at ih ⊢
    rw [ih]
    congr 1
    · apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth]
    · congr 1
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      apply Nat.mod_eq_of_lt
      have := b.isLt
      have hw : (2 : Nat) ^ w = 2 ^ (w - 8) * 2 ^ 8 := by rw [← Nat.pow_add]; congr 1; omega
      rw [hw] at this
      exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using this)

theorem to_le_bytes_octets (v : U64) :
    octets (core.num.U64.to_le_bytes v).val = writeLE 8 v.val := by
  simp only [octets, core.num.U64.to_le_bytes, Array.from_val, List.map_map]
  have := octets_toLEBytes 8 64 v.bv rfl
  simp only [List.map_id'] at this
  have hid : (U8.bv ∘ UScalar.mk (ty := .U8)) = id := rfl
  rw [hid, List.map_id, this]
  rfl

/-! ## Encoded elements -/

/-- Invariant of every `EncodedScalar`. Its fields are private and `encode_scalar` is its only
constructor, which sets the primitive's width. -/
def ScalarOK (e : scalar.EncodedScalar) : Prop := e.width.val ≤ 8

/-- The octets in use. -/
def element (e : scalar.EncodedScalar) : Bytes := (octets e.octets.val).take e.width.val

theorem width_le_eight (k : Primitive) : width k ≤ 8 := by cases k <;> simp [width]

/-- `as_bytes` returns the octets in use, never the unreachable empty slice. -/
@[step]
theorem as_bytes_spec (e : scalar.EncodedScalar) (h : ScalarOK e) :
    scalar.EncodedScalar.impl.as_bytes e ⦃ r => absBytes r = element e ∧
      r.length = e.width.val ⦄ := by
  unfold scalar.EncodedScalar.impl.as_bytes
  have hc : (UScalar.cast .Usize e.width).val = e.width.val := by simp
  have h8 : e.octets.val.length = 8 := by simp
  have hl : (Array.to_slice e.octets).length = 8 := by simp [Array.to_slice]
  unfold ScalarOK at h
  simp only [lift, bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.get]
  rw [ite_eq_left (by rw [hc, hl]; exact h)]
  simp only [bind_ok, WP.spec_ok]
  constructor
  · simp only [absBytes, element, octets, ← List.map_take]
    simp [Array.to_slice, List.slice, hc]
  · simp [Slice.length, Array.to_slice, List.slice_length, hc]
    omega

/-- `encode_scalar` keeps exactly `writeLE (width k)`. -/
@[step]
theorem encode_scalar_spec (k : primitive.Xcdr2Primitive) (n : U64) :
    scalar.Xcdr2Primitive.impl.encode_scalar k n ⦃ r =>
      match r with
      | .Ok e => Legal (absKind k) n.val ∧ ScalarOK e ∧ e.width.val = width (absKind k) ∧
          element e = writeLE (width (absKind k)) n.val
      | .Err e => ¬ Legal (absKind k) n.val ∧ e = .OutOfRange ⦄ := by
  unfold scalar.Xcdr2Primitive.impl.encode_scalar
  step as ⟨b, hb⟩
  have hw := width_le_eight (absKind k)
  split
  · rename_i h
    subst hb
    have hl : Legal (absKind k) n.val := by simpa using h
    simp only [lift, bind_ok]
    step with byte_width_spec as ⟨w, hwv⟩
    refine ⟨hl, by unfold ScalarOK; simp only [hwv]; exact hw, hwv, ?_⟩
    simp only [element, hwv, to_le_bytes_octets]
    have hsplit := writeLE_add (width (absKind k)) (8 - width (absKind k)) n.val
    rw [show width (absKind k) + (8 - width (absKind k)) = 8 by omega] at hsplit
    rw [hsplit, List.take_append_of_le_length (by rw [writeLE_length]),
      List.take_of_length_le (by rw [writeLE_length])]
  · rename_i h
    subst hb
    simp only [WP.spec_ok, and_true]
    simpa using h

theorem readLE_cons (b : Octet) (bs : Bytes) : readLE (b :: bs) = b.toNat + 256 * readLE bs := rfl

theorem decode_scalar_loop_spec (k : primitive.Xcdr2Primitive) (s : Slice U8) (hs : s.length ≤ 8) :
    ∀ (t : Nat) (i : Usize) (v : U64), i.val = t → i.val ≤ s.length →
      v.val = readLE ((absBytes s).drop i.val) →
      scalar.Xcdr2Primitive.impl.decode_scalar_loop k s v i ⦃ r =>
        match r with
        | .Ok v => Legal (absKind k) (readLE (absBytes s)) ∧ v.val = readLE (absBytes s)
        | .Err e => ¬ Legal (absKind k) (readLE (absBytes s)) ∧ e = .OutOfRange ⦄ := by
  intro t
  induction t with
  | zero =>
    intro i v ht hi hv
    rw [decode_scalar_loop_unfold]
    unfold scalar.Xcdr2Primitive.impl.decode_scalar_loop.body
    have hi0 : ¬ i > 0#usize := by scalar_tac
    simp only [hi0, ↓reduceIte, bind_assoc_eq, bind_tc_ok]
    rw [ht] at hv
    simp only [List.drop_zero] at hv
    step as ⟨b, hb⟩
    split <;> rename_i h <;> subst hb <;> simp_all
  | succ t ih =>
    intro i v ht hi hv
    rw [decode_scalar_loop_unfold]
    unfold scalar.Xcdr2Primitive.impl.decode_scalar_loop.body
    have hi0 : i > 0#usize := by scalar_tac
    simp only [hi0, ↓reduceIte, bind_assoc_eq, bind_tc_ok, lift, bind_ok]
    have hj : (core.num.Usize.wrapping_sub i 1#usize).val = i.val - 1 := by
      rw [core.num.Usize.wrapping_sub_val_eq]
      have h1 : (1#usize : Usize).val = 1 := by simp
      rw [h1]
      have hb : i.val ≤ Usize.max := by scalar_tac
      have hpos : 0 < i.val := by scalar_tac
      have := usize_max_eq
      generalize UScalar.size UScalarTy.Usize = N at *
      rw [show i.val + (N - 1) = (i.val - 1) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hsl : s.length = s.val.length := rfl
    have hlt : (core.num.Usize.wrapping_sub i 1#usize).val < s.val.length := by
      rw [hj]; omega
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
      core.slice.index.Usize.get, bind_ok, Slice.getElem?_Usize_eq]
    rw [List.getElem?_eq_getElem hlt]
    simp only
    have hdrop : (absBytes s).drop (i.val - 1) =
        (s.val[(core.num.Usize.wrapping_sub i 1#usize).val]'hlt).bv :: (absBytes s).drop i.val := by
      have hl : i.val - 1 < (absBytes s).length := by simp only [absBytes_length]; omega
      rw [List.drop_eq_getElem_cons hl]
      simp [absBytes, octets, hj, show i.val - 1 + 1 = i.val by omega]
    have hvlt : v.val < 2 ^ 56 := by
      rw [hv]
      have := readLE_lt ((absBytes s).drop i.val)
      simp only [List.length_drop, absBytes_length] at this
      have : (2 : Nat) ^ (8 * (s.length - i.val)) ≤ 2 ^ 56 :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    step as ⟨a, ha, _⟩
    have hor : (a ||| core.convert.num.FromU64U8.from (s.val[(core.num.Usize.wrapping_sub i 1#usize).val]'hlt)).val
        = readLE ((absBytes s).drop (i.val - 1)) := by
      rw [UScalar.val_or, ha, core.convert.num.FromU64U8.from_val_eq, hdrop, readLE_cons, ← hv]
      have hx : (s.val[(core.num.Usize.wrapping_sub i 1#usize).val]'hlt).val < 2 ^ 8 := by
        scalar_tac
      rw [u64_size, u8_bv_toNat, Nat.shiftLeft_eq]
      have : v.val * 2 ^ 8 % 2 ^ 64 = 2 ^ 8 * v.val := by
        rw [Nat.mod_eq_of_lt (by norm_num at hvlt ⊢; omega)]; ring
      rw [this, ← Nat.two_pow_add_eq_or_of_lt hx]
      ring
    apply ih
    · omega
    · omega
    · rw [hor, hj]

/-- What `decode_scalar` returns for an element of kind `k` in `s`, in the spec's vocabulary. -/
def DecodesTo (k : Primitive) (s : Slice U8) : core.result.Result U64 scalar.ScalarError → Prop
  | .Ok v => s.length = width k ∧ Legal k (readLE (absBytes s)) ∧ v.val = readLE (absBytes s)
  | .Err .LengthMismatch => s.length ≠ width k
  | .Err .OutOfRange => s.length = width k ∧ ¬ Legal k (readLE (absBytes s))
  | .Err .KindMismatch => False

/-- `decode_scalar` reads exactly `width` octets with `readLE` and refuses illegal Booleans. -/
@[step]
theorem decode_scalar_spec (k : primitive.Xcdr2Primitive) (s : Slice U8) :
    scalar.Xcdr2Primitive.impl.decode_scalar k s ⦃ r => DecodesTo (absKind k) s r ⦄ := by
  unfold scalar.Xcdr2Primitive.impl.decode_scalar
  simp only [lift, bind_ok]
  step as ⟨w, hw⟩
  have hc : (UScalar.cast UScalarTy.U64 (Slice.len s)).val = s.length := by
    rw [cast_u64_usize]; simp
  by_cases hl : s.length = width (absKind k)
  · have heq : UScalar.cast UScalarTy.U64 (Slice.len s) = w := by
      apply UScalar.eq_of_val_eq; rw [hc, hw, hl]
    simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have h8 : s.length ≤ 8 := by rw [hl]; exact width_le_eight _
    apply WP.spec_mono (decode_scalar_loop_spec k s h8 s.length (Slice.len s) 0#u64 (by simp)
      (by simp) (by simp [List.drop_eq_nil_of_le, readLE]))
    intro r hr
    cases r with
    | Ok v => exact ⟨hl, hr⟩
    | Err e => obtain ⟨h1, rfl⟩ := hr; exact ⟨hl, h1⟩
  · have hne : UScalar.cast UScalarTy.U64 (Slice.len s) ≠ w := by
      intro h; apply hl; have := congrArg UScalar.val h; rw [hc, hw] at this; exact this
    simp [hne, DecodesTo, hl]

/-! ## Signed and unsigned integers -/

/-- The four signed integers. -/
def Signed : Primitive → Bool
  | .i8 | .i16 | .i32 | .i64 => true
  | _ => false

/-- The four unsigned integers. -/
def Unsigned : Primitive → Bool
  | .u8 | .u16 | .u32 | .u64 => true
  | _ => false

@[step]
theorem is_signed_spec (k : primitive.Xcdr2Primitive) :
    scalar.Xcdr2Primitive.impl.is_signed k ⦃ r => r = Signed (absKind k) ⦄ := by
  cases k <;> simp [scalar.Xcdr2Primitive.impl.is_signed, absKind, Signed]

@[step]
theorem is_unsigned_spec (k : primitive.Xcdr2Primitive) :
    scalar.Xcdr2Primitive.impl.is_unsigned k ⦃ r => r = Unsigned (absKind k) ⦄ := by
  cases k <;> simp [scalar.Xcdr2Primitive.impl.is_unsigned, absKind, Unsigned]

theorem signed_not_boolean {k : Primitive} (h : Signed k = true) : k ≠ .boolean := by
  rintro rfl; simp [Signed] at h

theorem legal_bits {k : Primitive} (x : Scalar k) : Legal k x.bits.toNat := ⟨x.bits.isLt, x.legal⟩

/-- Legal bits are the pattern of a spec `Scalar`. -/
theorem legal_scalar {k : Primitive} {n : Nat} (h : Legal k n) :
    ∃ x : Scalar k, x.bits.toNat = n :=
  ⟨⟨BitVec.ofNat _ n, fun hb => by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1]; exact h.2 hb⟩,
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1]⟩

/-- `signed` as the balanced residue of the bit pattern. -/
theorem signed_eq {k : Primitive} (x : Scalar k) :
    signed x = Int.bmod x.bits.toNat (2 ^ (8 * width k)) := by
  unfold signed; exact BitVec.toInt_eq_toNat_bmod _

/-- What the narrowing arms of `encode_signed` compute for an element of `m` bits. -/
theorem narrow (m : Nat) (v : Int) (n : Nat) (hn : n = (v % 2 ^ m).toNat) :
    n < 2 ^ m ∧ Int.bmod n (2 ^ m) = Int.bmod v (2 ^ m) := by
  have hp : (0 : Int) < 2 ^ m := by positivity
  have h1 := Int.emod_nonneg v (ne_of_gt hp)
  have h2 := Int.emod_lt_of_pos v hp
  have h3 : (n : Int) = v % 2 ^ m := by rw [hn]; exact Int.toNat_of_nonneg h1
  constructor
  · have : (n : Int) < 2 ^ m := by rw [h3]; exact h2
    exact_mod_cast this
  · rw [h3]
    have := Int.emod_bmod (x := v) (n := 2 ^ m)
    simpa using this

/-- What `encode_signed` returns: the pattern of the `Scalar` whose `signed` value is `v`. -/
def EncodesSigned (k : Primitive) (v : Int) :
    core.result.Result scalar.EncodedScalar scalar.ScalarError → Prop
  | .Ok e => Signed k = true ∧ ScalarOK e ∧ e.width.val = width k ∧
      ∃ x : Scalar k, signed x = v ∧ element e = writeLE (width k) x.bits.toNat
  | .Err .KindMismatch => Signed k = false
  | .Err .OutOfRange => Signed k = true ∧ ¬ ∃ x : Scalar k, signed x = v
  | .Err .LengthMismatch => False

/-- The common end of every `encode_signed` arm. -/
theorem encode_signed_tail (k : primitive.Xcdr2Primitive) (v w : I64) (b : U64)
    (hs : Signed (absKind k) = true) (hb : b.val = (v.val % 2 ^ (8 * width (absKind k))).toNat)
    (hw : w.val = Int.bmod v.val (2 ^ (8 * width (absKind k)))) :
    (if (w != v) = true then ok (.Err .OutOfRange)
      else scalar.Xcdr2Primitive.impl.encode_scalar k b) ⦃ r =>
        EncodesSigned (absKind k) v.val r ⦄ := by
  have ⟨hlt, hmod⟩ := narrow _ v.val b.val hb
  have hleg : Legal (absKind k) b.val := ⟨hlt, fun h => absurd h (signed_not_boolean hs)⟩
  by_cases he : w = v
  · have hne : (w != v) = false := by simp [he]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_mono (encode_scalar_spec k b)
    intro r hr
    cases r with
    | Err e => exact absurd hleg hr.1
    | Ok e =>
      obtain ⟨_, hok, hwd, hel⟩ := hr
      obtain ⟨x, hx⟩ := legal_scalar hleg
      refine ⟨hs, hok, hwd, x, ?_, by rw [hx]; exact hel⟩
      rw [signed_eq, hx, hmod, ← hw, he]
  · have hne : (w != v) = true := by simp [he]
    simp only [hne, ↓reduceIte, WP.spec_ok]
    refine ⟨hs, ?_⟩
    rintro ⟨x, hx⟩
    apply he
    apply IScalar.eq_of_val_eq
    rw [hw, ← hx, signed_eq]
    have := Int.bmod_bmod (x := (x.bits.toNat : Int)) (m := 2 ^ (8 * width (absKind k)))
    simpa using this

@[step]
theorem encode_signed_spec (k : primitive.Xcdr2Primitive) (v : I64) :
    scalar.Xcdr2Primitive.impl.encode_signed k v ⦃ r => EncodesSigned (absKind k) v.val r ⦄ := by
  unfold scalar.Xcdr2Primitive.impl.encode_signed
  have hv := v.hBounds
  cases k <;>
    simp only [scalar.Xcdr2Primitive.impl.is_signed, primitive.Xcdr2Primitive.impl.byte_width,
      bind_ok, Bool.false_eq_true, ↓reduceIte, lift, WP.spec_ok]
  case I8 =>
    have h : (ok ((UScalar.cast .U64 (IScalar.hcast .U8 v)), (IScalar.cast .I64 (IScalar.cast .I8 v))) : Result (U64 × I64)) ⦃ p =>
        p = ((UScalar.cast .U64 (IScalar.hcast .U8 v)), (IScalar.cast .I64 (IScalar.cast .I8 v))) ⦄ := (WP.spec_ok _).mpr rfl
    refine WP.spec_bind h ?_
    rintro _ rfl
    exact encode_signed_tail .I8 v _ _ rfl (by simp [absKind, width]) (by simp [absKind, width])
  case I16 =>
    have h : (ok ((UScalar.cast .U64 (IScalar.hcast .U16 v)), (IScalar.cast .I64 (IScalar.cast .I16 v))) : Result (U64 × I64)) ⦃ p =>
        p = ((UScalar.cast .U64 (IScalar.hcast .U16 v)), (IScalar.cast .I64 (IScalar.cast .I16 v))) ⦄ := (WP.spec_ok _).mpr rfl
    refine WP.spec_bind h ?_
    rintro _ rfl
    exact encode_signed_tail .I16 v _ _ rfl (by simp [absKind, width]) (by simp [absKind, width])
  case I32 =>
    have h : (ok ((UScalar.cast .U64 (IScalar.hcast .U32 v)), (IScalar.cast .I64 (IScalar.cast .I32 v))) : Result (U64 × I64)) ⦃ p =>
        p = ((UScalar.cast .U64 (IScalar.hcast .U32 v)), (IScalar.cast .I64 (IScalar.cast .I32 v))) ⦄ := (WP.spec_ok _).mpr rfl
    refine WP.spec_bind h ?_
    rintro _ rfl
    exact encode_signed_tail .I32 v _ _ rfl (by simp [absKind, width]) (by simp [absKind, width])
  case I64 =>
    have h : (ok ((IScalar.hcast .U64 v), v) : Result (U64 × I64)) ⦃ p =>
        p = ((IScalar.hcast .U64 v), v) ⦄ := (WP.spec_ok _).mpr rfl
    refine WP.spec_bind h ?_
    rintro _ rfl
    exact encode_signed_tail .I64 v _ _ rfl (by simp [absKind, width]) (by simp [absKind, width])
  all_goals rfl

/-- What `decode_signed` returns: the `signed` value of the `Scalar` whose pattern is in `s`. -/
def DecodesSigned (k : Primitive) (s : Slice U8) :
    core.result.Result I64 scalar.ScalarError → Prop
  | .Ok v => Signed k = true ∧ s.length = width k ∧
      ∃ x : Scalar k, x.bits.toNat = readLE (absBytes s) ∧ v.val = signed x
  | .Err .KindMismatch => Signed k = false
  | .Err .LengthMismatch => Signed k = true ∧ s.length ≠ width k
  | .Err .OutOfRange => False

theorem decode_signed_tail (k : primitive.Xcdr2Primitive) (s : Slice U8) (b : U64) (v : I64)
    (hs : Signed (absKind k) = true) (hb : DecodesTo (absKind k) s (.Ok b))
    (hv : v.val = Int.bmod b.val (2 ^ (8 * width (absKind k)))) :
    DecodesSigned (absKind k) s (.Ok v) := by
  obtain ⟨hl, hleg, hbv⟩ := hb
  obtain ⟨x, hx⟩ := legal_scalar hleg
  exact ⟨hs, hl, x, hx, by rw [hv, hbv, signed_eq, hx]⟩

@[step]
theorem decode_signed_spec (k : primitive.Xcdr2Primitive) (s : Slice U8) :
    scalar.Xcdr2Primitive.impl.decode_signed k s ⦃ r => DecodesSigned (absKind k) s r ⦄ := by
  unfold scalar.Xcdr2Primitive.impl.decode_signed
  apply WP.spec_bind (is_signed_spec k)
  intro b hb
  subst hb
  by_cases hs : Signed (absKind k) = true
  · simp only [hs, ↓reduceIte]
    apply WP.spec_bind (decode_scalar_spec k s)
    intro r hr
    cases r with
    | Err e =>
      simp only [WP.spec_ok]
      cases e with
      | KindMismatch => exact hr.elim
      | OutOfRange =>
        refine absurd ⟨?_, fun h => absurd h (signed_not_boolean hs)⟩ hr.2
        have := readLE_lt (absBytes s)
        rwa [absBytes_length, hr.1] at this
      | LengthMismatch => exact ⟨hs, hr⟩
    | Ok bits =>
      have h64 : bits.val < 2 ^ 64 := by scalar_tac
      cases k <;> simp only [absKind, Signed, Bool.false_eq_true] at hs <;>
        simp only [primitive.Xcdr2Primitive.impl.byte_width, bind_ok, lift, WP.spec_ok]
      case I8 =>
        have h : (ok (.Ok (IScalar.cast .I64 (UScalar.hcast .I8 (UScalar.cast .U8 bits)))) :
            Result (core.result.Result I64 scalar.ScalarError)) ⦃ r => DecodesSigned .i8 s r ⦄ :=
          (WP.spec_ok _).mpr (decode_signed_tail .I8 s bits _ rfl hr (by
            have := Int.emod_bmod (x := bits.val) (n := 256)
            simpa [absKind, width] using this))
        exact h
      case I16 =>
        have h : (ok (.Ok (IScalar.cast .I64 (UScalar.hcast .I16 (UScalar.cast .U16 bits)))) :
            Result (core.result.Result I64 scalar.ScalarError)) ⦃ r => DecodesSigned .i16 s r ⦄ :=
          (WP.spec_ok _).mpr (decode_signed_tail .I16 s bits _ rfl hr (by
            have := Int.emod_bmod (x := bits.val) (n := 65536)
            simpa [absKind, width] using this))
        exact h
      case I32 =>
        have h : (ok (.Ok (IScalar.cast .I64 (UScalar.hcast .I32 (UScalar.cast .U32 bits)))) :
            Result (core.result.Result I64 scalar.ScalarError)) ⦃ r => DecodesSigned .i32 s r ⦄ :=
          (WP.spec_ok _).mpr (decode_signed_tail .I32 s bits _ rfl hr (by
            have := Int.emod_bmod (x := bits.val) (n := 4294967296)
            simpa [absKind, width] using this))
        exact h
      case I64 =>
        have h : (ok (.Ok (UScalar.hcast .I64 bits)) :
            Result (core.result.Result I64 scalar.ScalarError)) ⦃ r => DecodesSigned .i64 s r ⦄ :=
          (WP.spec_ok _).mpr (decode_signed_tail .I64 s bits _ rfl hr (by simp [absKind, width]))
        exact h
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    simpa [DecodesSigned] using hs

/-- What `encode_unsigned` returns: the pattern of the `Scalar` whose bits read as `n`. -/
def EncodesUnsigned (k : Primitive) (n : Nat) :
    core.result.Result scalar.EncodedScalar scalar.ScalarError → Prop
  | .Ok e => Unsigned k = true ∧ ScalarOK e ∧ e.width.val = width k ∧
      ∃ x : Scalar k, x.bits.toNat = n ∧ element e = writeLE (width k) n
  | .Err .KindMismatch => Unsigned k = false
  | .Err .OutOfRange => Unsigned k = true ∧ ¬ ∃ x : Scalar k, x.bits.toNat = n
  | .Err .LengthMismatch => False

@[step]
theorem encode_unsigned_spec (k : primitive.Xcdr2Primitive) (n : U64) :
    scalar.Xcdr2Primitive.impl.encode_unsigned k n ⦃ r => EncodesUnsigned (absKind k) n.val r ⦄ := by
  unfold scalar.Xcdr2Primitive.impl.encode_unsigned
  apply WP.spec_bind (is_unsigned_spec k)
  intro b hb
  subst hb
  by_cases hs : Unsigned (absKind k) = true
  · simp only [hs, ↓reduceIte]
    apply WP.spec_mono (encode_scalar_spec k n)
    intro r hr
    cases r with
    | Ok e =>
      obtain ⟨x, hx⟩ := legal_scalar hr.1
      exact ⟨hs, hr.2.1, hr.2.2.1, x, hx, hr.2.2.2⟩
    | Err e =>
      obtain ⟨h, rfl⟩ := hr
      exact ⟨hs, fun ⟨x, hx⟩ => h (hx ▸ legal_bits x)⟩
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    simpa [EncodesUnsigned] using hs

/-- What `decode_unsigned` returns: the bits of the `Scalar` whose pattern is in `s`. -/
def DecodesUnsigned (k : Primitive) (s : Slice U8) :
    core.result.Result U64 scalar.ScalarError → Prop
  | .Ok v => Unsigned k = true ∧ s.length = width k ∧
      ∃ x : Scalar k, x.bits.toNat = readLE (absBytes s) ∧ v.val = x.bits.toNat
  | .Err .KindMismatch => Unsigned k = false
  | .Err .LengthMismatch => Unsigned k = true ∧ s.length ≠ width k
  | .Err .OutOfRange => False

@[step]
theorem decode_unsigned_spec (k : primitive.Xcdr2Primitive) (s : Slice U8) :
    scalar.Xcdr2Primitive.impl.decode_unsigned k s ⦃ r => DecodesUnsigned (absKind k) s r ⦄ := by
  unfold scalar.Xcdr2Primitive.impl.decode_unsigned
  apply WP.spec_bind (is_unsigned_spec k)
  intro b hb
  subst hb
  by_cases hs : Unsigned (absKind k) = true
  · simp only [hs, ↓reduceIte]
    apply WP.spec_mono (decode_scalar_spec k s)
    intro r hr
    cases r with
    | Ok v =>
      obtain ⟨x, hx⟩ := legal_scalar hr.2.1
      exact ⟨hs, hr.1, x, hx, by rw [hx]; exact hr.2.2⟩
    | Err e =>
      cases e with
      | KindMismatch => exact hr.elim
      | OutOfRange =>
        refine absurd ⟨?_, fun h => ?_⟩ hr.2
        · have := readLE_lt (absBytes s)
          rwa [absBytes_length, hr.1] at this
        · rw [h] at hs; simp [Unsigned] at hs
      | LengthMismatch => exact ⟨hs, hr⟩
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    simpa [DecodesUnsigned] using hs

/-! ## Equality -/

theorem scalar_error_eq_spec (a b : scalar.ScalarError) :
    scalar.ScalarError.Insts.CoreCmpPartialEqScalarError.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  cases a <;> cases b <;> simp [scalar.ScalarError.Insts.CoreCmpPartialEqScalarError.eq,
    scalar.ScalarError.read_discriminant]

end UpWireXcdr2Core

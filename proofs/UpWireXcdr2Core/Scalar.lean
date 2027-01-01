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

theorem fromLEBytes_toNat : ∀ (l : Bytes), (BitVec.fromLEBytes l).toNat = readLE l
  | [] => by simp [BitVec.fromLEBytes, readLE]
  | b :: bs => by
    simp only [BitVec.fromLEBytes, readLE, BitVec.toNat_or, BitVec.toNat_setWidth,
      BitVec.toNat_shiftLeft, List.length_cons, fromLEBytes_toNat bs]
    have hb : b.toNat < 2 ^ 8 := b.isLt
    have hpow : (2 : Nat) ^ (8 * (bs.length + 1)) = 2 ^ 8 * 2 ^ (8 * bs.length) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    have hbs : readLE bs < 2 ^ (8 * bs.length) := readLE_lt bs
    have h1 : b.toNat % 2 ^ (8 * (bs.length + 1)) = b.toNat :=
      Nat.mod_eq_of_lt (by rw [hpow]; have : 1 ≤ 2 ^ (8 * bs.length) := Nat.one_le_two_pow; nlinarith)
    have h2 : readLE bs % 2 ^ (8 * (bs.length + 1)) = readLE bs :=
      Nat.mod_eq_of_lt (by rw [hpow]; omega)
    have h3 : readLE bs <<< 8 % 2 ^ (8 * (bs.length + 1)) = 2 ^ 8 * readLE bs := by
      rw [Nat.shiftLeft_eq, Nat.mul_comm (readLE bs), hpow, Nat.mod_eq_of_lt]
      exact Nat.mul_lt_mul_of_pos_left hbs (by norm_num)
    rw [h1, h2, h3, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hb]
    have : (2 : Nat) ^ 8 = 256 := by norm_num
    omega

theorem i64_to_le_bytes_octets (v : I64) :
    octets (core.num.I64.to_le_bytes v).val = writeLE 8 v.bv.toNat := by
  simp only [octets, core.num.I64.to_le_bytes, Array.from_val, List.map_map]
  have := octets_toLEBytes 8 64 v.bv rfl
  simp only [List.map_id'] at this
  have hid : (U8.bv ∘ UScalar.mk (ty := .U8)) = id := rfl
  rw [hid, List.map_id, this]

theorem i64_to_le_bytes_getElem_bv (v : I64) (i : Nat) (hi : i < 8) :
    ((core.num.I64.to_le_bytes v).val[i]'(by simp; exact hi)).bv =
      (writeLE 8 v.bv.toNat)[i]'(by rw [writeLE_length]; exact hi) := by
  have h := i64_to_le_bytes_octets v
  have hget := congrArg (fun l => l[i]?) h
  have h1 : (octets (core.num.I64.to_le_bytes v).val)[i]? =
      some ((core.num.I64.to_le_bytes v).val[i]'(by simp; exact hi)).bv := by
    simp [octets, hi]
  have h2 : (writeLE 8 v.bv.toNat)[i]? = some ((writeLE 8 v.bv.toNat)[i]'(by rw [writeLE_length]; exact hi)) := by
    rw [List.getElem?_eq_getElem]
  rw [h1, h2, Option.some.injEq] at hget
  exact hget

theorem readLE_append_zeros : ∀ (a : Bytes) (n : Nat),
    readLE (a ++ List.replicate n 0) = readLE a
  | [], 0 => rfl
  | [], n + 1 => by
    have ih := readLE_append_zeros [] n
    simp only [List.nil_append] at ih ⊢
    rw [List.replicate_succ]
    change (0 : Octet).toNat + 256 * readLE (List.replicate n 0) = 0
    rw [ih]
    rfl
  | b :: bs, n => by
    rw [List.cons_append, readLE, readLE, readLE_append_zeros bs n]

theorem readLE_writeLE_mod : ∀ (w n : Nat), readLE (writeLE w n) = n % 2 ^ (8 * w)
  | 0, n => by rw [writeLE, readLE, Nat.mul_zero, Nat.pow_zero, Nat.mod_one]
  | w + 1, n => by
    simp only [writeLE, readLE, BitVec.toNat_ofNat, readLE_writeLE_mod w (n / 256)]
    have hpow : (2 : Nat) ^ (8 * (w + 1)) = 256 * 2 ^ (8 * w) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    have h256 : (2 : Nat) ^ 8 = 256 := by norm_num
    rw [hpow, h256, Nat.mod_mul]

theorem i64_bv_toNat_mod (v : I64) (w : Nat) (hw : w ≤ 8) :
    v.bv.toNat % 2 ^ (8 * w) = (v.val % (2 ^ (8 * w) : Int)).toNat := by
  have hv : v.val = v.bv.toInt := rfl
  rw [hv, BitVec.toInt_eq_toNat_cond]
  have hdiv : (2 ^ (8 * w) : Int) ∣ (2 ^ 64 : Int) := by
    have : 8 * w ≤ 64 := by omega
    exact pow_dvd_pow (2 : Int) this
  obtain ⟨k, hk⟩ := hdiv
  split
  · have : ((v.bv.toNat : Int) % (2 ^ (8 * w) : Int)) = ((v.bv.toNat % 2 ^ (8 * w) : Nat) : Int) := by
      norm_cast
    rw [this, Int.toNat_natCast]
  · have hcast : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by norm_cast
    have hsub : ((v.bv.toNat : Int) - (2 ^ 64 : Int)) % (2 ^ (8 * w) : Int) =
        (v.bv.toNat : Int) % (2 ^ (8 * w) : Int) := by
      rw [hk, Int.sub_emod, Int.mul_emod_right, Int.sub_zero, Int.emod_emod]
    rw [hcast, hsub]
    have : ((v.bv.toNat : Int) % (2 ^ (8 * w) : Int)) = ((v.bv.toNat % 2 ^ (8 * w) : Nat) : Int) := by
      norm_cast
    rw [this, Int.toNat_natCast]

theorem u64_from_le_bytes_val (a : Array U8 8#usize) :
    (core.num.U64.from_le_bytes a).val = readLE (octets a.val) := by
  have h : (core.num.U64.from_le_bytes a).val = (core.num.U64.from_le_bytes a).bv.toNat := rfl
  rw [h, core.num.U64.from_le_bytes]
  rw [BitVec.toNat_cast]
  exact fromLEBytes_toNat (octets a.val)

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
  have hc : (core.convert.num.FromUsizeU8.from e.width).val = e.width.val :=
    core.convert.num.FromUsizeU8.from_val_eq e.width
  have hl : (Array.to_slice e.octets).length = 8 := by simp [Array.to_slice]
  unfold ScalarOK at h
  simp only [lift, bind_ok, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get]
  rw [ite_eq_left (by rw [hc, hl]; exact h)]
  simp only [bind_ok, WP.spec_ok]
  constructor
  · simp only [absBytes, element, octets, ← List.map_take]
    simp [Array.to_slice, List.slice, hc]
  · simp [Slice.length, Array.to_slice, hc]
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
    simp only [hi0, ↓reduceIte]
    rw [ht] at hv
    simp only [List.drop_zero] at hv
    step as ⟨b, hb⟩
    split <;> rename_i h <;> subst hb <;> simp_all
  | succ t ih =>
    intro i v ht hi hv
    rw [decode_scalar_loop_unfold]
    unfold scalar.Xcdr2Primitive.impl.decode_scalar_loop.body
    have hi0 : i > 0#usize := by scalar_tac
    simp only [hi0, ↓reduceIte, lift, bind_ok]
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
    simp only [core.slice.Slice.get, core.slice.index.Usize.get, bind_ok,
      Slice.getElem?_Usize_eq]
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
  step with byte_width_spec as ⟨bw, hbw⟩
  simp only [lift, bind_ok]
  have hc : (core.convert.num.FromUsizeU8.from bw).val = width (absKind k) := by
    rw [core.convert.num.FromUsizeU8.from_val_eq, hbw]
  by_cases hl : s.length = width (absKind k)
  · have hne : (Slice.len s != core.convert.num.FromUsizeU8.from bw) = false := by
      simp only [bne_eq_false_iff_eq]
      apply UScalar.eq_of_val_eq; rw [Slice.len_val, hc, hl]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have h8 : s.length ≤ 8 := by rw [hl]; exact width_le_eight _
    apply WP.spec_mono (decode_scalar_loop_spec k s h8 s.length (Slice.len s) 0#u64 (by simp)
      (by simp) (by simp [readLE]))
    intro r hr
    cases r with
    | Ok v => exact ⟨hl, hr⟩
    | Err e => obtain ⟨h1, rfl⟩ := hr; exact ⟨hl, h1⟩
  · have hne : Slice.len s ≠ core.convert.num.FromUsizeU8.from bw := by
      intro h; apply hl; have := congrArg UScalar.val h; rw [Slice.len_val, hc] at this; exact this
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

/-- Common end of every `encode_signed` arm: range flag matches `Scalar` representability. -/
theorem encode_signed_range_tail (k : primitive.Xcdr2Primitive) (v : I64) (inRange : Bool) (b : U64)
    (hs : Signed (absKind k) = true)
    (hb : b.val = (v.val % 2 ^ (8 * width (absKind k))).toNat)
    (hrange : inRange = true ↔ Int.bmod v.val (2 ^ (8 * width (absKind k))) = v.val) :
    (if inRange = true then scalar.Xcdr2Primitive.impl.encode_scalar k b
      else ok (.Err .OutOfRange)) ⦃ r => EncodesSigned (absKind k) v.val r ⦄ := by
  have ⟨hlt, hmod⟩ := narrow _ v.val b.val hb
  have hleg : Legal (absKind k) b.val := ⟨hlt, fun h => absurd h (signed_not_boolean hs)⟩
  by_cases hir : inRange = true
  · simp only [hir, ↓reduceIte]
    apply WP.spec_mono (encode_scalar_spec k b)
    intro r hr
    cases r with
    | Err e => exact absurd hleg hr.1
    | Ok e =>
      obtain ⟨_, hok, hwd, hel⟩ := hr
      obtain ⟨x, hx⟩ := legal_scalar hleg
      refine ⟨hs, hok, hwd, x, ?_, by rw [hx]; exact hel⟩
      rw [signed_eq, hx, hmod, hrange.mp hir]
  · simp only [hir, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨hs, ?_⟩
    rintro ⟨x, hx⟩
    apply hir
    apply hrange.mpr
    rw [← hx, signed_eq]
    have := Int.bmod_bmod (x := (x.bits.toNat : Int)) (m := 2 ^ (8 * width (absKind k)))
    simp

theorem bmod_eq_self_iff_bounds (v : Int) (m : Nat) (hm : 0 < m) :
    Int.bmod v (2 * m) = v ↔ -(m : Int) ≤ v ∧ v ≤ (m : Int) - 1 := by
  constructor
  · intro h
    rw [← h]
    have h1 := Int.le_bmod (x := v) (m := 2 * m) (by omega)
    have h2 := Int.bmod_lt (x := v) (m := 2 * m) (by omega)
    omega
  · rintro ⟨h1, h2⟩
    exact Int.bmod_eq_of_le (n := v) (m := 2 * m) (by omega) (by omega)

@[step]
theorem encode_signed_spec (k : primitive.Xcdr2Primitive) (v : I64) :
    scalar.Xcdr2Primitive.impl.encode_signed k v ⦃ r => EncodesSigned (absKind k) v.val r ⦄ := by
  unfold scalar.Xcdr2Primitive.impl.encode_signed
  cases k <;>
    simp only [scalar.Xcdr2Primitive.impl.is_signed, primitive.Xcdr2Primitive.impl.byte_width,
      bind_ok, Bool.false_eq_true, ↓reduceIte, lift, WP.spec_ok]
  case I8 =>
    step as ⟨b0, hb0⟩; step as ⟨b1, _⟩; step as ⟨b2, _⟩; step as ⟨b3, _⟩
    step as ⟨b4, _⟩; step as ⟨b5, _⟩; step as ⟨b6, _⟩; step as ⟨b7, _⟩
    have h0 : b0.bv = (writeLE 8 v.bv.toNat)[0]'(by rw [writeLE_length]; omega) := by
      rw [hb0]; exact i64_to_le_bytes_getElem_bv v 0 (by omega)
    have hbval : (core.num.U64.from_le_bytes
        (Array.make 8#usize [b0, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8])).val =
        (v.val % (2 ^ (8 * width (absKind .I8)) : Int)).toNat := by
      rw [u64_from_le_bytes_val]
      have hw1 : width (absKind .I8) = 1 := rfl
      rw [hw1, ← i64_bv_toNat_mod v 1 (by omega), ← readLE_writeLE_mod 1]
      have hlist : octets (Array.make 8#usize [b0, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]).val =
          writeLE 1 v.bv.toNat ++ List.replicate 7 0 := by
        simp only [octets, Array.make, Array.from_val, List.map_cons, List.map_nil, h0, writeLE,
          List.replicate]
        rfl
      rw [hlist, readLE_append_zeros]
    have hrange : (if v ≥ (-128)#i64 then decide (v ≤ 127#i64) else false) = true ↔
        Int.bmod v.val (2 ^ (8 * width (absKind .I8))) = v.val := by
      have hbm := bmod_eq_self_iff_bounds v.val 128 (by omega)
      have h256 : (2 * 128 : Nat) = 2 ^ (8 * width (absKind .I8)) := by decide
      rw [h256] at hbm
      rw [hbm]
      by_cases h1 : v ≥ (-128)#i64
      · simp only [h1, ↓reduceIte, decide_eq_true_eq]
        constructor <;> intro h <;> scalar_tac
      · simp only [h1, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro h
        apply h1
        scalar_tac
    have hfin := encode_signed_range_tail .I8 v
      (if v ≥ (-128)#i64 then decide (v ≤ 127#i64) else false) _ rfl hbval hrange
    change (do
      let (in_range, bits) ← do
        let b8 ← if v ≥ (-128)#i64 then ok (decide (v ≤ 127#i64)) else ok false
        ok (b8, core.num.U64.from_le_bytes
          (Array.make 8#usize [b0, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]))
      if in_range = true then scalar.Xcdr2Primitive.impl.encode_scalar .I8 bits
      else ok (core.result.Result.Err scalar.ScalarError.OutOfRange)) ⦃ r =>
        EncodesSigned (absKind .I8) v.val r ⦄
    by_cases h1 : v ≥ (-128)#i64
    · simp only [h1, ↓reduceIte, bind_ok] at hfin ⊢
      exact hfin
    · simp only [h1, ↓reduceIte, bind_ok] at hfin ⊢
      exact hfin
  case I16 =>
    step as ⟨b0, hb0⟩; step as ⟨b1, hb1⟩; step as ⟨b2, _⟩; step as ⟨b3, _⟩
    step as ⟨b4, _⟩; step as ⟨b5, _⟩; step as ⟨b6, _⟩; step as ⟨b7, _⟩
    have h0 : b0.bv = (writeLE 8 v.bv.toNat)[0]'(by rw [writeLE_length]; omega) := by
      rw [hb0]; exact i64_to_le_bytes_getElem_bv v 0 (by omega)
    have h1 : b1.bv = (writeLE 8 v.bv.toNat)[1]'(by rw [writeLE_length]; omega) := by
      rw [hb1]; exact i64_to_le_bytes_getElem_bv v 1 (by omega)
    have hbval : (core.num.U64.from_le_bytes
        (Array.make 8#usize [b0, b1, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8])).val =
        (v.val % (2 ^ (8 * width (absKind .I16)) : Int)).toNat := by
      rw [u64_from_le_bytes_val]
      have hw2 : width (absKind .I16) = 2 := rfl
      rw [hw2, ← i64_bv_toNat_mod v 2 (by omega), ← readLE_writeLE_mod 2]
      have hlist : octets (Array.make 8#usize [b0, b1, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]).val =
          writeLE 2 v.bv.toNat ++ List.replicate 6 0 := by
        simp only [octets, Array.make, Array.from_val, List.map_cons, List.map_nil, h0, h1, writeLE,
          List.replicate]
        rfl
      rw [hlist, readLE_append_zeros]
    have hrange : (if v ≥ (-32768)#i64 then decide (v ≤ 32767#i64) else false) = true ↔
        Int.bmod v.val (2 ^ (8 * width (absKind .I16))) = v.val := by
      have hbm := bmod_eq_self_iff_bounds v.val 32768 (by omega)
      have h65536 : (2 * 32768 : Nat) = 2 ^ (8 * width (absKind .I16)) := by decide
      rw [h65536] at hbm
      rw [hbm]
      by_cases h1 : v ≥ (-32768)#i64
      · simp only [h1, ↓reduceIte, decide_eq_true_eq]
        constructor <;> intro h <;> scalar_tac
      · simp only [h1, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro h
        apply h1
        scalar_tac
    have hfin := encode_signed_range_tail .I16 v
      (if v ≥ (-32768)#i64 then decide (v ≤ 32767#i64) else false) _ rfl hbval hrange
    change (do
      let (in_range, bits) ← do
        let b8 ← if v ≥ (-32768)#i64 then ok (decide (v ≤ 32767#i64)) else ok false
        ok (b8, core.num.U64.from_le_bytes
          (Array.make 8#usize [b0, b1, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]))
      if in_range = true then scalar.Xcdr2Primitive.impl.encode_scalar .I16 bits
      else ok (core.result.Result.Err scalar.ScalarError.OutOfRange)) ⦃ r =>
        EncodesSigned (absKind .I16) v.val r ⦄
    by_cases h1 : v ≥ (-32768)#i64
    · simp only [h1, ↓reduceIte, bind_ok] at hfin ⊢
      exact hfin
    · simp only [h1, ↓reduceIte, bind_ok] at hfin ⊢
      exact hfin
  case I32 =>
    step as ⟨b0, hb0⟩; step as ⟨b1, hb1⟩; step as ⟨b2, hb2⟩; step as ⟨b3, hb3⟩
    step as ⟨b4, _⟩; step as ⟨b5, _⟩; step as ⟨b6, _⟩; step as ⟨b7, _⟩
    have h0 : b0.bv = (writeLE 8 v.bv.toNat)[0]'(by rw [writeLE_length]; omega) := by
      rw [hb0]; exact i64_to_le_bytes_getElem_bv v 0 (by omega)
    have h1 : b1.bv = (writeLE 8 v.bv.toNat)[1]'(by rw [writeLE_length]; omega) := by
      rw [hb1]; exact i64_to_le_bytes_getElem_bv v 1 (by omega)
    have h2 : b2.bv = (writeLE 8 v.bv.toNat)[2]'(by rw [writeLE_length]; omega) := by
      rw [hb2]; exact i64_to_le_bytes_getElem_bv v 2 (by omega)
    have h3 : b3.bv = (writeLE 8 v.bv.toNat)[3]'(by rw [writeLE_length]; omega) := by
      rw [hb3]; exact i64_to_le_bytes_getElem_bv v 3 (by omega)
    have hbval : (core.num.U64.from_le_bytes
        (Array.make 8#usize [b0, b1, b2, b3, 0#u8, 0#u8, 0#u8, 0#u8])).val =
        (v.val % (2 ^ (8 * width (absKind .I32)) : Int)).toNat := by
      rw [u64_from_le_bytes_val]
      have hw4 : width (absKind .I32) = 4 := rfl
      rw [hw4, ← i64_bv_toNat_mod v 4 (by omega), ← readLE_writeLE_mod 4]
      have hlist : octets (Array.make 8#usize [b0, b1, b2, b3, 0#u8, 0#u8, 0#u8, 0#u8]).val =
          writeLE 4 v.bv.toNat ++ List.replicate 4 0 := by
        simp only [octets, Array.make, Array.from_val, List.map_cons, List.map_nil, h0, h1, h2, h3,
          writeLE, List.replicate]
        rfl
      rw [hlist, readLE_append_zeros]
    have hrange : (if v ≥ (-2147483648)#i64 then decide (v ≤ 2147483647#i64) else false) = true ↔
        Int.bmod v.val (2 ^ (8 * width (absKind .I32))) = v.val := by
      have hbm := bmod_eq_self_iff_bounds v.val 2147483648 (by omega)
      have h4g : (2 * 2147483648 : Nat) = 2 ^ (8 * width (absKind .I32)) := by decide
      rw [h4g] at hbm
      rw [hbm]
      by_cases h1 : v ≥ (-2147483648)#i64
      · simp only [h1, ↓reduceIte, decide_eq_true_eq]
        constructor <;> intro h <;> scalar_tac
      · simp only [h1, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro h
        apply h1
        scalar_tac
    have hfin := encode_signed_range_tail .I32 v
      (if v ≥ (-2147483648)#i64 then decide (v ≤ 2147483647#i64) else false) _ rfl hbval hrange
    change (do
      let (in_range, bits) ← do
        let b8 ← if v ≥ (-2147483648)#i64 then ok (decide (v ≤ 2147483647#i64)) else ok false
        ok (b8, core.num.U64.from_le_bytes
          (Array.make 8#usize [b0, b1, b2, b3, 0#u8, 0#u8, 0#u8, 0#u8]))
      if in_range = true then scalar.Xcdr2Primitive.impl.encode_scalar .I32 bits
      else ok (core.result.Result.Err scalar.ScalarError.OutOfRange)) ⦃ r =>
        EncodesSigned (absKind .I32) v.val r ⦄
    by_cases h1 : v ≥ (-2147483648)#i64
    · simp only [h1, ↓reduceIte, bind_ok] at hfin ⊢
      exact hfin
    · simp only [h1, ↓reduceIte, bind_ok] at hfin ⊢
      exact hfin
  case I64 =>
    step as ⟨b0, hb0⟩; step as ⟨b1, hb1⟩; step as ⟨b2, hb2⟩; step as ⟨b3, hb3⟩
    step as ⟨b4, hb4⟩; step as ⟨b5, hb5⟩; step as ⟨b6, hb6⟩; step as ⟨b7, hb7⟩
    have h0 : b0.bv = (writeLE 8 v.bv.toNat)[0]'(by rw [writeLE_length]; omega) := by
      rw [hb0]; exact i64_to_le_bytes_getElem_bv v 0 (by omega)
    have h1 : b1.bv = (writeLE 8 v.bv.toNat)[1]'(by rw [writeLE_length]; omega) := by
      rw [hb1]; exact i64_to_le_bytes_getElem_bv v 1 (by omega)
    have h2 : b2.bv = (writeLE 8 v.bv.toNat)[2]'(by rw [writeLE_length]; omega) := by
      rw [hb2]; exact i64_to_le_bytes_getElem_bv v 2 (by omega)
    have h3 : b3.bv = (writeLE 8 v.bv.toNat)[3]'(by rw [writeLE_length]; omega) := by
      rw [hb3]; exact i64_to_le_bytes_getElem_bv v 3 (by omega)
    have h4 : b4.bv = (writeLE 8 v.bv.toNat)[4]'(by rw [writeLE_length]; omega) := by
      rw [hb4]; exact i64_to_le_bytes_getElem_bv v 4 (by omega)
    have h5 : b5.bv = (writeLE 8 v.bv.toNat)[5]'(by rw [writeLE_length]; omega) := by
      rw [hb5]; exact i64_to_le_bytes_getElem_bv v 5 (by omega)
    have h6 : b6.bv = (writeLE 8 v.bv.toNat)[6]'(by rw [writeLE_length]; omega) := by
      rw [hb6]; exact i64_to_le_bytes_getElem_bv v 6 (by omega)
    have h7 : b7.bv = (writeLE 8 v.bv.toNat)[7]'(by rw [writeLE_length]; omega) := by
      rw [hb7]; exact i64_to_le_bytes_getElem_bv v 7 (by omega)
    have hbval : (core.num.U64.from_le_bytes
        (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])).val =
        (v.val % (2 ^ (8 * width (absKind .I64)) : Int)).toNat := by
      rw [u64_from_le_bytes_val]
      have hw8 : width (absKind .I64) = 8 := rfl
      rw [hw8, ← i64_bv_toNat_mod v 8 (by omega), ← readLE_writeLE_mod 8]
      have hlist : octets (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7]).val =
          writeLE 8 v.bv.toNat := by
        simp only [octets, Array.make, Array.from_val, List.map_cons, List.map_nil, h0, h1, h2, h3,
          h4, h5, h6, h7, writeLE]
        rfl
      rw [hlist]
    have hfin := encode_signed_range_tail .I64 v true _ rfl hbval (by
      simp only [true_iff]
      have hv0 : v.val = v.bv.toInt := rfl
      rw [hv0, BitVec.toInt_eq_toNat_bmod]
      simp [absKind, width])
    change (do
      let (in_range, bits) ← ok (true, core.num.U64.from_le_bytes
        (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7]))
      if in_range = true then scalar.Xcdr2Primitive.impl.encode_scalar .I64 bits
      else ok (core.result.Result.Err scalar.ScalarError.OutOfRange)) ⦃ r =>
        EncodesSigned (absKind .I64) v.val r ⦄
    simp only [bind_ok]
    exact hfin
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
      simp only [lift, bind_ok]
      step as ⟨b0, hb0⟩; step as ⟨b1, hb1⟩; step as ⟨b2, hb2⟩; step as ⟨b3, hb3⟩
      step as ⟨b4, hb4⟩; step as ⟨b5, hb5⟩; step as ⟨b6, hb6⟩; step as ⟨b7, hb7⟩
      have h0 : b0.bv = (writeLE 8 bits.val)[0]'(by rw [writeLE_length]; omega) := by
        rw [hb0]; exact to_le_bytes_getElem_bv bits 0 (by omega)
      have h1 : b1.bv = (writeLE 8 bits.val)[1]'(by rw [writeLE_length]; omega) := by
        rw [hb1]; exact to_le_bytes_getElem_bv bits 1 (by omega)
      have h2 : b2.bv = (writeLE 8 bits.val)[2]'(by rw [writeLE_length]; omega) := by
        rw [hb2]; exact to_le_bytes_getElem_bv bits 2 (by omega)
      have h3 : b3.bv = (writeLE 8 bits.val)[3]'(by rw [writeLE_length]; omega) := by
        rw [hb3]; exact to_le_bytes_getElem_bv bits 3 (by omega)
      have h4 : b4.bv = (writeLE 8 bits.val)[4]'(by rw [writeLE_length]; omega) := by
        rw [hb4]; exact to_le_bytes_getElem_bv bits 4 (by omega)
      have h5 : b5.bv = (writeLE 8 bits.val)[5]'(by rw [writeLE_length]; omega) := by
        rw [hb5]; exact to_le_bytes_getElem_bv bits 5 (by omega)
      have h6 : b6.bv = (writeLE 8 bits.val)[6]'(by rw [writeLE_length]; omega) := by
        rw [hb6]; exact to_le_bytes_getElem_bv bits 6 (by omega)
      have h7 : b7.bv = (writeLE 8 bits.val)[7]'(by rw [writeLE_length]; omega) := by
        rw [hb7]; exact to_le_bytes_getElem_bv bits 7 (by omega)
      cases k <;> simp only [absKind, Signed, Bool.false_eq_true] at hs <;>
        simp only [primitive.Xcdr2Primitive.impl.byte_width, bind_ok]
      case I8 =>
        change (ok (.Ok (core.convert.num.FromI64I8.from
          (core.num.I8.from_le_bytes (Array.make 1#usize [b0])))) :
          Result (core.result.Result I64 scalar.ScalarError)) ⦃ r => DecodesSigned (absKind .I8) s r ⦄
        apply (WP.spec_ok _).mpr
        apply decode_signed_tail .I8 s bits _ rfl hr
        rw [core.convert.num.FromI64I8.from_val_eq]
        have hval : (core.num.I8.from_le_bytes (Array.make 1#usize [b0])).val =
            Int.bmod (readLE (octets (Array.make 1#usize [b0]).val)) 256 := by
          have h1' : (core.num.I8.from_le_bytes (Array.make 1#usize [b0])).val =
              (core.num.I8.from_le_bytes (Array.make 1#usize [b0])).bv.toInt := rfl
          rw [h1', BitVec.toInt_eq_toNat_bmod, core.num.I8.from_le_bytes, BitVec.toNat_cast]
          rw [fromLEBytes_toNat]; rfl
        rw [hval]
        have hlist : octets (Array.make 1#usize [b0]).val = writeLE 1 bits.val := by
          simp only [octets, Array.make, Array.from_val, List.map_cons, List.map_nil, h0, writeLE]
          rfl
        rw [hlist, readLE_writeLE_mod 1]
        have := Int.emod_bmod (x := (bits.val : Int)) (n := 256)
        simpa [absKind, width] using this
      case I16 =>
        change (ok (.Ok (core.convert.num.FromI64I16.from
          (core.num.I16.from_le_bytes (Array.make 2#usize [b0, b1])))) :
          Result (core.result.Result I64 scalar.ScalarError)) ⦃ r => DecodesSigned (absKind .I16) s r ⦄
        apply (WP.spec_ok _).mpr
        apply decode_signed_tail .I16 s bits _ rfl hr
        rw [core.convert.num.FromI64I16.from_val_eq]
        have hval : (core.num.I16.from_le_bytes (Array.make 2#usize [b0, b1])).val =
            Int.bmod (readLE (octets (Array.make 2#usize [b0, b1]).val)) 65536 := by
          have h1' : (core.num.I16.from_le_bytes (Array.make 2#usize [b0, b1])).val =
              (core.num.I16.from_le_bytes (Array.make 2#usize [b0, b1])).bv.toInt := rfl
          rw [h1', BitVec.toInt_eq_toNat_bmod, core.num.I16.from_le_bytes, BitVec.toNat_cast]
          rw [fromLEBytes_toNat]; rfl
        rw [hval]
        have hlist : octets (Array.make 2#usize [b0, b1]).val = writeLE 2 bits.val := by
          simp only [octets, Array.make, Array.from_val, List.map_cons, List.map_nil, h0, h1, writeLE]
          rfl
        rw [hlist, readLE_writeLE_mod 2]
        have := Int.emod_bmod (x := (bits.val : Int)) (n := 65536)
        simpa [absKind, width] using this
      case I32 =>
        change (ok (.Ok (core.convert.num.FromI64I32.from
          (core.num.I32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])))) :
          Result (core.result.Result I64 scalar.ScalarError)) ⦃ r => DecodesSigned (absKind .I32) s r ⦄
        apply (WP.spec_ok _).mpr
        apply decode_signed_tail .I32 s bits _ rfl hr
        rw [core.convert.num.FromI64I32.from_val_eq]
        have hval : (core.num.I32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).val =
            Int.bmod (readLE (octets (Array.make 4#usize [b0, b1, b2, b3]).val)) 4294967296 := by
          have h1' : (core.num.I32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).val =
              (core.num.I32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).bv.toInt := rfl
          rw [h1', BitVec.toInt_eq_toNat_bmod, core.num.I32.from_le_bytes, BitVec.toNat_cast]
          rw [fromLEBytes_toNat]; rfl
        rw [hval]
        have hlist : octets (Array.make 4#usize [b0, b1, b2, b3]).val = writeLE 4 bits.val := by
          simp only [octets, Array.make, Array.from_val, List.map_cons, List.map_nil, h0, h1, h2, h3,
            writeLE]
          rfl
        rw [hlist, readLE_writeLE_mod 4]
        have := Int.emod_bmod (x := (bits.val : Int)) (n := 4294967296)
        simpa [absKind, width] using this
      case I64 =>
        change (ok (.Ok (core.num.I64.from_le_bytes
          (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7]))) :
          Result (core.result.Result I64 scalar.ScalarError)) ⦃ r => DecodesSigned (absKind .I64) s r ⦄
        apply (WP.spec_ok _).mpr
        apply decode_signed_tail .I64 s bits _ rfl hr
        have hval : (core.num.I64.from_le_bytes
            (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])).val =
            Int.bmod (readLE (octets (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7]).val))
              (2 ^ 64) := by
          have h1' : (core.num.I64.from_le_bytes
              (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])).val =
              (core.num.I64.from_le_bytes
              (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])).bv.toInt := rfl
          rw [h1', BitVec.toInt_eq_toNat_bmod, core.num.I64.from_le_bytes, BitVec.toNat_cast]
          rw [fromLEBytes_toNat]; rfl
        rw [hval]
        have hlist : octets (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7]).val =
            writeLE 8 bits.val := by
          simp only [octets, Array.make, Array.from_val, List.map_cons, List.map_nil, h0, h1, h2, h3,
            h4, h5, h6, h7, writeLE]
          rfl
        rw [hlist, readLE_writeLE_mod 8]
        simp [absKind, width]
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

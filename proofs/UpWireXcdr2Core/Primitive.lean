-- SPDX-License-Identifier: Apache-2.0
import UpWireXcdr2Core.Common

/-!
# `up_wire_xcdrv2::primitive` refines `width`, `gap`, `padding`, `size` and `validBits`

Element legality, member sizes and the frame header. `Legal k n` is the spec's `Scalar` legality:
`n` fits `8 * width k` bits and a Boolean word is 0 or 1.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Wires UPProtocol.Wires.XCDR2

namespace UpWireXcdr2Core

/-- `usize_to_u64` preserves the natural value on every supported 32-bit or 64-bit target. -/
@[step]
theorem usize_to_u64_spec (x : Usize) :
    primitive.usize_to_u64 x ⦃ r => r.val = x.val ⦄ := by
  unfold primitive.usize_to_u64
  simp only [WP.spec_ok, cast_u64_usize]

private theorem u16_from_le_bytes_val (a b : U8) :
    (core.num.U16.from_le_bytes (Array.make 2#usize [a, b])).val = a.val + 256 * b.val := by
  have ha : a.val < 2 ^ 8 := by scalar_tac
  have hb : b.val < 2 ^ 8 := by scalar_tac
  have h0 : (core.num.U16.from_le_bytes (Array.make 2#usize [a, b])).val =
      (core.num.U16.from_le_bytes (Array.make 2#usize [a, b])).bv.toNat := rfl
  rw [h0, core.num.U16.from_le_bytes, BitVec.toNat_cast]
  change (BitVec.fromLEBytes [a.bv, b.bv]).toNat = a.val + 256 * b.val
  simp only [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_setWidth,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  change (a.val % 2 ^ 16) ||| (((b.val % 2 ^ 8 ||| 0 <<< 8 % 2 ^ 8) % 2 ^ 16) <<< 8 % 2 ^ 16) =
    a.val + 256 * b.val
  have hz : 0 <<< 8 % 2 ^ 8 = 0 := by decide
  rw [hz, Nat.or_zero, Nat.mod_eq_of_lt (by omega : b.val < 2 ^ 8),
    Nat.mod_eq_of_lt (by omega : b.val < 2 ^ 16), Nat.mod_eq_of_lt (by omega : a.val < 2 ^ 16),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : b.val * 2 ^ 8 < 2 ^ 16),
    Nat.mul_comm b.val (2 ^ 8), Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt ha]
  omega

private theorem to_le_bytes_getElem_val (x : U64) (i : Nat) (hi : i < 8) :
    ((core.num.U64.to_le_bytes x).val[i]'(by simp; exact hi)).val =
      (x.val / 256 ^ i) % 256 := by
  have h := congrArg BitVec.toNat (to_le_bytes_getElem_bv x i hi)
  have hval : ((core.num.U64.to_le_bytes x).val[i]'(by simp; exact hi)).bv.toNat =
      ((core.num.U64.to_le_bytes x).val[i]'(by simp; exact hi)).val := rfl
  rw [hval] at h
  rw [h]
  match i, hi with
  | 0, _ => simp [writeLE]
  | 1, _ => simp [writeLE]
  | 2, _ => simp [writeLE, Nat.div_div_eq_div_mul]
  | 3, _ => simp [writeLE, Nat.div_div_eq_div_mul]
  | 4, _ => simp [writeLE, Nat.div_div_eq_div_mul]
  | 5, _ => simp [writeLE, Nat.div_div_eq_div_mul]
  | 6, _ => simp [writeLE, Nat.div_div_eq_div_mul]
  | 7, _ => simp [writeLE, Nat.div_div_eq_div_mul]

private theorem u16_pair_val (x : U64) (k : Nat) (hk : 2 * k + 1 < 8) :
    (core.convert.num.FromUsizeU16.from
      (core.num.U16.from_le_bytes
        (Array.make 2#usize
          [(core.num.U64.to_le_bytes x).val[2 * k]'(by simp; omega),
           (core.num.U64.to_le_bytes x).val[2 * k + 1]'(by simp; omega)]))).val =
      (x.val / 65536 ^ k) % 65536 := by
  rw [core.convert.num.FromUsizeU16.from_val_eq, u16_from_le_bytes_val,
    to_le_bytes_getElem_val x (2 * k) (by omega),
    to_le_bytes_getElem_val x (2 * k + 1) (by omega)]
  have hp1 : 256 ^ (2 * k) = 65536 ^ k := by
    rw [pow_mul]
    norm_num
  have hp2 : 256 ^ (2 * k + 1) = 65536 ^ k * 256 := by
    rw [pow_succ, hp1]
  rw [hp1, hp2, ← Nat.div_div_eq_div_mul]
  omega

/-- `u64_to_usize` succeeds with the exact value iff it fits `usize`. -/
@[step]
theorem u64_to_usize_spec (x : U64) :
    primitive.u64_to_usize x ⦃ r =>
      match r with
      | none => Usize.max < x.val
      | some u => u.val = x.val ⦄ := by
  unfold primitive.u64_to_usize
  simp only [lift, bind_ok]
  step as ⟨b0, hb0⟩; step as ⟨b1, hb1⟩; step as ⟨b2, hb2⟩; step as ⟨b3, hb3⟩
  step as ⟨b4, hb4⟩; step as ⟨b5, hb5⟩; step as ⟨b6, hb6⟩; step as ⟨b7, hb7⟩
  have hnb : 16 < UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  have hlo0 : (core.convert.num.FromUsizeU16.from
      (core.num.U16.from_le_bytes (Array.make 2#usize [b0, b1]))).val = x.val % 65536 := by
    simpa [hb0, hb1] using u16_pair_val x 0 (by omega)
  have hlo1 : (core.convert.num.FromUsizeU16.from
      (core.num.U16.from_le_bytes (Array.make 2#usize [b2, b3]))).val = (x.val / 65536) % 65536 := by
    simpa [hb2, hb3] using u16_pair_val x 1 (by omega)
  have hhi0 : (core.convert.num.FromUsizeU16.from
      (core.num.U16.from_le_bytes (Array.make 2#usize [b4, b5]))).val =
      (x.val / 65536 ^ 2) % 65536 := by
    simpa [hb4, hb5] using u16_pair_val x 2 (by omega)
  have hhi1 : (core.convert.num.FromUsizeU16.from
      (core.num.U16.from_le_bytes (Array.make 2#usize [b6, b7]))).val =
      (x.val / 65536 ^ 3) % 65536 := by
    simpa [hb6, hb7] using u16_pair_val x 3 (by omega)
  have hsz := usize_size_ge
  have hxlt : x.val < 2 ^ 64 := by scalar_tac
  step as ⟨i4, hi4, _⟩
  step as ⟨i5, hi5, _⟩
  step as ⟨i6, hi6, _⟩
  step as ⟨i7, hi7, _⟩
  step with usize_to_u64_spec as ⟨i8, hi8⟩
  have h16 : (2 : Nat) ^ 16 = 65536 := by norm_num
  have h32p : (2 : Nat) ^ 32 = 65536 ^ 2 := by norm_num
  have h48p : (2 : Nat) ^ 48 = 65536 ^ 3 := by norm_num
  have hi4v : i4.val = 2 ^ 16 * ((x.val / 65536) % 65536) := by
    rw [hi4, hlo1, Nat.shiftLeft_eq, Usize.size_def, Usize.numBits_def]
    rw [UScalar.size_def] at hsz
    rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have hlow : (core.convert.num.FromUsizeU16.from
      (core.num.U16.from_le_bytes (Array.make 2#usize [b0, b1])) ||| i4).val = x.val % 2 ^ 32 := by
    rw [UScalar.val_or, hlo0, hi4v, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    omega
  have hi5v : i5.val = 2 ^ 16 * ((x.val / 65536 ^ 3) % 65536) := by
    rw [hi5, hhi1, Nat.shiftLeft_eq, Usize.size_def, Usize.numBits_def]
    rw [UScalar.size_def] at hsz
    rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have hhigh : (core.convert.num.FromUsizeU16.from
      (core.num.U16.from_le_bytes (Array.make 2#usize [b4, b5])) ||| i5).val = x.val / 2 ^ 32 := by
    rw [UScalar.val_or, hhi0, hi5v, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    omega
  rcases System.Platform.numBits_eq with hbits | hbits
  · have hus : Usize.size = 2 ^ 32 := by simp [Usize.size_def, Usize.numBits_def, hbits]
    have hum : Usize.max = 2 ^ 32 - 1 := by simp [Usize.max_def, Usize.numBits_def, hbits]
    have hi7v : i7.val = 0 := by
      rw [hi7, hi6, hus, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      have : ∀ k : Nat, ((k * 2 ^ 16) % 2 ^ 32 * 2 ^ 16) % 2 ^ 32 = 0 := by
        intro k
        have hmul : (k * 2 ^ 16) % 2 ^ 32 * 2 ^ 16 =
            ((k * 2 ^ 16) % 2 ^ 32 * 2 ^ 16) := rfl
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
        have : (2 : Nat) ^ 16 * 2 ^ 16 = 2 ^ 32 := by norm_num
        rw [this, Nat.mul_mod_left]
      exact this _
    have hcomb : ((core.convert.num.FromUsizeU16.from
        (core.num.U16.from_le_bytes (Array.make 2#usize [b0, b1])) ||| i4) ||| i7).val =
        x.val % 2 ^ 32 := by
      rw [UScalar.val_or, hlow, hi7v, Nat.or_zero]
    by_cases hlt : x.val < 2 ^ 32
    · have heq : i8 = x := UScalar.eq_of_val_eq (by rw [hi8, hcomb, Nat.mod_eq_of_lt hlt])
      simp only [heq, ↓reduceIte, WP.spec_ok, hcomb, Nat.mod_eq_of_lt hlt]
    · have hne : i8 ≠ x := fun h => by
        have := congrArg UScalar.val h
        rw [hi8, hcomb] at this
        omega
      simp only [hne, ↓reduceIte, WP.spec_ok, hum]
      omega
  · have hus : Usize.size = 2 ^ 64 := by simp [Usize.size_def, Usize.numBits_def, hbits]
    have hi6v : i6.val = (x.val / 2 ^ 32) * 2 ^ 16 := by
      rw [hi6, hhigh, hus, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have hi7v : i7.val = 2 ^ 32 * (x.val / 2 ^ 32) := by
      rw [hi7, hi6v, hus, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega)]
      ring
    have hcomb : ((core.convert.num.FromUsizeU16.from
        (core.num.U16.from_le_bytes (Array.make 2#usize [b0, b1])) ||| i4) ||| i7).val = x.val := by
      rw [UScalar.val_or, hlow, hi7v, Nat.or_comm,
        ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by norm_num))]
      omega
    have heq : i8 = x := UScalar.eq_of_val_eq (by rw [hi8, hcomb])
    simp only [heq, ↓reduceIte, WP.spec_ok, hcomb]

/-- Bits representable by a `Scalar k`. -/
def Legal (k : Primitive) (n : Nat) : Prop := n < 2 ^ (8 * width k) ∧ (k = .boolean → n ≤ 1)

instance (k : Primitive) (n : Nat) : Decidable (Legal k n) := by unfold Legal; infer_instance

@[step]
theorem byte_width_spec (k : primitive.Xcdr2Primitive) :
    primitive.Xcdr2Primitive.impl.byte_width k ⦃ r => r.val = width (absKind k) ⦄ := by
  cases k <;> simp [primitive.Xcdr2Primitive.impl.byte_width, absKind, width]

/-! `width` widens `byte_width`'s octet: one evaluation lemma per kind. -/

@[simp] theorem width_I8 : primitive.Xcdr2Primitive.impl.width .I8 = ok 1#u64 := by
  simp [primitive.Xcdr2Primitive.impl.width, primitive.Xcdr2Primitive.impl.byte_width]; rfl
@[simp] theorem width_U8 : primitive.Xcdr2Primitive.impl.width .U8 = ok 1#u64 := by
  simp [primitive.Xcdr2Primitive.impl.width, primitive.Xcdr2Primitive.impl.byte_width]; rfl
@[simp] theorem width_I16 : primitive.Xcdr2Primitive.impl.width .I16 = ok 2#u64 := by
  simp [primitive.Xcdr2Primitive.impl.width, primitive.Xcdr2Primitive.impl.byte_width]; rfl
@[simp] theorem width_U16 : primitive.Xcdr2Primitive.impl.width .U16 = ok 2#u64 := by
  simp [primitive.Xcdr2Primitive.impl.width, primitive.Xcdr2Primitive.impl.byte_width]; rfl
@[simp] theorem width_I32 : primitive.Xcdr2Primitive.impl.width .I32 = ok 4#u64 := by
  simp [primitive.Xcdr2Primitive.impl.width, primitive.Xcdr2Primitive.impl.byte_width]; rfl
@[simp] theorem width_U32 : primitive.Xcdr2Primitive.impl.width .U32 = ok 4#u64 := by
  simp [primitive.Xcdr2Primitive.impl.width, primitive.Xcdr2Primitive.impl.byte_width]; rfl
@[simp] theorem width_I64 : primitive.Xcdr2Primitive.impl.width .I64 = ok 8#u64 := by
  simp [primitive.Xcdr2Primitive.impl.width, primitive.Xcdr2Primitive.impl.byte_width]; rfl
@[simp] theorem width_U64 : primitive.Xcdr2Primitive.impl.width .U64 = ok 8#u64 := by
  simp [primitive.Xcdr2Primitive.impl.width, primitive.Xcdr2Primitive.impl.byte_width]; rfl
@[simp] theorem width_F32 : primitive.Xcdr2Primitive.impl.width .F32 = ok 4#u64 := by
  simp [primitive.Xcdr2Primitive.impl.width, primitive.Xcdr2Primitive.impl.byte_width]; rfl
@[simp] theorem width_F64 : primitive.Xcdr2Primitive.impl.width .F64 = ok 8#u64 := by
  simp [primitive.Xcdr2Primitive.impl.width, primitive.Xcdr2Primitive.impl.byte_width]; rfl
@[simp] theorem width_Boolean : primitive.Xcdr2Primitive.impl.width .Boolean = ok 1#u64 := by
  simp [primitive.Xcdr2Primitive.impl.width, primitive.Xcdr2Primitive.impl.byte_width]; rfl

@[step]
theorem width_spec (k : primitive.Xcdr2Primitive) :
    primitive.Xcdr2Primitive.impl.width k ⦃ r => r.val = width (absKind k) ⦄ := by
  cases k <;> simp [absKind, width]

@[step]
theorem padding_spec (n : U64) : primitive.padding n ⦃ r => r.val = padding n.val ⦄ := by
  unfold primitive.padding
  step as ⟨a, ha⟩
  simp only [lift, bind_ok]
  step as ⟨b, hb⟩
  simp only [padding]
  have h4 : (4#u64 : U64).val = 4 := by simp
  rw [hb, core.num.U64.wrapping_sub_val_eq, u64_usize, h4, ha]
  have : n.val % 4 < 4 := Nat.mod_lt _ (by norm_num)
  omega

theorem padding_lt (n : Nat) : padding n < 4 := by unfold padding; omega

/-! `gap` and `admits` branch on the width: one evaluation lemma per kind. -/

theorem gap_I8 (p : U64) : primitive.Xcdr2Primitive.impl.gap .I8 p = ok 0#u64 := by
  simp only [primitive.Xcdr2Primitive.impl.gap, width_I8, bind_ok]; rfl

theorem gap_U8 (p : U64) : primitive.Xcdr2Primitive.impl.gap .U8 p = ok 0#u64 := by
  simp only [primitive.Xcdr2Primitive.impl.gap, width_U8, bind_ok]; rfl

theorem gap_I16 (p : U64) : primitive.Xcdr2Primitive.impl.gap .I16 p = p % 2#u64 := by
  simp only [primitive.Xcdr2Primitive.impl.gap, width_I16, bind_ok]; rfl

theorem gap_U16 (p : U64) : primitive.Xcdr2Primitive.impl.gap .U16 p = p % 2#u64 := by
  simp only [primitive.Xcdr2Primitive.impl.gap, width_U16, bind_ok]; rfl

theorem gap_I32 (p : U64) : primitive.Xcdr2Primitive.impl.gap .I32 p = primitive.padding p := by
  simp only [primitive.Xcdr2Primitive.impl.gap, width_I32, bind_ok]; rfl

theorem gap_U32 (p : U64) : primitive.Xcdr2Primitive.impl.gap .U32 p = primitive.padding p := by
  simp only [primitive.Xcdr2Primitive.impl.gap, width_U32, bind_ok]; rfl

theorem gap_I64 (p : U64) : primitive.Xcdr2Primitive.impl.gap .I64 p = primitive.padding p := by
  simp only [primitive.Xcdr2Primitive.impl.gap, width_I64, bind_ok]; rfl

theorem gap_U64 (p : U64) : primitive.Xcdr2Primitive.impl.gap .U64 p = primitive.padding p := by
  simp only [primitive.Xcdr2Primitive.impl.gap, width_U64, bind_ok]; rfl

theorem gap_F32 (p : U64) : primitive.Xcdr2Primitive.impl.gap .F32 p = primitive.padding p := by
  simp only [primitive.Xcdr2Primitive.impl.gap, width_F32, bind_ok]; rfl

theorem gap_F64 (p : U64) : primitive.Xcdr2Primitive.impl.gap .F64 p = primitive.padding p := by
  simp only [primitive.Xcdr2Primitive.impl.gap, width_F64, bind_ok]; rfl

theorem gap_Boolean (p : U64) : primitive.Xcdr2Primitive.impl.gap .Boolean p = ok 0#u64 := by
  simp only [primitive.Xcdr2Primitive.impl.gap, width_Boolean, bind_ok]; rfl

theorem admits_I8 (n : U64) : primitive.Xcdr2Primitive.impl.admits .I8 n = ok (decide (n ≤ 255#u64)) := by
  simp only [primitive.Xcdr2Primitive.impl.admits, width_I8, bind_ok]; rfl

theorem admits_U8 (n : U64) : primitive.Xcdr2Primitive.impl.admits .U8 n = ok (decide (n ≤ 255#u64)) := by
  simp only [primitive.Xcdr2Primitive.impl.admits, width_U8, bind_ok]; rfl

theorem admits_I16 (n : U64) : primitive.Xcdr2Primitive.impl.admits .I16 n = ok (decide (n ≤ 65535#u64)) := by
  simp only [primitive.Xcdr2Primitive.impl.admits, width_I16, bind_ok]; rfl

theorem admits_U16 (n : U64) : primitive.Xcdr2Primitive.impl.admits .U16 n = ok (decide (n ≤ 65535#u64)) := by
  simp only [primitive.Xcdr2Primitive.impl.admits, width_U16, bind_ok]; rfl

theorem admits_I32 (n : U64) : primitive.Xcdr2Primitive.impl.admits .I32 n = ok (decide (n ≤ 4294967295#u64)) := by
  simp only [primitive.Xcdr2Primitive.impl.admits, width_I32, bind_ok]; rfl

theorem admits_U32 (n : U64) : primitive.Xcdr2Primitive.impl.admits .U32 n = ok (decide (n ≤ 4294967295#u64)) := by
  simp only [primitive.Xcdr2Primitive.impl.admits, width_U32, bind_ok]; rfl

theorem admits_I64 (n : U64) : primitive.Xcdr2Primitive.impl.admits .I64 n = ok true := by
  simp only [primitive.Xcdr2Primitive.impl.admits, width_I64, bind_ok]; rfl

theorem admits_U64 (n : U64) : primitive.Xcdr2Primitive.impl.admits .U64 n = ok true := by
  simp only [primitive.Xcdr2Primitive.impl.admits, width_U64, bind_ok]; rfl

theorem admits_F32 (n : U64) : primitive.Xcdr2Primitive.impl.admits .F32 n = ok (decide (n ≤ 4294967295#u64)) := by
  simp only [primitive.Xcdr2Primitive.impl.admits, width_F32, bind_ok]; rfl

theorem admits_F64 (n : U64) : primitive.Xcdr2Primitive.impl.admits .F64 n = ok true := by
  simp only [primitive.Xcdr2Primitive.impl.admits, width_F64, bind_ok]; rfl

theorem admits_Boolean (n : U64) : primitive.Xcdr2Primitive.impl.admits .Boolean n = ok (decide (n ≤ 1#u64)) := by
  simp only [primitive.Xcdr2Primitive.impl.admits]

@[step]
theorem gap_spec (k : primitive.Xcdr2Primitive) (p : U64) (f : Field) (hf : f.kind = absKind k) :
    primitive.Xcdr2Primitive.impl.gap k p ⦃ r => r.val = gap p.val f ⦄ := by
  unfold gap
  rw [hf]
  cases k <;> simp only [gap_I8, gap_U8, gap_I16, gap_U16, gap_I32, gap_U32, gap_I64, gap_U64,
    gap_F32, gap_F64, gap_Boolean]
  case I8 | U8 | Boolean => simp [absKind, width]; omega
  case I16 | U16 =>
    step as ⟨r, hr⟩
    simp only [absKind, width, hr, show min 4 2 = 2 from rfl]
    omega
  all_goals
    step as ⟨r, hr⟩
    simp only [absKind, width, hr, padding]
    simp

@[step]
theorem admits_scalar_spec (k : primitive.Xcdr2Primitive) (n : U64) :
    primitive.Xcdr2Primitive.impl.admits k n ⦃ r => r = decide (Legal (absKind k) n.val) ⦄ := by
  have hn : n.val < 2 ^ 64 := by scalar_tac
  cases k <;> simp [admits_I8, admits_U8, admits_I16, admits_U16, admits_I32, admits_U32, admits_I64,
    admits_U64, admits_F32, admits_F64, admits_Boolean, Legal, absKind, width] <;> omega

/-! ## Loop unfolding: one body step followed by the named loop -/

theorem boolean_octets_loop_unfold (i : Usize) (s : Slice U8) :
    primitive.boolean_octets_loop i s =
      (do let r ← primitive.boolean_octets_loop.body s i
          match r with
          | ControlFlow.cont j => primitive.boolean_octets_loop j s
          | ControlFlow.done x => ok x) := by
  rw [primitive.boolean_octets_loop, loop.eq_1]
  congr 1
  funext r
  rcases r with j | x <;> rfl

theorem zero_octets_loop_unfold (i : Usize) (s : Slice U8) :
    primitive.zero_octets_loop i s =
      (do let r ← primitive.zero_octets_loop.body s i
          match r with
          | ControlFlow.cont j => primitive.zero_octets_loop j s
          | ControlFlow.done x => ok x) := by
  rw [primitive.zero_octets_loop, loop.eq_1]
  congr 1
  funext r
  rcases r with j | x <;> rfl

theorem array_size_loop_unfold (i : Usize) (s : Slice U32) (v : U64) :
    primitive.array_size_loop i s v =
      (do let r ← primitive.array_size_loop.body s i v
          match r with
          | ControlFlow.cont (j, w) => primitive.array_size_loop j s w
          | ControlFlow.done x => ok x) := by
  rw [primitive.array_size_loop, loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨j, w⟩ | x <;> rfl

/-! ## Boolean octets -/

theorem boolean_octets_loop_spec (s : Slice U8) :
    ∀ (t : Nat) (i : Usize), s.length - i.val = t → i.val ≤ s.length →
      ((absBytes s).take i.val).all (fun b => b == 0 || b == 1) = true →
      primitive.boolean_octets_loop i s ⦃ r =>
        r = (absBytes s).all (fun b => b == 0 || b == 1) ⦄ := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro i ht hi hall
  rw [boolean_octets_loop_unfold]
  unfold primitive.boolean_octets_loop.body
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, bind_ok, Slice.getElem?_Usize_eq]
  by_cases hin : i.val < s.length
  · have hlt : i.val < s.val.length := by simpa [Slice.length] using hin
    rw [List.getElem?_eq_getElem hlt]
    simp only
    have htake : (absBytes s).take (i.val + 1) = (absBytes s).take i.val ++ [(s.val[i.val]).bv] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hin)]
      simp [absBytes, octets]
    have hb : ((s.val[i.val]).bv == 0 || (s.val[i.val]).bv == 1) = decide ((s.val[i.val]).val ≤ 1) := by
      rw [bool_octet, u8_bv_toNat]
    split
    · rename_i hgt
      simp only [bind_ok, WP.spec_ok]
      symm
      rw [List.all_eq_false]
      refine ⟨(s.val[i.val]).bv, ?_, ?_⟩
      · simp only [absBytes, octets]; exact List.mem_map.mpr ⟨_, List.getElem_mem hlt, rfl⟩
      · rw [hb]; simp only [decide_eq_true_eq, not_le]; scalar_tac
    · rename_i hle
      simp only [lift, bind_ok]
      apply ih (s.length - (i.val + 1)) (by omega)
      · rw [usize_succ i hin (slice_len_le_max s)]
      · rw [usize_succ i hin (slice_len_le_max s)]; omega
      · rw [usize_succ i hin (slice_len_le_max s), htake, List.all_append, hall]
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, hb]
        simp only [decide_eq_true_eq]; scalar_tac
  · have hge : s.val.length ≤ i.val := by simp [Slice.length] at hin; omega
    rw [List.getElem?_eq_none hge]
    simp only [bind_ok, WP.spec_ok]
    have : i.val = (absBytes s).length := by simp [Slice.length] at hi ⊢; omega
    rw [this, List.take_length] at hall
    exact hall.symm

@[step]
theorem boolean_octets_spec (s : Slice U8) :
    primitive.boolean_octets s ⦃ r => r = (absBytes s).all (fun b => b == 0 || b == 1) ⦄ :=
  boolean_octets_loop_spec s _ 0#usize rfl (by simp) (by simp)

/-! ## Zero padding octets -/

theorem zero_octets_loop_spec (s : Slice U8) :
    ∀ (t : Nat) (i : Usize), s.length - i.val = t → i.val ≤ s.length →
      ((absBytes s).take i.val).all (fun b => b == 0) = true →
      primitive.zero_octets_loop i s ⦃ r =>
        r = (absBytes s).all (fun b => b == 0) ⦄ := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro i ht hi hall
  rw [zero_octets_loop_unfold]
  unfold primitive.zero_octets_loop.body
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, bind_ok, Slice.getElem?_Usize_eq]
  by_cases hin : i.val < s.length
  · have hlt : i.val < s.val.length := by simpa [Slice.length] using hin
    rw [List.getElem?_eq_getElem hlt]
    simp only
    have htake : (absBytes s).take (i.val + 1) = (absBytes s).take i.val ++ [(s.val[i.val]).bv] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hin)]
      simp [absBytes, octets]
    have hz : ((s.val[i.val]).bv == 0) = decide ((s.val[i.val]).val = 0) := by
      by_cases h0 : (s.val[i.val]).val = 0
      · have hbv : (s.val[i.val]).bv = 0 := BitVec.eq_of_toNat_eq (by rw [u8_bv_toNat, h0]; rfl)
        simp [hbv, h0]
      · have hbv : (s.val[i.val]).bv ≠ 0 := fun h => h0 (by rw [← u8_bv_toNat, h]; rfl)
        simp [h0]
        exact hbv
    split
    · rename_i hne
      simp only [bind_ok, WP.spec_ok]
      symm
      rw [List.all_eq_false]
      refine ⟨(s.val[i.val]).bv, ?_, ?_⟩
      · simp only [absBytes, octets]; exact List.mem_map.mpr ⟨_, List.getElem_mem hlt, rfl⟩
      · rw [hz]
        simp only [decide_eq_true_eq]
        simp only [bne_iff_ne, ne_eq] at hne
        intro h0
        apply hne
        apply UScalar.eq_of_val_eq
        simpa using h0
    · rename_i heq
      simp only [lift, bind_ok]
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
      have h0 : (s.val[i.val]).val = 0 := by simpa using congrArg UScalar.val heq
      apply ih (s.length - (i.val + 1)) (by omega)
      · rw [usize_succ i hin (slice_len_le_max s)]
      · rw [usize_succ i hin (slice_len_le_max s)]; omega
      · rw [usize_succ i hin (slice_len_le_max s), htake, List.all_append, hall]
        simp only [List.all_cons, List.all_nil, Bool.and_true, hz, h0, decide_true]
  · have hge : s.val.length ≤ i.val := by simp [Slice.length] at hin; omega
    rw [List.getElem?_eq_none hge]
    simp only [bind_ok, WP.spec_ok]
    have : i.val = (absBytes s).length := by simp [Slice.length] at hi ⊢; omega
    rw [this, List.take_length] at hall
    exact hall.symm

@[step]
theorem zero_octets_spec (s : Slice U8) :
    primitive.zero_octets s ⦃ r => r = (absBytes s).all (fun b => b == 0) ⦄ :=
  zero_octets_loop_spec s _ 0#usize rfl (by simp) (by simp)

/-! ## Member sizes -/

theorem size_absField (f : primitive.Xcdr2Field) :
    size (absField f) = width (absKind f.kind) * (f.dimensions.val.map (·.val)).prod := rfl

theorem array_size_loop_spec (s : Slice U32) (w : Nat) :
    ∀ (t : Nat) (i : Usize) (v : U64), s.length - i.val = t → i.val ≤ s.length →
      (∀ d ∈ (s.val.take i.val).map (·.val), 0 < d) →
      v.val = w * ((s.val.take i.val).map (·.val)).prod → v.val < 2 ^ 32 →
      primitive.array_size_loop i s v ⦃ r =>
        r.map (·.val) = if (∀ d ∈ s.val.map (·.val), 0 < d) ∧ w * (s.val.map (·.val)).prod < 2 ^ 32
          then some (w * (s.val.map (·.val)).prod) else none ⦄ := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro i v ht hi hpos hv hv32
  rw [array_size_loop_unfold]
  unfold primitive.array_size_loop.body
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, bind_ok, Slice.getElem?_Usize_eq]
  by_cases hin : i.val < s.length
  · have hlt : i.val < s.val.length := by simpa [Slice.length] using hin
    rw [List.getElem?_eq_getElem hlt]
    simp only
    have htake : (s.val.take (i.val + 1)).map (·.val) =
        (s.val.take i.val).map (·.val) ++ [(s.val[i.val]).val] := by
      simp only [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_cons, List.map_nil]
    have hfull : s.val.map (·.val) = (s.val.take i.val).map (·.val) ++
        (s.val.drop i.val).map (·.val) := by
      rw [← List.map_append, List.take_append_drop]
    have hdrop : (s.val.drop i.val).map (·.val) =
        (s.val[i.val]).val :: (s.val.drop (i.val + 1)).map (·.val) := by
      rw [List.drop_eq_getElem_cons hlt, List.map_cons]
    split
    · rename_i hz
      simp only [bind_ok, WP.spec_ok, Option.map_none]
      have : ¬ ∀ d ∈ s.val.map (·.val), 0 < d := by
        intro h
        have := h (s.val[i.val]).val (List.mem_map.mpr ⟨_, List.getElem_mem hlt, rfl⟩)
        have : (s.val[i.val]).val = 0 := by simpa using congrArg UScalar.val hz
        omega
      rw [ite_eq_right (fun h => this h.1)]
    · rename_i hz
      have hd : 0 < (s.val[i.val]).val := by
        have : (s.val[i.val]).val ≠ 0 := by
          intro h; apply hz; apply UScalar.eq_of_val_eq; simpa using h
        omega
      simp only [lift, bind_ok]
      have hdl : (s.val[i.val]).val < 2 ^ 32 := by scalar_tac
      have hmul : (core.num.U64.wrapping_mul v (core.convert.num.FromU64U32.from s.val[i.val])).val
          = v.val * (s.val[i.val]).val := by
        rw [core.num.U64.wrapping_mul_val_eq, core.convert.num.FromU64U32.from_val_eq, u64_usize]
        apply Nat.mod_eq_of_lt
        have : v.val * (s.val[i.val]).val < 2 ^ 32 * 2 ^ 32 :=
          Nat.mul_lt_mul'' hv32 hdl
        omega
      have hprod : v.val * (s.val[i.val]).val = w * ((s.val.take (i.val + 1)).map (·.val)).prod := by
        rw [htake, List.prod_append, hv]; simp [Nat.mul_assoc]
      split
      · rename_i hge
        simp only [bind_ok, WP.spec_ok, Option.map_none]
        have hge' : 2 ^ 32 ≤ w * ((s.val.take (i.val + 1)).map (·.val)).prod := by
          rw [← hprod, ← hmul]
          have : primitive.LENGTH_LIMIT.val = 2 ^ 32 := by
            simp [primitive.LENGTH_LIMIT]
          scalar_tac
        by_cases hall : ∀ d ∈ s.val.map (·.val), 0 < d
        · have hrest : 0 < ((s.val.drop (i.val + 1)).map (·.val)).prod := by
            apply List.prod_pos
            intro d hd'
            apply hall
            rw [hfull, hdrop]
            simp only [List.mem_append, List.mem_cons]
            right; right; exact hd'
          have : w * ((s.val.take (i.val + 1)).map (·.val)).prod ≤ w * (s.val.map (·.val)).prod := by
            rw [show s.val.map (·.val) = (s.val.take (i.val + 1)).map (·.val) ++
              (s.val.drop (i.val + 1)).map (·.val) by rw [← List.map_append, List.take_append_drop],
              List.prod_append, ← Nat.mul_assoc]
            exact Nat.le_mul_of_pos_right _ hrest
          rw [ite_eq_right (fun h => absurd h.2 (by omega))]
        · rw [ite_eq_right (fun h => hall h.1)]
      · rename_i hlt32
        have hlt32' : (core.num.U64.wrapping_mul v (core.convert.num.FromU64U32.from s.val[i.val])).val
            < 2 ^ 32 := by
          have : primitive.LENGTH_LIMIT.val = 2 ^ 32 := by simp [primitive.LENGTH_LIMIT]
          scalar_tac
        simp only [bind_ok]
        apply ih (s.length - (i.val + 1)) (by omega)
        · rw [usize_succ i hin (slice_len_le_max s)]
        · rw [usize_succ i hin (slice_len_le_max s)]; omega
        · rw [usize_succ i hin (slice_len_le_max s), htake]
          intro d hd'
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd'
          rcases hd' with hd' | hd'
          · exact hpos d hd'
          · omega
        · rw [usize_succ i hin (slice_len_le_max s), hmul, hprod]
        · exact hlt32'
  · have hge : s.val.length ≤ i.val := by simp [Slice.length] at hin; omega
    rw [List.getElem?_eq_none hge]
    simp only [bind_ok, WP.spec_ok, Option.map_some]
    have hi' : i.val = s.val.length := by simp [Slice.length] at hi; omega
    rw [hi', List.take_length] at hpos hv
    rw [ite_eq_left ⟨hpos, by rw [← hv]; exact hv32⟩, hv]

/-- `array_size` multiplies the width by positive dimensions while the product stays below 2^32. -/
@[step]
theorem array_size_spec (w : U64) (s : Slice U32) (hw : w.val < 2 ^ 32) :
    primitive.array_size w s ⦃ r =>
      r.map (·.val) = if (∀ d ∈ s.val.map (·.val), 0 < d) ∧ w.val * (s.val.map (·.val)).prod < 2 ^ 32
        then some (w.val * (s.val.map (·.val)).prod) else none ⦄ :=
  array_size_loop_spec s w.val s.length 0#usize w (by simp) (by simp) (by simp) (by simp) hw

/-- `size` is the spec's `size` exactly when the member is `Sized`, and `None` otherwise. -/
@[step]
theorem size_spec (f : primitive.Xcdr2Field) :
    primitive.Xcdr2Field.impl.size f ⦃ r =>
      r.map (·.val) = if Sized (absField f) then some (size (absField f)) else none ⦄ := by
  unfold primitive.Xcdr2Field.impl.size
  step as ⟨w, hw⟩
  have hw8 : width (absKind f.kind) ≤ 8 := by cases f.kind <;> simp [absKind, width]
  apply WP.spec_mono (array_size_spec w f.dimensions (by rw [hw]; omega))
  intro r hr
  rw [hr, hw]
  simp [Sized, size, absField]

theorem size_some {f : primitive.Xcdr2Field} {r : Option U64}
    (h : r.map (·.val) = if Sized (absField f) then some (size (absField f)) else none) :
    (r = none ↔ ¬ Sized (absField f)) ∧ ∀ v, r = some v → Sized (absField f) ∧ v.val = size (absField f) := by
  split at h
  · rename_i hs
    cases r with
    | none => simp at h
    | some v => simp at h; simp [hs, h]
  · rename_i hs
    cases r with
    | none => simp [hs]
    | some v => simp at h

/-- `admits` decides `validBits` for a `Sized` member and refuses every other member. -/
@[step]
theorem admits_spec (f : primitive.Xcdr2Field) (bits : Slice U8) :
    primitive.Xcdr2Field.impl.admits f bits ⦃ r =>
      r = (decide (Sized (absField f)) && validBits (absField f) (absBytes bits)) ⦄ := by
  unfold primitive.Xcdr2Field.impl.admits
  step as ⟨o, ho⟩
  have ⟨hn, hs⟩ := size_some ho
  cases o with
  | none =>
    simp only [WP.spec_ok]
    have : ¬ Sized (absField f) := hn.mp rfl
    simp [this]
  | some v =>
    have ⟨hsz, hv⟩ := hs v rfl
    step with usize_to_u64_spec as ⟨len64, hlen64⟩
    have hlen : (len64 = v) ↔ bits.length = size (absField f) := by
      constructor
      · intro h
        have := congrArg UScalar.val h
        rw [hlen64, Slice.len_val] at this
        exact this.trans hv
      · intro h
        apply UScalar.eq_of_val_eq
        rw [hlen64, Slice.len_val, hv]
        exact h
    by_cases hb : bits.length = size (absField f)
    · rw [ite_eq_left (hlen.mpr hb)]
      have hbool : validBits (absField f) (absBytes bits) =
          (!decide (absKind f.kind = .boolean) ||
            (absBytes bits).all (fun b => b == 0 || b == 1)) := by
        have h1 : (absBytes bits).length = size (absField f) := by simpa using hb
        unfold validBits
        rw [decide_eq_true h1, Bool.true_and]
        have h2 : (absField f).kind = absKind f.kind := rfl
        rw [h2]
        by_cases hk : absKind f.kind = .boolean <;> simp [hk]
      rw [hbool]
      cases hk : f.kind
      case Boolean =>
        apply WP.spec_mono (boolean_octets_spec bits)
        intro r hr
        rw [hr]
        simp [hsz, absKind]
      all_goals simp [hsz, absKind]
    · rw [ite_eq_right (fun h => hb (hlen.mp h))]
      simp [validBits, hb, hsz]

/-- `placement` finds the gap and extent of a `Sized` member when the cursor is below 2^32. -/
@[step]
theorem placement_spec (f : primitive.Xcdr2Field) (c : U64) :
    primitive.Xcdr2Field.impl.placement f c ⦃ r =>
      match r with
      | none => ¬ (c.val < 2 ^ 32 ∧ Sized (absField f))
      | some (a, b) => c.val < 2 ^ 32 ∧ Sized (absField f) ∧
          a.val = c.val + gap (8 + c.val) (absField f) ∧ b.val = a.val + size (absField f) ⦄ := by
  unfold primitive.Xcdr2Field.impl.placement
  have hL : primitive.LENGTH_LIMIT.val = 2 ^ 32 := by simp [primitive.LENGTH_LIMIT]
  split
  · simp only [WP.spec_ok]; rename_i h; scalar_tac
  · rename_i h
    have hc : c.val < 2 ^ 32 := by scalar_tac
    step as ⟨o, ho⟩
    have ⟨hn, hs⟩ := size_some ho
    cases o with
    | none => simp only [WP.spec_ok]; exact fun ⟨_, h⟩ => hn.mp rfl h
    | some v =>
      have ⟨hsz, hv⟩ := hs v rfl
      simp only
      step with gap_spec f.kind c (absField f) rfl as ⟨g, hg⟩
      simp only [lift, bind_ok, WP.spec_ok]
      have hg3 := gap_le c.val (absField f)
      have hsz32 := hsz.2
      rw [gap_add_eight]
      refine ⟨hc, hsz, ?_, ?_⟩
      · rw [u64_wadd _ _ (by omega), hg]
      · rw [u64_wadd _ _ (by rw [u64_wadd _ _ (by omega)]; omega), hv]

/-! ## Constructors -/

@[step]
theorem array_spec (l : Slice U8) (k : primitive.Xcdr2Primitive) (d : Slice U32) :
    primitive.Xcdr2Field.impl.array l k d ⦃ r => r = ⟨l, k, d, false, none⟩ ∧
      absField r = ⟨absLabel l, absKind k, d.val.map (·.val), false, none⟩ ⦄ := by
  simp [primitive.Xcdr2Field.impl.array, absField]

@[step]
theorem scalar_spec (l : Slice U8) (k : primitive.Xcdr2Primitive) :
    primitive.Xcdr2Field.impl.scalar l k ⦃ r => r.label = l ∧ r.kind = k ∧ r.dimensions.val = [] ∧
      absField r = ⟨absLabel l, absKind k, [], false, none⟩ ⦄ := by
  simp [primitive.Xcdr2Field.impl.scalar, primitive.Xcdr2Field.impl.array, absField, lift,
    Array.to_slice, Std.Array.empty]

@[step]
theorem str_as_bytes_spec (s : Str) :
    core.str.Str.impl.as_bytes s ⦃ r => r = s ⦄ := by
  unfold core.str.Str.impl.as_bytes
  exact (WP.spec_ok (x := (s : Slice U8))).mpr rfl

@[step]
theorem from_str_spec (label : Str) (k : primitive.Xcdr2Primitive) :
    primitive.Xcdr2Field.Insts.CoreConvertFromPairSharedAStrXcdr2Primitive.from (label, k) ⦃ r =>
      r.label = label ∧ r.kind = k ∧ r.dimensions.val = [] ∧
      absField r = ⟨absLabel label, absKind k, [], false, none⟩ ⦄ := by
  unfold primitive.Xcdr2Field.Insts.CoreConvertFromPairSharedAStrXcdr2Primitive.from
  step with str_as_bytes_spec as ⟨s, hs⟩
  subst hs
  exact scalar_spec s k

/-! ## Frame header -/

/-- The header octets of `frame` for a body of `n` octets. -/
def headerOctets (n : Nat) : Bytes := 0 :: 9 :: 0 :: BitVec.ofNat 8 (padding n) :: writeLE 4 n

theorem frame_eq (body : Bytes) :
    frame body = headerOctets body.length ++ (body ++ List.replicate (padding body.length) 0) := rfl

theorem frame_length (body : Bytes) :
    (frame body).length = 8 + body.length + padding body.length := by
  simp [frame, writeLE_length]
  omega

theorem frame_take_eight (body : Bytes) : (frame body).take 8 = headerOctets body.length := by
  rw [frame_eq]
  have : (headerOctets body.length).length = 8 := by simp [headerOctets, writeLE_length]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- Invariant of every `Xcdr2Encoded`. Its field is private and `new` is its only constructor,
which keeps the DHEADER below 2^32 (`encoded_new_spec`). Clones return their argument. -/
def EncodedOK (e : primitive.Xcdr2Encoded) : Prop := e.delimiter.val < 2 ^ 32

@[step]
theorem encoded_new_spec (n : U64) :
    primitive.Xcdr2Encoded.impl.new n ⦃ r =>
      match r with
      | none => 2 ^ 32 ≤ n.val
      | some e => e.delimiter = n ∧ EncodedOK e ⦄ := by
  unfold primitive.Xcdr2Encoded.impl.new
  have hL : primitive.LENGTH_LIMIT.val = 2 ^ 32 := by simp [primitive.LENGTH_LIMIT]
  split
  · simp; scalar_tac
  · simp only [WP.spec_ok, EncodedOK, true_and]
    scalar_tac

/-- The header octets are the spec's `frame` header for the stored DHEADER. -/
@[step]
theorem encoded_header_spec (e : primitive.Xcdr2Encoded) :
    primitive.Xcdr2Encoded.impl.header e ⦃ a => octets a.val = headerOctets e.delimiter.val ∧
      ∀ body : Bytes, body.length = e.delimiter.val → octets a.val = (frame body).take 8 ⦄ := by
  unfold primitive.Xcdr2Encoded.impl.header
  simp only [lift, bind_ok]
  step as ⟨b0, hb0⟩
  step as ⟨b1, hb1⟩
  step as ⟨b2, hb2⟩
  step as ⟨b3, hb3⟩
  step as ⟨p, hp⟩
  step as ⟨pad, hpad⟩
  have h0 : b0.bv = BitVec.ofNat 8 e.delimiter.val := by
    rw [hb0]
    exact to_le_bytes_getElem_bv e.delimiter 0 (by omega)
  have h1 : b1.bv = BitVec.ofNat 8 (e.delimiter.val / 256) := by
    rw [hb1]
    exact to_le_bytes_getElem_bv e.delimiter 1 (by omega)
  have h2 : b2.bv = BitVec.ofNat 8 (e.delimiter.val / 256 / 256) := by
    rw [hb2]
    exact to_le_bytes_getElem_bv e.delimiter 2 (by omega)
  have h3 : b3.bv = BitVec.ofNat 8 (e.delimiter.val / 256 / 256 / 256) := by
    rw [hb3]
    exact to_le_bytes_getElem_bv e.delimiter 3 (by omega)
  have hp0 : pad.bv = BitVec.ofNat 8 (padding e.delimiter.val) := by
    rw [hpad, ← hp]
    exact to_le_bytes_getElem_bv p 0 (by omega)
  have h : octets (Array.make 8#usize [0#u8, 9#u8, 0#u8, pad, b0, b1, b2, b3]).val =
      headerOctets e.delimiter.val := by
    simp only [headerOctets, octets, Array.make, Array.from_val, writeLE, List.map_cons,
      List.map_nil, h0, h1, h2, h3, hp0]
    rfl
  refine ⟨h, fun body hb => ?_⟩
  rw [h, frame_take_eight, hb]

@[step]
theorem encoded_body_length_spec (e : primitive.Xcdr2Encoded) :
    primitive.Xcdr2Encoded.impl.body_length e ⦃ r => r = e.delimiter ⦄ := by
  simp [primitive.Xcdr2Encoded.impl.body_length]

@[step]
theorem encoded_padding_spec (e : primitive.Xcdr2Encoded) :
    primitive.Xcdr2Encoded.impl.padding e ⦃ r => r.val = padding e.delimiter.val ⦄ := by
  unfold primitive.Xcdr2Encoded.impl.padding
  exact padding_spec _

/-- Under the constructor invariant the frame length is exact: no `u64` wrap-around. -/
@[step]
theorem encoded_length_spec (e : primitive.Xcdr2Encoded) (h : EncodedOK e) :
    primitive.Xcdr2Encoded.impl.length e ⦃ r =>
      r.val = 8 + e.delimiter.val + padding e.delimiter.val ∧
        ∀ body : Bytes, body.length = e.delimiter.val → r.val = (frame body).length ⦄ := by
  unfold primitive.Xcdr2Encoded.impl.length
  simp only [lift, bind_ok]
  step as ⟨p, hp⟩
  have h8 : (8#u64 : U64).val = 8 := by simp
  have hp4 := padding_lt e.delimiter.val
  have hw : (core.num.U64.wrapping_add e.delimiter 8#u64).val = e.delimiter.val + 8 := by
    rw [u64_wadd _ _ (by rw [h8]; unfold EncodedOK at h; omega), h8]
  rw [u64_wadd _ _ (by rw [hw, hp]; unfold EncodedOK at h; omega), hw, hp]
  refine ⟨by omega, fun body hb => ?_⟩
  rw [frame_length, hb]
  omega

/-! ## Equality -/

theorem xcdr2_primitive_eq_spec (a b : primitive.Xcdr2Primitive) :
    primitive.Xcdr2Primitive.Insts.CoreCmpPartialEqXcdr2Primitive.eq a b ⦃ r =>
      (r = true ↔ a = b) ⦄ := by
  cases a <;> cases b <;>
    simp [primitive.Xcdr2Primitive.Insts.CoreCmpPartialEqXcdr2Primitive.eq,
      primitive.Xcdr2Primitive.read_discriminant]

theorem xcdr2_encoded_eq_spec (a b : primitive.Xcdr2Encoded) :
    primitive.Xcdr2Encoded.Insts.CoreCmpPartialEqXcdr2Encoded.eq a b ⦃ r =>
      (r = true ↔ a = b) ⦄ := by
  obtain ⟨x⟩ := a
  obtain ⟨y⟩ := b
  simp [primitive.Xcdr2Encoded.Insts.CoreCmpPartialEqXcdr2Encoded.eq]

end UpWireXcdr2Core

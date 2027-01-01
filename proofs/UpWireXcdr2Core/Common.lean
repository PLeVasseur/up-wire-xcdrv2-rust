-- SPDX-License-Identifier: Apache-2.0
import UpWireXcdrv2.Funs
import UPProtocol.Spec.Wires.Xcdr

/-!
# Shared refinement vocabulary

`ok_of_spec` turns Aeneas's total-correctness triple `m ⦃ r => P r ⦄` into the plain statement
`∃ r, m = ok r ∧ P r`: the extracted Rust function terminates without panic, overflow or
divergence, and its result satisfies `P`.

Rust values are mapped into the frozen `UPProtocol.Wires.XCDR2` vocabulary:
* `absBytes`: a `&[u8]` as the spec's `Bytes` (`List (BitVec 8)`).
* `absLabel`: member names are compared octet for octet. Each octet becomes the character with
  the same code point, an injective map, so name equality and `Nodup` are preserved exactly.
* `absField`/`absSchema`/`absValue`: field declarations, schemas and member values.
* `Sized f`: the member has positive dimensions and a size below 2^32, the sizes Rust represents.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Wires UPProtocol.Wires.XCDR2

namespace UpWireXcdr2Core

theorem ok_of_spec {α} {m : Result α} {p : α → Prop} (h : WP.spec m p) : ∃ r, m = ok r ∧ p r := by
  revert h
  refine Result.cases (motive := fun m => WP.spec m p → ∃ r, m = ok r ∧ p r) m ?_ ?_ ?_
  · intro r h; exact ⟨r, rfl, by simpa using h⟩
  · intro i k h; simp at h
  · intro h; simp at h

/-- Rust element primitive as the spec's `Primitive`. -/
def absKind : primitive.Xcdr2Primitive → Primitive
  | .I8 => .i8
  | .U8 => .u8
  | .I16 => .i16
  | .U16 => .u16
  | .I32 => .i32
  | .U32 => .u32
  | .I64 => .i64
  | .U64 => .u64
  | .F32 => .f32
  | .F64 => .f64
  | .Boolean => .boolean

theorem absKind_boolean (k : primitive.Xcdr2Primitive) :
    absKind k = .boolean ↔ k = .Boolean := by
  cases k <;> simp [absKind]

/-- Octets of a Rust byte list. -/
def octets (l : List U8) : Bytes := l.map U8.bv

/-- Rust `&[u8]` as the spec's `Bytes`. -/
def absBytes (s : Slice U8) : Bytes := octets s.val

/-- Member names: octet `n` is the character with code point `n`. -/
def absLabel (s : Slice U8) : String := String.ofList (s.val.map fun x => Char.ofNat x.val)

/-- A Rust member declaration as the spec's `Field`. -/
def absField (f : primitive.Xcdr2Field) : Field :=
  ⟨absLabel f.label, absKind f.kind, f.dimensions.val.map (·.val), f.mandatory,
    f.default_bits.map absBytes⟩

/-- Rust member declarations as the spec's `Schema`. -/
def absSchema (l : List primitive.Xcdr2Field) : Schema := l.map absField

/-- Rust member values as the spec's `Value`. -/
def absValue (l : List (Slice U8)) : Value := l.map absBytes

theorem absSchema_cons (f : primitive.Xcdr2Field) (l : List primitive.Xcdr2Field) :
    absSchema (f :: l) = absField f :: absSchema l := rfl

theorem absValue_cons (v : Slice U8) (l : List (Slice U8)) :
    absValue (v :: l) = absBytes v :: absValue l := rfl

/-- Sizes the Rust core represents: positive dimensions and a member size below 2^32. -/
def Sized (f : Field) : Prop := (∀ d ∈ f.dimensions, 0 < d) ∧ size f < 2 ^ 32

instance (f : Field) : Decidable (Sized f) := by unfold Sized; infer_instance

/-! ## Scalars and lists -/

theorem u64_size : U64.size = 2 ^ 64 := by rw [U64.size_def, U64.numBits_def]; rfl
theorem u64_usize : UScalar.size .U64 = 2 ^ 64 := by rw [UScalar.size_def]; rfl
theorem u8_bv_eq (x : U8) : x.bv = BitVec.ofNat 8 x.val := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have : x.val = x.bv.toNat := rfl
  rw [← this]
  have : x.val < 2 ^ 8 := by scalar_tac
  omega

theorem u8_bv_toNat (x : U8) : x.bv.toNat = x.val := rfl

theorem usize_size_ge : 2 ^ 32 ≤ UScalar.size .Usize := by
  rw [UScalar.size_def]
  cases System.Platform.numBits_eq <;> simp [*]

theorem usize_max_eq : Usize.max + 1 = UScalar.size .Usize := by
  rw [Usize.max_def, Usize.numBits_def, UScalar.size_def]
  have : 0 < 2 ^ UScalarTy.Usize.numBits := by simp
  omega

theorem slice_len_le_max {α} (s : Slice α) : s.length ≤ Usize.max := by
  simp [Slice.length]

/-- A `usize` increment of an in-range index is exact. -/
theorem usize_succ (i : Usize) {n : Nat} (h : i.val < n) (hn : n ≤ Usize.max) :
    (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
  rw [core.num.Usize.wrapping_add_val_eq]
  have h1 : (1#usize : Usize).val = 1 := by simp
  rw [h1]
  apply Nat.mod_eq_of_lt
  have := usize_max_eq
  omega

theorem u64_wadd (a b : U64) (h : a.val + b.val < 2 ^ 64) :
    (core.num.U64.wrapping_add a b).val = a.val + b.val := by
  rw [core.num.U64.wrapping_add_val_eq, u64_usize]
  exact Nat.mod_eq_of_lt h

/-- A `u64` below 2^32 converts to `usize` exactly on every supported target. -/
theorem cast_usize_small (x : U64) (h : x.val < 2 ^ 32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := usize_size_ge
  rw [UScalar.size_def] at this
  omega

theorem cast_usize_le (x : U64) {n : Nat} (h : x.val ≤ n) (hn : n ≤ Usize.max) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := usize_max_eq
  rw [UScalar.size_def] at this
  omega

theorem cast_u64_usize (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  rcases System.Platform.numBits_eq with h | h <;>
    simp [UScalarTy.numBits, h] at this ⊢ <;> omega

@[simp] theorem absBytes_length (s : Slice U8) : (absBytes s).length = s.length := by
  simp [absBytes, octets, Slice.length]

@[simp] theorem octets_length (l : List U8) : (octets l).length = l.length := by
  simp [octets]

theorem octets_append (a b : List U8) : octets (a ++ b) = octets a ++ octets b := by
  simp [octets]

theorem octets_drop (l : List U8) (n : Nat) : octets (l.drop n) = (octets l).drop n := by
  simp [octets, List.map_drop]

theorem octets_take (l : List U8) (n : Nat) : octets (l.take n) = (octets l).take n := by
  simp [octets, List.map_take]

/-- A Boolean octet test as a numeric bound. -/
theorem bool_octet (b : BitVec 8) : (b == 0 || b == 1) = decide (b.toNat ≤ 1) := by
  by_cases h : b.toNat ≤ 1
  · rcases (show b.toNat = 0 ∨ b.toNat = 1 by omega) with h0 | h1
    · have : b = 0 := BitVec.eq_of_toNat_eq (by simp [h0])
      simp [this]
    · have : b = 1 := BitVec.eq_of_toNat_eq (by simp [h1])
      simp [this]
  · have h0 : b ≠ 0 := fun e => by subst e; simp at h
    have h1 : b ≠ 1 := fun e => by subst e; simp at h
    simp only [h, decide_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨h0, h1⟩

/-! ## Spec arithmetic -/

/-- The body starts eight octets into the frame, a multiple of every alignment. -/
theorem gap_add_eight (p : Nat) (f : Field) : gap (8 + p) f = gap p f := by
  unfold gap
  cases hk : f.kind <;> simp [width] <;> omega

theorem gap_le (p : Nat) (f : Field) : gap p f ≤ 3 := by
  unfold gap
  cases f.kind <;> simp [width] <;> omega

theorem width_pos (k : Primitive) : 0 < width k := by cases k <;> simp [width]

theorem readLE_lt : ∀ (l : Bytes), readLE l < 2 ^ (8 * l.length)
  | [] => by simp [readLE]
  | b :: bs => by
    have ih := readLE_lt bs
    have hb := b.isLt
    simp only [readLE, List.length_cons]
    rw [Nat.mul_succ, Nat.pow_add]
    have : (2 : Nat) ^ 8 = 256 := by norm_num
    rw [this]
    omega

theorem writeLE_length : ∀ (w n : Nat), (writeLE w n).length = w
  | 0, _ => rfl
  | w + 1, n => by simp [writeLE, writeLE_length w]

theorem readLE_writeLE : ∀ (w n : Nat), n < 2 ^ (8 * w) → readLE (writeLE w n) = n
  | 0, n, h => by simp at h; simp [writeLE, readLE, h]
  | w + 1, n, h => by
    simp only [writeLE, readLE, BitVec.toNat_ofNat]
    have : n / 256 < 2 ^ (8 * w) := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      have : (2 : Nat) ^ (8 * (w + 1)) = 2 ^ (8 * w) * 256 := by
        rw [Nat.mul_succ, Nat.pow_add]
      omega
    rw [readLE_writeLE w (n / 256) this]
    have : (2 : Nat) ^ 8 = 256 := by norm_num
    rw [this]
    omega

theorem writeLE_add : ∀ (a b n : Nat), writeLE (a + b) n = writeLE a n ++ writeLE b (n / 256 ^ a)
  | 0, b, n => by simp [writeLE]
  | a + 1, b, n => by
    rw [show a + 1 + b = (a + b) + 1 by omega, writeLE, writeLE_add a b (n / 256), writeLE,
      Nat.div_div_eq_div_mul, Nat.pow_succ', List.cons_append]

theorem writeLE_zero : ∀ (w : Nat), writeLE w 0 = List.replicate w 0
  | 0 => rfl
  | w + 1 => by simp [writeLE, writeLE_zero w, List.replicate_succ]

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

theorem to_le_bytes_getElem_bv (v : U64) (i : Nat) (hi : i < 8) :
    ((core.num.U64.to_le_bytes v).val[i]'(by simp; exact hi)).bv =
      (writeLE 8 v.val)[i]'(by rw [writeLE_length]; exact hi) := by
  have h := to_le_bytes_octets v
  have hget := congrArg (fun l => l[i]?) h
  have h1 : (octets (core.num.U64.to_le_bytes v).val)[i]? =
      some ((core.num.U64.to_le_bytes v).val[i]'(by simp; exact hi)).bv := by
    simp [octets, hi]
  have h2 : (writeLE 8 v.val)[i]? = some ((writeLE 8 v.val)[i]'(by rw [writeLE_length]; exact hi)) := by
    rw [List.getElem?_eq_getElem]
  rw [h1, h2, Option.some.injEq] at hget
  exact hget

end UpWireXcdr2Core

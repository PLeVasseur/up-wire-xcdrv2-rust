-- SPDX-License-Identifier: Apache-2.0
import UpWireXcdr2Core.Bounds

/-!
# `up_wire_xcdrv2::codec` encoding refines `wellFormed`, `pack`, `frame` and `encode`

`WireOK w limit` is the invariant of every `Xcdr2Wire` built by `Xcdr2Wire::new` (its fields
are private): the declaration satisfies `validSchema limit` and the stored sizes are the spec's
`bodyLength 8` and `extent`.

The encoder zero-fills the whole frame, writes the header and then writes each member after its
gap with the bounded loop `write_members`. `pack_spec` shows that writing members into a zeroed region yields exactly the spec's
`pack`, including its zero gaps.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Wires UPProtocol.Wires.XCDR2

namespace UpWireXcdr2Core
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false

/-- Invariant of every wire accepted at setup. -/
def WireOK (w : codec.Xcdr2Wire) (limit : Nat) : Prop :=
  validSchema limit (absSchema w.members.val) = true ∧
    w.sizes.delimiter.val = bodyLength 8 (absSchema w.members.val) ∧
    w.sizes.frame_length.val = extent (absSchema w.members.val)

/-! ## Facts about accepted declarations -/

theorem validSchema_facts {limit : Nat} {s : Schema} (h : validSchema limit s = true) :
    s.length ≤ 268402688 ∧ (s.map Field.name).Nodup ∧ bodyLength 8 s < 2 ^ 32 ∧
      8 + bodyLength 8 s + padding (bodyLength 8 s) ≤ limit ∧ ∀ g ∈ s, Sized g := by
  unfold validSchema at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨hl, ⟨hn, hb, he⟩, ha⟩ := h
  refine ⟨hl, hn, hb, he, ?_⟩
  intro g hg
  have := List.all_eq_true.mp ha g hg
  rw [Bool.and_eq_true, List.all_eq_true] at this
  refine ⟨fun d hd => by simpa using this.1 d hd, ?_⟩
  have := size_le_bodyLength 8 s g hg
  omega

/-! ## List surgery -/

theorem setSlice_eq {α} (s s' : List α) (i : Nat) (h : i + s'.length ≤ s.length) :
    s.setSlice! i s' = s.take i ++ s' ++ s.drop (i + s'.length) := by
  unfold List.setSlice!
  have : min s'.length (s.length - i) = s'.length := by omega
  simp only [this, List.take_length]

theorem setSlice_zeros {α} (A B w : List α) (z : α) (m g : Nat) (h : g + w.length ≤ m) :
    (A ++ List.replicate m z ++ B).setSlice! (A.length + g) w =
      A ++ List.replicate g z ++ w ++ List.replicate (m - g - w.length) z ++ B := by
  rw [setSlice_eq _ _ _ (by simp; omega)]
  have h1 : (A ++ List.replicate m z ++ B).take (A.length + g) = A ++ List.replicate g z := by
    rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega),
      Nat.add_sub_cancel_left, List.take_append, List.take_replicate]
    simp only [List.length_replicate]
    rw [show g - m = 0 by omega, List.take_zero, List.append_nil, Nat.min_eq_left (by omega)]
  have h2 : (A ++ List.replicate m z ++ B).drop (A.length + g + w.length) =
      List.replicate (m - g - w.length) z ++ B := by
    rw [List.append_assoc, List.drop_append, List.drop_of_length_le (by omega),
      List.nil_append, show A.length + g + w.length - A.length = g + w.length by omega,
      List.drop_append, List.drop_replicate, List.length_replicate,
      show g + w.length - m = 0 by omega, List.drop_zero]
    congr 2
    omega
  rw [h1, h2]
  simp

theorem octets_setSlice (l : List U8) (i : Nat) (w : List U8) :
    octets (l.setSlice! i w) = (octets l).setSlice! i (octets w) := by
  simp [octets, List.map_setSlice!]

theorem octets_replicate (n : Nat) : octets (List.replicate n 0#u8) = List.replicate n 0 := by
  simp [octets]

/-! ## Member values -/

/-- Exact arity, `Sized` members and full-width legal bits. -/
def AdmitsAll : List primitive.Xcdr2Field → List (Slice U8) → Prop
  | [], [] => True
  | f :: fs, v :: vs => (Sized (absField f) ∧ validBits (absField f) (absBytes v) = true) ∧
      AdmitsAll fs vs
  | _, _ => False

theorem admitsAll_iff : ∀ (l : List primitive.Xcdr2Field) (vs : List (Slice U8)),
    AdmitsAll l vs ↔ (∀ f ∈ l, Sized (absField f)) ∧ wellFormed (absSchema l) (absValue vs) = true
  | [], [] => by simp [AdmitsAll, absSchema, absValue, wellFormed]
  | [], _ :: _ => by simp [AdmitsAll, absSchema, absValue, wellFormed]
  | _ :: _, [] => by simp [AdmitsAll, absSchema, absValue, wellFormed]
  | f :: fs, v :: vs => by
    simp only [AdmitsAll, admitsAll_iff fs vs, absSchema, absValue, List.map_cons, wellFormed,
      Bool.and_eq_true, List.forall_mem_cons]
    tauto

theorem pack_length : ∀ (p : Nat) (s : Schema) (v : Value), wellFormed s v = true →
    (pack p s v).length = bodyLength p s
  | _, [], [], _ => rfl
  | p, f :: fs, b :: bs, h => by
    simp only [wellFormed, Bool.and_eq_true] at h
    have hb : b.length = size f := by
      have := h.1
      simp only [validBits, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
    simp only [pack, bodyLength, List.length_append, List.length_replicate,
      pack_length _ fs bs h.2, hb]
    omega
  | _, [], _ :: _, h => by simp [wellFormed] at h
  | _, _ :: _, [], h => by simp [wellFormed] at h

/-- Position of the first value that is not legal for its member, counting from `k`. -/
def firstInvalid (k : Nat) : Schema → Value → Option Nat
  | f :: fs, b :: bs => if Sized f ∧ validBits f b = true then firstInvalid (k + 1) fs bs else some k
  | _, _ => none

theorem firstInvalid_none : ∀ (k : Nat) (l : List primitive.Xcdr2Field) (vs : List (Slice U8)),
    l.length = vs.length → (firstInvalid k (absSchema l) (absValue vs) = none ↔ AdmitsAll l vs)
  | _, [], [], _ => by simp [firstInvalid, AdmitsAll, absSchema]
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h
  | k, f :: fs, v :: vs, h => by
    have ih := firstInvalid_none (k + 1) fs vs (by simpa using h)
    simp only [absSchema_cons, absValue_cons, firstInvalid, AdmitsAll]
    by_cases hv : Sized (absField f) ∧ validBits (absField f) (absBytes v) = true
    · rw [ite_eq_left hv, ih]; exact ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩
    · rw [ite_eq_right hv]; simp [hv]

/-- `MemberValues::step` accepts exactly the legal values of its member. -/
theorem member_values_step_spec (fields : Slice primitive.Xcdr2Field) (values : Slice (Slice U8))
    (i : Usize) (c : U64) (hin : i.val < fields.val.length) (hin' : i.val < values.val.length) :
    codec.MemberValues.Insts.Up_wire_xcdrv2WalkMemberStepXcdr2Error.step ⟨fields, values⟩ i c ⦃ r =>
      r = if Sized (absField fields.val[i.val]) ∧
          validBits (absField fields.val[i.val]) (absBytes values.val[i.val]) = true
        then .Ok c else .Err (.InvalidValue i) ⦄ := by
  unfold codec.MemberValues.Insts.Up_wire_xcdrv2WalkMemberStepXcdr2Error.step
  rw [get_usize_eq, List.getElem?_eq_getElem hin, get_usize_eq, List.getElem?_eq_getElem hin']
  simp only [bind_ok]
  apply WP.spec_bind (admits_spec _ _)
  intro b hb
  subst hb
  by_cases hv : Sized (absField fields.val[i.val]) ∧
      validBits (absField fields.val[i.val]) (absBytes values.val[i.val]) = true
  · have : (decide (Sized (absField fields.val[i.val])) &&
        validBits (absField fields.val[i.val]) (absBytes values.val[i.val])) = true := by
      simp [hv]
    simp only [this, ↓reduceIte, WP.spec_ok]
    rw [ite_eq_left hv]
  · have : (decide (Sized (absField fields.val[i.val])) &&
        validBits (absField fields.val[i.val]) (absBytes values.val[i.val])) = false := by
      rw [Bool.eq_false_iff]; simpa using hv
    simp only [this, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    rw [ite_eq_right hv]

/-- The value walk stops at `firstInvalid`. -/
theorem member_values_walk_spec (fields : Slice primitive.Xcdr2Field) (values : Slice (Slice U8))
    (c : U64) (hlen : fields.length = values.length) :
    ∀ (t : Nat) (i : Usize), fields.length - i.val = t →
      walk.walk_loop codec.MemberValues.Insts.Up_wire_xcdrv2WalkMemberStepXcdr2Error
        ⟨fields, values⟩ (Slice.len fields) i c ⦃ r =>
          match firstInvalid i.val (absSchema (fields.val.drop i.val))
            (absValue (values.val.drop i.val)) with
          | none => r = .Ok c
          | some k => ∃ j : Usize, j.val = k ∧ r = .Err (.InvalidValue j) ⦄ := by
  have hl : (Slice.len fields).val = fields.val.length := by simp
  have hfl : fields.length = fields.val.length := rfl
  have hvl : values.length = values.val.length := rfl
  intro t
  induction t with
  | zero =>
    intro i ht
    rw [walk_end _ _ _ _ _ (by omega), List.drop_eq_nil_of_le (by omega)]
    simp [absSchema, firstInvalid]
  | succ t ih =>
    intro i ht
    have hlt : i.val < fields.val.length := by omega
    have hlt' : i.val < values.val.length := by omega
    rw [walk_next _ _ _ _ _ (by omega), drop_cons _ _ hlt, drop_cons _ _ hlt', absSchema_cons,
      absValue_cons]
    simp only [firstInvalid]
    apply WP.spec_bind (member_values_step_spec fields values i c hlt hlt')
    intro r hr
    subst hr
    by_cases hv : Sized (absField fields.val[i.val]) ∧
        validBits (absField fields.val[i.val]) (absBytes values.val[i.val]) = true
    · rw [ite_eq_left hv, ite_eq_left hv]
      have hj := usize_succ i (n := fields.length) (by omega) (slice_len_le_max fields)
      apply WP.spec_mono (ih (core.num.Usize.wrapping_add i 1#usize) (by rw [hj]; omega))
      intro r hr
      rw [hj] at hr
      exact hr
    · rw [ite_eq_right hv, ite_eq_right hv]
      simp only [WP.spec_ok]
      exact ⟨i, rfl, rfl⟩

/-! ## Writing -/

@[step]
theorem place_spec (out : Slice U8) (offset : U64) (src : Slice U8)
    (h : offset.val + src.length ≤ out.length) :
    codec.place out offset src ⦃ r => r.val = out.val.setSlice! offset.val src.val ⦄ := by
  unfold codec.place
  simp only [lift, bind_ok]
  have hmax := slice_len_le_max out
  have hc : (UScalar.cast .Usize offset).val = offset.val :=
    cast_usize_le offset (n := out.length) (by omega) hmax
  have hs : (core.num.Usize.wrapping_add (UScalar.cast .Usize offset) (Slice.len src)).val =
      offset.val + src.length := by
    rw [core.num.Usize.wrapping_add_val_eq, hc]
    have h1 : (Slice.len src).val = src.length := by simp
    rw [h1]
    apply Nat.mod_eq_of_lt
    have := usize_max_eq
    omega
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.get_mut]
  have hcond : UScalar.cast UScalarTy.Usize offset ≤
      core.num.Usize.wrapping_add (UScalar.cast UScalarTy.Usize offset) (Slice.len src) ∧
      (core.num.Usize.wrapping_add (UScalar.cast UScalarTy.Usize offset) (Slice.len src)).val ≤
        out.length := ⟨by scalar_tac, by omega⟩
  rw [ite_eq_left hcond]
  simp only [bind_ok, uncurry_apply_pair]
  unfold core.slice.Slice.copy_from_slice
  have hl : (Slice.from (out.val.slice (UScalar.cast .Usize offset).val
      (core.num.Usize.wrapping_add (UScalar.cast .Usize offset) (Slice.len src)).val)
      (by scalar_tac)).len = src.len := by
    apply UScalar.eq_of_val_eq
    have e1 : out.length = out.val.length := rfl
    have e2 : src.length = src.val.length := rfl
    simp only [Slice.len_val, Slice.length, Slice.from_val, List.slice_length, hc, hs]
    omega
  simp only [hl, ↓reduceIte, bind_ok, WP.spec_ok, uncurry_apply_pair]
  rw [dite_eq_left (by simp only [hc, hs, Slice.length]; omega)]
  simp [hc]

theorem pack_cons (p : Nat) (f : Field) (fs : Schema) (b : Bytes) (bs : Value) :
    pack p (f :: fs) (b :: bs) =
      List.replicate (gap p f) 0 ++ (b ++ pack (p + (gap p f + size f)) fs bs) := rfl

/-- `MemberValues::write` puts the member after its gap in a zeroed region and moves the cursor
past it. The gap itself is the spec's zero gap. -/
theorem member_write_spec (fields : Slice primitive.Xcdr2Field) (values : Slice (Slice U8))
    (i : Usize) (c : U64) (out : Slice U8) (A B : Bytes) (m : Nat)
    (hin : i.val < fields.val.length) (hin' : i.val < values.val.length)
    (hsz : Sized (absField fields.val[i.val]))
    (hvb : validBits (absField fields.val[i.val]) (absBytes values.val[i.val]) = true)
    (hc : c.val + bodyLength (8 + c.val) (absSchema [fields.val[i.val]]) < 2 ^ 32)
    (hA : A.length = 8 + c.val)
    (hm : bodyLength (8 + c.val) (absSchema [fields.val[i.val]]) ≤ m)
    (hout : octets out.val = A ++ List.replicate m 0 ++ B) :
    codec.MemberValues.Insts.Up_wire_xcdrv2WalkMemberWrite.write ⟨fields, values⟩ i c out ⦃ r =>
      r.1.val = c.val + bodyLength (8 + c.val) (absSchema [fields.val[i.val]]) ∧
      octets r.2.val = A ++ pack (8 + c.val) (absSchema [fields.val[i.val]])
          (absValue [values.val[i.val]]) ++
        List.replicate (m - bodyLength (8 + c.val) (absSchema [fields.val[i.val]])) 0 ++ B ⦄ := by
  unfold codec.MemberValues.Insts.Up_wire_xcdrv2WalkMemberWrite.write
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
  have hvb : (absBytes v).length = size (absField f) := by rw [absBytes_length]; exact hvl
  have hvo : (octets v.val).length = size (absField f) := hvb
  step with placement_spec as ⟨o, ho⟩
  cases o with
  | none => exfalso; apply ho; exact ⟨by omega, hsz⟩
  | some p =>
    obtain ⟨a, b⟩ := p
    obtain ⟨_, _, ha, hb⟩ := ho
    simp only [lift, bind_ok, uncurry_apply_pair]
    have h8 : (core.num.U64.wrapping_add a 8#u64).val = 8 + c.val + gap (8 + c.val) (absField f) := by
      rw [u64_wadd _ _ (by simp; omega)]; simp; omega
    have hfit : (core.num.U64.wrapping_add a 8#u64).val + v.length ≤ out.length := by
      have : out.length = A.length + m + B.length := by
        have := congrArg List.length hout; simp at this; simp [Slice.length]; omega
      rw [h8, hvl, this, hA]
      omega
    apply WP.spec_bind (place_spec out _ v hfit)
    intro out1 hout1
    simp only [WP.spec_ok]
    refine ⟨by omega, ?_⟩
    rw [hout1, octets_setSlice, hout, h8, show 8 + c.val + gap (8 + c.val) (absField f) =
      A.length + gap (8 + c.val) (absField f) by omega, setSlice_zeros _ _ _ _ _ _
      (by rw [hvo]; omega), hvo]
    simp only [absSchema, absValue, List.map_cons, List.map_nil, pack_cons, pack, List.append_nil,
      List.append_assoc]
    rw [show m - gap (8 + c.val) (absField f) - size (absField f) =
      m - (gap (8 + c.val) (absField f) + size (absField f)) by omega]
    rfl

/-- Writing the members from `i` on into a zeroed region yields the spec's `pack`. -/
theorem pack_spec (fields : Slice primitive.Xcdr2Field) (values : Slice (Slice U8)) :
    ∀ (t : Nat) (i : Usize) (c : U64) (out : Slice U8) (A B : Bytes) (m : Nat),
      fields.length - i.val = t → fields.length = values.length →
      AdmitsAll (fields.val.drop i.val) (values.val.drop i.val) →
      c.val + bodyLength (8 + c.val) (absSchema (fields.val.drop i.val)) < 2 ^ 32 →
      A.length = 8 + c.val →
      bodyLength (8 + c.val) (absSchema (fields.val.drop i.val)) ≤ m →
      octets out.val = A ++ List.replicate m 0 ++ B →
      walk.write_members_loop codec.MemberValues.Insts.Up_wire_xcdrv2WalkMemberWrite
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
    apply WP.spec_bind (member_write_spec fields values i c out A B m hlt hlt' hsz hvb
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

/-! ## Encoding -/

theorem octets_inj {a b : List U8} (h : octets a = octets b) : a = b := by
  apply List.map_injective_iff.mpr _ h
  intro x y hxy
  apply UScalar.eq_of_val_eq
  have : x.bv.toNat = y.bv.toNat := by rw [hxy]
  exact this

theorem wellFormed_length : ∀ (s : Schema) (v : Value), wellFormed s v = true →
    s.length = v.length
  | [], [], _ => rfl
  | _ :: fs, _ :: vs, h => by
    simp only [wellFormed, Bool.and_eq_true] at h
    simp [wellFormed_length fs vs h.2]
  | [], _ :: _, h => by simp [wellFormed] at h
  | _ :: _, [], h => by simp [wellFormed] at h

theorem encode_some {limit : Nat} {s : Schema} {v : Value} (hv : validSchema limit s = true)
    (hw : wellFormed s v = true) : encode limit s v = some (frame (pack 8 s v)) := by
  simp [encode, hv, hw]

theorem encode_none {limit : Nat} {s : Schema} {v : Value} (hw : wellFormed s v = false) :
    encode limit s v = none := by
  simp [encode, hw]

/-- What `encode_into` returns, and leaves in `out'`, for the declaration `s` and the value `v`. -/
def Encodes (limit : Nat) (s : Schema) (v : Value) (out out' : Slice U8) :
    core.result.Result Usize codec.Xcdr2Error → Prop
  | .Ok n => ∃ bytes, encode limit s v = some bytes ∧ n.val = bytes.length ∧
      bytes.length = extent s ∧ octets out'.val = bytes ++ octets (out.val.drop bytes.length)
  | .Err .ValueCount => s.length ≠ v.length ∧ encode limit s v = none ∧ out' = out
  | .Err (.InvalidValue k) => s.length = v.length ∧ firstInvalid 0 s v = some k.val ∧
      encode limit s v = none ∧ out' = out
  | .Err .OutputTooSmall =>
      (∃ bytes, encode limit s v = some bytes ∧ out.length < bytes.length) ∧ out' = out
  | .Err _ => False

/-- The encoder writes the spec's frame into the front of `out`, returns its length and leaves the
rest unchanged. It refuses exactly the values `encode` refuses, naming the first bad one, and
reports a short output. A refusal leaves `out` unchanged. -/
@[step]
theorem encode_spec (e : codec.Xcdr2Encoder) (limit : Nat) (hw : WireOK e.wire limit)
    (values : Slice (Slice U8)) (out : Slice U8) :
    codec.Xcdr2Encoder.impl.encode_into e values out ⦃ p =>
      Encodes limit (absSchema e.wire.members.val) (absValue values.val) out p.2 p.1 ⦄ := by
  obtain ⟨hv, hbody, hext⟩ := hw
  obtain ⟨_, _, hn, _, hsz⟩ := validSchema_facts hv
  set fields := e.wire.members with hfields
  set s := absSchema fields.val with hs
  have h0 : ((0#usize : Usize).val) = 0 := by simp
  have hsz' : ∀ f ∈ fields.val, Sized (absField f) := fun f hf =>
    hsz _ (by rw [hs]; exact List.mem_map.mpr ⟨f, hf, rfl⟩)
  unfold codec.Xcdr2Encoder.impl.encode_into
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
      refine ⟨hlen', by rw [hbad, hjk], encode_none ?_, rfl⟩
      rw [Bool.eq_false_iff]
      intro h
      rw [hfi.mpr (hwf.mpr h)] at hbad
      cases hbad
    | none =>
      rw [hbad] at hr
      subst hr
      simp only
      have hadm := hfi.mp hbad
      have hwfs := hwf.mp hadm
      have hP := pack_length 8 s _ hwfs
      have henc := encode_some hv hwfs
      set P := pack 8 s (absValue values.val) with hPdef
      step with size_class_extent_spec as ⟨x, hx⟩
      have hxv : x.val = extent s := by rw [hx, hext]
      have hpad4 := padding_lt (bodyLength 8 s)
      have hfl := frame_length P
      rw [hP] at hfl
      simp only [lift, bind_ok, cast_u64_usize]
      split
      · rename_i hgt
        apply (WP.spec_ok _).mpr
        refine ⟨⟨_, henc, ?_⟩, rfl⟩
        rw [hfl]
        have h1 : (UScalar.cast .U64 (Slice.len out)).val < x.val := by scalar_tac
        rw [cast_u64_usize] at h1
        simp only [Slice.len_val] at h1
        rw [hxv, extent] at h1
        omega
      · rename_i hgt
        have hxle : x.val ≤ out.length := by
          have h1 : x.val ≤ (UScalar.cast .U64 (Slice.len out)).val := by scalar_tac
          rw [cast_u64_usize] at h1
          simpa using h1
        step with size_class_body_length_spec as ⟨i5, hi5⟩
        step with encoded_new_spec as ⟨o, ho⟩
        cases o with
        | none => exfalso; rw [hi5, hbody] at ho; omega
        | some enc =>
          obtain ⟨hbl, hok⟩ := ho
          have hblv : enc.delimiter.val = bodyLength 8 s := by rw [hbl, hi5, hbody]
          simp only [lift, bind_ok]
          have hck : (UScalar.cast .Usize x).val = x.val :=
            cast_usize_le x (n := out.length) hxle (slice_len_le_max out)
          simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice,
            core.slice.index.SliceIndexRangeToUsizeSlice.get_mut]
          rw [ite_eq_left (by rw [hck]; exact hxle)]
          simp only [bind_ok, uncurry_apply_pair]
          apply WP.spec_bind (core.slice.Slice.fill.spec core.clone.CloneU8 _ 0#u8 (by
            simp [core.clone.CloneU8, core.clone.impls.CloneU8.clone]))
          intro frame1 ⟨hfl1, hfv1⟩
          have hfl1' : frame1.length = (UScalar.cast .Usize x).val := by
            rw [hfl1]; simp [Slice.length, List.slice_length, hck]; omega
          simp only [hfl1', ↓reduceDIte, lift, bind_ok]
          set out1 : Slice U8 := Slice.from (out.val.setSlice! 0 frame1.val) (by simp) with hout1
          have hext8 : 8 ≤ x.val := by rw [hxv, extent]; omega
          have hlen1 : out1.length = out.length := by simp [hout1, Slice.length]
          have hoct1 : octets out1.val = [] ++ List.replicate x.val 0 ++ octets (out.val.drop x.val) := by
            simp only [hout1, Slice.from_val]
            have hf1 : frame1.val.length = x.val := hfl1'.trans hck
            have hol : out.val.length = out.length := rfl
            rw [setSlice_eq _ _ _ (by rw [hf1]; omega),
              hfv1, octets_append, octets_append]
            simp [octets, octets_replicate, Slice.length, List.slice_length, hck, Nat.min_eq_left hxle]
          step with encoded_header_spec as ⟨hd, hhd, _⟩
          have hhead : octets hd.val = headerOctets (bodyLength 8 s) := by rw [hhd, hblv]
          have hh8 : (Array.to_slice hd).length = 8 := by simp [Array.to_slice]
          apply WP.spec_bind (place_spec out1 0#u64 (Array.to_slice hd) (by
            rw [show ((0#u64 : U64).val) = 0 by simp, hh8, hlen1]; omega))
          intro out2 hout2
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
          apply WP.spec_bind (pack_spec fields values fields.length 0#usize 0#u64 out2
            (octets hd.val) (octets (out.val.drop x.val)) (x.val - 8) (by simp) hlen
            (by rw [h0, List.drop_zero, List.drop_zero]; exact hadm)
            (by rw [h0, List.drop_zero]; simp; rw [← hs]; omega)
            (by rw [hhead]; simp [headerOctets, writeLE])
            (by rw [h0, List.drop_zero]; simp; rw [← hs, hxv, extent]; omega) hoct2)
          intro out3 hout3
          rw [h0, List.drop_zero, List.drop_zero, show ((0#u64 : U64).val) = 0 by simp,
            Nat.add_zero, ← hs, ← hPdef] at hout3
          apply (WP.spec_ok _).mpr
          have hfx : (frame P).length = x.val := by rw [hfl, hxv, extent]
          refine ⟨frame P, henc, by rw [hck, hfx], by rw [hfx, hxv], ?_⟩
          rw [hout3, hhead, hfx, frame_eq, hP]
          have : x.val - 8 - bodyLength 8 s = padding (bodyLength 8 s) := by
            rw [hxv, extent]; omega
          rw [this]
          simp [List.append_assoc]
  · have hne : (Slice.len fields != Slice.len values) = true := by
      simp only [bne_iff_ne, ne_eq]; intro h; apply hlen; simpa using congrArg UScalar.val h
    simp only [hne, ↓reduceIte]
    apply (WP.spec_ok _).mpr
    have hlen' : s.length ≠ (absValue values.val).length := by
      simpa [hs, absSchema, absValue, Slice.length] using hlen
    refine ⟨hlen', encode_none ?_, rfl⟩
    rw [Bool.eq_false_iff]
    intro h
    exact hlen' (wellFormed_length _ _ h)

end UpWireXcdr2Core

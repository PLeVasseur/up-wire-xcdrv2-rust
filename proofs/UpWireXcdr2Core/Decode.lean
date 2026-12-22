-- SPDX-License-Identifier: Apache-2.0
import UpWireXcdr2Core.Encode

/-!
# `up_wire_xcdrv2::codec` decoding refines `delimiter`, `trailer`, `structural`, `scan`,
# `extract` and `decode`, and setup refines `ready`

A wire's endpoint is `single w limit`: its reader is the only approved writer. The decoder
returns the body bound to its declaration (`BodyOK`); `member` and `next_member` cut each member
view from it, which is `materialize` for a single writer (there is no missing suffix, so no
defaults are synthesised).
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Wires UPProtocol.Wires.XCDR2

namespace UpWireXcdr2Core
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false

/-- The endpoint whose reader is its only approved writer. -/
def single (s : Schema) (limit : Nat) : Endpoint := ⟨s, [], limit⟩

/-! ## Readiness of a single-writer endpoint -/

theorem agrees_self : ∀ (s : Schema), agrees s s = true
  | [] => by simp [agrees]
  | f :: fs => by simp [agrees, agrees_self fs]

theorem ready_single (s : Schema) (limit : Nat) : ready (single s limit) = validSchema limit s := by
  simp [ready, single, writers, compatible, agrees_self, unambiguous]

theorem materialize_self (s : Schema) (body : Bytes) :
    materialize s s body = extract 8 s.length s body := by
  simp [materialize]

/-- The spec's `decode` for a single-writer endpoint, as its ordered checks. -/
theorem decode_single (s : Schema) (limit : Nat) (hv : validSchema limit s = true) (bs : Bytes) :
    decode (single s limit) bs =
      if bs.length < 8 then none
      else if bs.take 2 ≠ [0, 9] then none
      else if bs.length ≠ 8 + delimiter bs + trailer bs then none
      else if bs.length % 4 ≠ 0 then none
      else if bodyLength 8 s ≠ delimiter bs then none
      else if scan 8 s (bodyBytes bs) = true then some (extract 8 s.length s (bodyBytes bs))
      else none := by
  have hr : ready (single s limit) = true := by rw [ready_single]; exact hv
  unfold decode
  rw [ite_eq_left hr]
  simp only [structural, single, writers, List.find?_cons, List.find?_nil]
  by_cases h1 : bs.length < 8
  · simp [h1]
  by_cases h2 : bs.take 2 = [0, 9]
  swap
  · simp_all
  by_cases h3 : bs.length = 8 + delimiter bs + trailer bs
  swap
  · simp_all
  by_cases h4 : bs.length % 4 = 0
  swap
  · simp_all
  by_cases h5 : bodyLength 8 s = delimiter bs
  swap
  · simp_all
  by_cases h6 : scan 8 s (bodyBytes bs) = true
  · have n2 : ¬ (bs.take 2 ≠ [0, 9]) := fun h => h h2
    have n3 : ¬ (bs.length ≠ 8 + delimiter bs + trailer bs) := fun h => h h3
    have n4 : ¬ (bs.length % 4 ≠ 0) := fun h => h h4
    have n5 : ¬ (bodyLength 8 s ≠ delimiter bs) := fun h => h h5
    simp only [ite_eq_right h1, ite_eq_right n2, ite_eq_right n3, ite_eq_right n4,
      ite_eq_right n5, decide_eq_true h5, h6, guard, ↓reduceIte, Option.bind_some,
      materialize_self]
    simp [h6, materialize_self]
  · simp_all

/-- The refusal `decode` reports for a single-writer endpoint: the first failing rung of
`structural`, then the Boolean `scan`. Stated in the spec's vocabulary only. -/
def decodeRefusal (s : Schema) (bs : Bytes) : Option codec.Xcdr2Error :=
  if bs.length < 8 then some .Truncated
  else if bs.take 2 ≠ [0, 9] then some .Encapsulation
  else if bs.length ≠ 8 + delimiter bs + trailer bs then some .LengthMismatch
  else if bs.length % 4 ≠ 0 then some .Misaligned
  else if bodyLength 8 s ≠ delimiter bs then some .UnknownWriter
  else if scan 8 s (bodyBytes bs) = true then none
  else some .InvalidBoolean

/-- With `validSchema`, `decode` succeeds exactly when there is no refusal. -/
theorem decodeRefusal_none (s : Schema) (limit : Nat) (hv : validSchema limit s = true)
    (bs : Bytes) : decodeRefusal s bs = none ↔ decode (single s limit) bs ≠ none := by
  rw [decode_single s limit hv, decodeRefusal]
  split_ifs <;> simp

section refusal
variable {s : Schema} {bs : Bytes}

theorem refusal_truncated (h1 : bs.length < 8) : decodeRefusal s bs = some .Truncated := by
  rw [decodeRefusal, ite_eq_left h1]

theorem refusal_encapsulation (h1 : ¬ bs.length < 8) (h2 : bs.take 2 ≠ [0, 9]) :
    decodeRefusal s bs = some .Encapsulation := by
  rw [decodeRefusal, ite_eq_right h1, ite_eq_left h2]

theorem refusal_length (h1 : ¬ bs.length < 8) (h2 : ¬ bs.take 2 ≠ [0, 9])
    (h3 : bs.length ≠ 8 + delimiter bs + trailer bs) :
    decodeRefusal s bs = some .LengthMismatch := by
  rw [decodeRefusal, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]

theorem refusal_misaligned (h1 : ¬ bs.length < 8) (h2 : ¬ bs.take 2 ≠ [0, 9])
    (h3 : ¬ bs.length ≠ 8 + delimiter bs + trailer bs) (h4 : bs.length % 4 ≠ 0) :
    decodeRefusal s bs = some .Misaligned := by
  rw [decodeRefusal, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]

theorem refusal_unknown (h1 : ¬ bs.length < 8) (h2 : ¬ bs.take 2 ≠ [0, 9])
    (h3 : ¬ bs.length ≠ 8 + delimiter bs + trailer bs) (h4 : ¬ bs.length % 4 ≠ 0)
    (h5 : bodyLength 8 s ≠ delimiter bs) :
    decodeRefusal s bs = some .UnknownWriter := by
  rw [decodeRefusal, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
    ite_eq_left h5]

theorem refusal_scan (h1 : ¬ bs.length < 8) (h2 : ¬ bs.take 2 ≠ [0, 9])
    (h3 : ¬ bs.length ≠ 8 + delimiter bs + trailer bs) (h4 : ¬ bs.length % 4 ≠ 0)
    (h5 : ¬ bodyLength 8 s ≠ delimiter bs) :
    decodeRefusal s bs = if scan 8 s (bodyBytes bs) = true then none else some .InvalidBoolean := by
  rw [decodeRefusal, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
    ite_eq_right h5]

end refusal

/-! ## Header fields -/

theorem octet_spec (frame : Slice U8) (i : Usize) :
    codec.octet frame i ⦃ r => r.val = (((absBytes frame).drop i.val).headD 0).toNat ⦄ := by
  unfold codec.octet
  rw [get_usize_eq]
  simp only [bind_ok]
  by_cases hi : i.val < frame.val.length
  · rw [List.getElem?_eq_getElem hi]
    simp only [WP.spec_ok, core.convert.num.FromU64U8.from_val_eq]
    rw [show (absBytes frame).drop i.val = (frame.val[i.val]).bv :: (absBytes frame).drop (i.val + 1) by
      simp only [absBytes, octets, ← List.map_drop]
      rw [List.drop_eq_getElem_cons hi]; rfl]
    rfl
  · rw [List.getElem?_eq_none (by omega)]
    simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    simp

theorem octet_at (frame : Slice U8) (i : Nat) (h : i < frame.length) :
    (((absBytes frame).drop i).headD 0).toNat = (frame.val[i]'h).val := by
  rw [show (absBytes frame).drop i = (frame.val[i]'h).bv :: (absBytes frame).drop (i + 1) by
    simp only [absBytes, octets, ← List.map_drop]
    rw [List.drop_eq_getElem_cons h]; rfl]
  rfl

theorem octet_lt (frame : Slice U8) (i : Nat) : (((absBytes frame).drop i).headD 0).toNat < 256 := by
  have := (((absBytes frame).drop i).headD 0).isLt
  simpa using this

theorem readLE_four (a b c d : Octet) (l : Bytes) :
    readLE ((a :: b :: c :: d :: l).take 4) = a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat)) := by
  simp [readLE]

@[step]
theorem delimiter_spec (frame : Slice U8) (h : 8 ≤ frame.length) :
    codec.delimiter frame ⦃ r => r.val = delimiter (absBytes frame) ∧ r.val < 2 ^ 32 ⦄ := by
  unfold codec.delimiter
  step with octet_spec as ⟨o4, h4⟩
  step with octet_spec as ⟨o5, h5⟩
  have l5 := octet_lt frame 5
  step as ⟨s5, hs5, _⟩
  simp only [lift, bind_ok]
  step with octet_spec as ⟨o6, h6⟩
  step as ⟨s6, hs6, _⟩
  step with octet_spec as ⟨o7, h7⟩
  step as ⟨s7, hs7, _⟩
  have l4 := octet_lt frame 4
  have l6 := octet_lt frame 6
  have l7 := octet_lt frame 7
  have e5 : s5.val = o5.val * 256 := by
    rw [hs5, Nat.shiftLeft_eq, u64_size]; omega
  have e6 : s6.val = o6.val * 65536 := by
    rw [hs6, Nat.shiftLeft_eq, u64_size]; omega
  have e7 : s7.val = o7.val * 16777216 := by
    rw [hs7, Nat.shiftLeft_eq, u64_size]; omega
  have hd : delimiter (absBytes frame) = o4.val + 256 * (o5.val + 256 * (o6.val + 256 * o7.val)) := by
    rw [h4, h5, h6, h7]
    unfold delimiter
    have hl : 8 ≤ (absBytes frame).length := by simpa using h
    obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, rest, hx⟩ : ∃ x0 x1 x2 x3 x4 x5 x6 x7 rest,
        absBytes frame = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: rest := by
      generalize absBytes frame = l at hl
      match l, hl with
      | x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: rest, _ => exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    rw [hx]
    simp [readLE]
  have w1 : (core.num.U64.wrapping_add o4 s5).val = o4.val + o5.val * 256 := by
    rw [u64_wadd _ _ (by rw [e5]; omega), e5]
  have w2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add o4 s5) s6).val =
      o4.val + o5.val * 256 + o6.val * 65536 := by
    rw [u64_wadd _ _ (by rw [w1, e6]; omega), w1, e6]
  have w3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add o4 s5)
      s6) s7).val = o4.val + o5.val * 256 + o6.val * 65536 + o7.val * 16777216 := by
    rw [u64_wadd _ _ (by rw [w2, e7]; omega), w2, e7]
  rw [w3, hd]
  constructor
  · ring
  · omega

/-! ## Boolean scan -/

theorem boolRun_eq : ∀ (n : Nat) (l : Bytes), n ≤ l.length →
    boolRun n l = (l.take n).all (fun b => b == 0 || b == 1)
  | 0, _, _ => by simp [boolRun]
  | n + 1, [], h => by simp at h
  | n + 1, b :: bs, h => by
    simp only [boolRun, List.take_succ_cons, List.all_cons]
    rw [boolRun_eq n bs (by simp at h; omega)]

theorem octets_slice (l : List U8) (a b : Nat) :
    octets (l.slice a b) = ((octets l).drop a).take (b - a) := by
  simp [octets, List.slice, List.map_drop, List.map_take]

theorem get_range_spec {α} (s : Slice α) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ s.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice α) s { start := a, «end» := b } =
      ok (some (Slice.from (s.val.slice a.val b.val) (by scalar_tac))) := by
  change core.slice.index.SliceIndexRangeUsizeSlice.get { start := a, «end» := b } s = _
  unfold core.slice.index.SliceIndexRangeUsizeSlice.get
  rw [ite_eq_left ⟨by scalar_tac, hb⟩]

theorem get_range_ex {α} (s : Slice α) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ s.length) :
    ∃ v : Slice α, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice α) s
      { start := a, «end» := b } = ok (some v) ∧ v.val = s.val.slice a.val b.val :=
  ⟨_, get_range_spec s a b hab hb, by simp⟩

theorem scan_cons (p : Nat) (f : Field) (fs : Schema) (bs : Bytes) :
    scan p (f :: fs) bs = ((decide (f.kind ≠ .boolean) || boolRun (size f) (bs.drop (gap p f))) &&
      scan (p + (gap p f + size f)) fs (bs.drop (gap p f + size f))) := rfl

/-- `BooleanScan::step` checks one member with `scan` and moves the cursor past it. -/
theorem scan_step_spec (fields : Slice primitive.Xcdr2Field) (body : Slice U8) (i : Usize) (c : U64)
    (hin : i.val < fields.val.length) (hsz : Sized (absField fields.val[i.val]))
    (hc : c.val + bodyLength (8 + c.val) (absSchema [fields.val[i.val]]) < 2 ^ 32)
    (hb : c.val + bodyLength (8 + c.val) (absSchema [fields.val[i.val]]) ≤ body.length) :
    codec.BooleanScan.Insts.Up_wire_xcdrv2WalkMemberStepXcdr2Error.step ⟨fields, body⟩ i c ⦃ r =>
      if scan (8 + c.val) (absSchema [fields.val[i.val]]) ((absBytes body).drop c.val) = true
      then ∃ d, r = .Ok d ∧
        d.val = c.val + bodyLength (8 + c.val) (absSchema [fields.val[i.val]])
      else r = .Err .InvalidBoolean ⦄ := by
  unfold codec.BooleanScan.Insts.Up_wire_xcdrv2WalkMemberStepXcdr2Error.step
  rw [get_usize_eq, List.getElem?_eq_getElem hin]
  simp only [bind_ok]
  set f := fields.val[i.val]
  have hone : bodyLength (8 + c.val) (absSchema [f]) =
      gap (8 + c.val) (absField f) + size (absField f) := by
    simp only [absSchema, List.map_cons, List.map_nil, bodyLength]; omega
  rw [hone] at hc hb ⊢
  have hsc : scan (8 + c.val) (absSchema [f]) ((absBytes body).drop c.val) =
      (decide ((absField f).kind ≠ .boolean) || boolRun (size (absField f))
        (((absBytes body).drop c.val).drop (gap (8 + c.val) (absField f)))) := by
    simp only [absSchema, List.map_cons, List.map_nil, scan_cons, scan, Bool.and_true]
  rw [hsc]
  step with placement_spec as ⟨o, ho⟩
  cases o with
  | none => exfalso; exact ho ⟨by omega, hsz⟩
  | some p =>
    obtain ⟨a, b⟩ := p
    obtain ⟨_, _, ha, hbv⟩ := ho
    simp only [uncurry_apply_pair]
    have hbd : b.val = c.val + (gap (8 + c.val) (absField f) + size (absField f)) := by omega
    cases hk : f.kind
    case Boolean =>
      have hab : (UScalar.cast .Usize a).val ≤ (UScalar.cast .Usize b).val := by
        rw [cast_usize_small a (by omega), cast_usize_small b (by omega)]; omega
      have hbl : (UScalar.cast .Usize b).val ≤ body.length := by
        rw [cast_usize_small b (by omega)]; omega
      simp only [lift, bind_ok]
      rw [get_range_spec body _ _ hab hbl]
      simp only [bind_ok]
      apply WP.spec_bind (boolean_octets_spec _)
      intro r hr
      subst hr
      have hsl : absBytes (Slice.from (body.val.slice (UScalar.cast .Usize a).val
          (UScalar.cast .Usize b).val) (by scalar_tac)) =
          (((absBytes body).drop c.val).drop (gap (8 + c.val) (absField f))).take
            (size (absField f)) := by
        simp only [absBytes, Slice.from_val, octets_slice, cast_usize_small a (by omega),
          cast_usize_small b (by omega), List.drop_drop]
        congr 1
        all_goals first | omega | congr 1
      have hbk : (absField f).kind = .boolean := by simp [absField, absKind, hk]
      have hlen : size (absField f) ≤ (((absBytes body).drop c.val).drop
          (gap (8 + c.val) (absField f))).length := by
        rw [List.length_drop, List.length_drop, absBytes_length]; omega
      rw [hsl, hbk, ← boolRun_eq _ _ hlen]
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_or]
      by_cases hrun : boolRun (size (absField f))
          (((absBytes body).drop c.val).drop (gap (8 + c.val) (absField f))) = true
      · simp only [hrun, ↓reduceIte, WP.spec_ok]
        exact ⟨b, rfl, hbd⟩
      · simp only [hrun, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    all_goals
      have hbk : (absField f).kind ≠ .boolean := by simp [absField, absKind, hk]
      simp only [hbk, ne_eq, not_false_eq_true, decide_true, Bool.true_or, ↓reduceIte, WP.spec_ok]
      exact ⟨b, rfl, hbd⟩

theorem scan_cons_one (p : Nat) (f : Field) (fs : Schema) (bs : Bytes) :
    scan p (f :: fs) bs = (scan p [f] bs &&
      scan (p + (gap p f + size f)) fs (bs.drop (gap p f + size f))) := by
  simp only [scan_cons, scan, Bool.and_true]

/-- The walk succeeds exactly when `scan` does for the members from `i` on. -/
theorem scan_walk_spec (fields : Slice primitive.Xcdr2Field) (body : Slice U8) :
    ∀ (t : Nat) (i : Usize) (c : U64), fields.length - i.val = t →
      (∀ g ∈ absSchema (fields.val.drop i.val), Sized g) →
      c.val + bodyLength (8 + c.val) (absSchema (fields.val.drop i.val)) < 2 ^ 32 →
      c.val + bodyLength (8 + c.val) (absSchema (fields.val.drop i.val)) ≤ body.length →
      walk.walk_loop codec.BooleanScan.Insts.Up_wire_xcdrv2WalkMemberStepXcdr2Error ⟨fields, body⟩
        (Slice.len fields) i c ⦃ r =>
        if scan (8 + c.val) (absSchema (fields.val.drop i.val)) ((absBytes body).drop c.val) = true
        then ∃ d, r = .Ok d
        else r = .Err .InvalidBoolean ⦄ := by
  have hl : (Slice.len fields).val = fields.val.length := by simp
  have hfl : fields.length = fields.val.length := rfl
  intro t
  induction t with
  | zero =>
    intro i c ht _ _ _
    rw [walk_end _ _ _ _ _ (by omega), List.drop_eq_nil_of_le (by omega)]
    simp [absSchema, scan]
  | succ t ih =>
    intro i c ht hsz hc hb
    have hlt : i.val < fields.val.length := by omega
    rw [walk_next _ _ _ _ _ (by omega)]
    rw [drop_cons _ _ hlt] at hsz hc hb ⊢
    simp only [absSchema_cons, List.forall_mem_cons, bodyLength_cons] at hsz hc hb ⊢
    set f := fields.val[i.val] with hf
    simp only [scan_cons_one (8 + c.val) (absField f) (absSchema (fields.val.drop (i.val + 1)))]
    have hone : bodyLength (8 + c.val) (absSchema [f]) =
        gap (8 + c.val) (absField f) + size (absField f) := by
      simp only [absSchema, List.map_cons, List.map_nil, bodyLength]; omega
    have hs1 : absSchema [f] = [absField f] := rfl
    apply WP.spec_bind (scan_step_spec fields body i c hlt hsz.1 (by rw [← hf, hone]; omega)
      (by rw [← hf, hone]; omega))
    intro r hr
    rw [← hf, hone, hs1] at hr
    by_cases h1 : scan (8 + c.val) [absField f] ((absBytes body).drop c.val) = true
    · rw [ite_eq_left h1] at hr
      obtain ⟨d, rfl, hd⟩ := hr
      simp only [h1, Bool.true_and]
      have hj := usize_succ i (n := fields.length) (by omega) (slice_len_le_max fields)
      have hpos : 8 + d.val = 8 + c.val + (gap (8 + c.val) (absField f) + size (absField f)) := by
        omega
      have hdrop : (absBytes body).drop d.val =
          ((absBytes body).drop c.val).drop (gap (8 + c.val) (absField f) + size (absField f)) := by
        rw [List.drop_drop]; congr 1
      have h := ih (core.num.Usize.wrapping_add i 1#usize) d (by rw [hj]; omega)
        (by rw [hj]; exact hsz.2) (by rw [hj, hpos]; omega) (by rw [hj, hpos]; omega)
      rw [hj, hpos, hdrop] at h
      exact h
    · rw [ite_eq_right h1] at hr
      subst hr
      simp only [Bool.not_eq_true] at h1
      simp only [h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]

/-! ## Member views -/

theorem extract_cons (p n : Nat) (f : Field) (fs : Schema) (bs : Bytes) :
    extract p (n + 1) (f :: fs) bs =
      (bs.drop (gap p f)).take (size f) :: extract (p + (gap p f + size f)) n fs
        (bs.drop (gap p f + size f)) := rfl

theorem extract_length : ∀ (p : Nat) (s : Schema) (bs : Bytes),
    (extract p s.length s bs).length = s.length
  | _, [], _ => by simp [extract]
  | p, f :: fs, bs => by
    rw [List.length_cons, extract_cons, List.length_cons, extract_length]

theorem bodyLength_append : ∀ (p : Nat) (a b : Schema),
    bodyLength p (a ++ b) = bodyLength p a + bodyLength (p + bodyLength p a) b
  | p, [], b => by simp [bodyLength]
  | p, f :: fs, b => by
    rw [List.cons_append, bodyLength_cons, bodyLength_cons, bodyLength_append]
    simp only [Nat.add_assoc]

/-- Body offset where the gap of member `k` starts. -/
def offsetOf (s : Schema) (k : Nat) : Nat := bodyLength 8 (s.take k)

theorem offsetOf_succ (s : Schema) (k : Nat) (h : k < s.length) :
    offsetOf s (k + 1) = offsetOf s k + (gap (8 + offsetOf s k) s[k] + size s[k]) := by
  unfold offsetOf
  rw [List.take_succ_eq_append_getElem h, bodyLength_append]
  simp [bodyLength]

theorem offsetOf_le (s : Schema) (k : Nat) : offsetOf s k ≤ bodyLength 8 s := by
  unfold offsetOf
  conv => rhs; rw [← List.take_append_drop k s, bodyLength_append]
  omega

/-- Member `k` of `extract` lies after its gap at `bodyLength p` of the members before it. -/
theorem extract_getElem : ∀ (s : Schema) (p k : Nat) (bs : Bytes) (h : k < s.length),
    (extract p s.length s bs)[k]? =
      some ((bs.drop (bodyLength p (s.take k) + gap (p + bodyLength p (s.take k)) s[k])).take
        (size s[k]))
  | f :: fs, p, 0, bs, _ => by simp [extract_cons, bodyLength]
  | f :: fs, p, k + 1, bs, h => by
    rw [List.length_cons, extract_cons, List.getElem?_cons_succ,
      extract_getElem fs _ k _ (by simpa using h), List.take_succ_cons, bodyLength_cons,
      List.drop_drop]
    simp only [List.getElem_cons_succ, Nat.add_assoc]

/-- Invariant of every `DecodedBody`. Its fields are private and `decode` is its only constructor:
the declaration was accepted at setup and the octets passed the structural checks and the scan. -/
def BodyOK (b : codec.DecodedBody) (limit : Nat) : Prop :=
  WireOK b.wire limit ∧ b.octets.length = bodyLength 8 (absSchema b.wire.members.val) ∧
    scan 8 (absSchema b.wire.members.val) (absBytes b.octets) = true

/-- The members of a body, as the spec extracts them. -/
def memberViews (b : codec.DecodedBody) : Value :=
  extract 8 (absSchema b.wire.members.val).length (absSchema b.wire.members.val) (absBytes b.octets)

/-- Facts shared by `member` and `next_member` for member `i` at its offset `c`. -/
theorem member_at (b : codec.DecodedBody) (limit : Nat) (hb : BodyOK b limit) (i : Nat) (c : U64)
    (hin : i < b.wire.members.val.length)
    (hc : c.val = offsetOf (absSchema b.wire.members.val) i) (o : Option (U64 × U64))
    (ho : match o with
      | none => ¬ (c.val < 2 ^ 32 ∧ Sized (absField b.wire.members.val[i]))
      | some (x, y) => c.val < 2 ^ 32 ∧ Sized (absField b.wire.members.val[i]) ∧
          x.val = c.val + gap (8 + c.val) (absField b.wire.members.val[i]) ∧
          y.val = x.val + size (absField b.wire.members.val[i])) :
    ∃ x y v, o = some (x, y) ∧ y.val = offsetOf (absSchema b.wire.members.val) (i + 1) ∧
      core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) b.octets
        { start := UScalar.cast .Usize x, «end» := UScalar.cast .Usize y } = ok (some v) ∧
      (memberViews b)[i]? = some (absBytes v) := by
  obtain ⟨⟨hv, _, _⟩, hbl, _⟩ := hb
  obtain ⟨_, _, hn, _, hsz⟩ := validSchema_facts hv
  have hin' : i < (absSchema b.wire.members.val).length := by simpa [absSchema] using hin
  have hget : (absSchema b.wire.members.val)[i] = absField b.wire.members.val[i] := by
    simp [absSchema]
  have hle := offsetOf_le (absSchema b.wire.members.val) (i + 1)
  have hsucc := offsetOf_succ _ i hin'
  rw [hget, ← hc] at hsucc
  have hs : Sized (absField b.wire.members.val[i]) := by
    rw [← hget]; exact hsz _ (List.getElem_mem hin')
  cases o with
  | none => exact absurd ⟨by omega, hs⟩ ho
  | some p =>
    obtain ⟨x, y⟩ := p
    obtain ⟨_, _, hx, hy⟩ := ho
    have hcx : (UScalar.cast .Usize x).val = x.val := cast_usize_small x (by omega)
    have hcy : (UScalar.cast .Usize y).val = y.val := cast_usize_small y (by omega)
    obtain ⟨v, hg, hvv⟩ := get_range_ex b.octets (UScalar.cast .Usize x) (UScalar.cast .Usize y)
      (by rw [hcx, hcy]; omega) (by rw [hcy, hbl]; omega)
    refine ⟨x, y, v, rfl, by omega, hg, ?_⟩
    unfold memberViews
    rw [extract_getElem _ _ _ _ hin']
    have ho' : bodyLength 8 (List.take i (absSchema b.wire.members.val)) = c.val := hc.symm
    rw [ho', hget]
    simp only [absBytes, hvv, octets_slice, hcx, hcy, Option.some.injEq]
    rw [hx, hy, hx, Nat.add_sub_cancel_left]

/-- `member` returns the spec's extracted member `index`, or `None` past the last member. -/
@[step]
theorem member_spec (b : codec.DecodedBody) (limit : Nat) (hb : BodyOK b limit) (index : Usize) :
    codec.DecodedBody.impl.member b index ⦃ r =>
      r.map absBytes = (memberViews b)[index.val]? ⦄ := by
  unfold codec.DecodedBody.impl.member
  have hfl : b.wire.members.length = b.wire.members.val.length := rfl
  rw [get_usize_eq]
  simp only [bind_ok]
  by_cases hin : index.val < b.wire.members.val.length
  · rw [List.getElem?_eq_getElem hin]
    simp only
    obtain ⟨_, _, hn, _, hsz⟩ := validSchema_facts hb.1.1
    apply WP.spec_bind (body_length_spec b.wire.members index (by omega))
    intro o ho
    have htake : absSchema (b.wire.members.val.take index.val) =
        (absSchema b.wire.members.val).take index.val := by simp [absSchema, List.map_take]
    have hle := offsetOf_le (absSchema b.wire.members.val) index.val
    unfold offsetOf at hle
    rw [htake, ite_eq_left ⟨fun g hg => hsz g (List.mem_of_mem_take hg), by omega⟩] at ho
    cases o with
    | none => simp at ho
    | some c =>
      simp only [Option.map_some, Option.some.injEq] at ho
      simp only
      apply WP.spec_bind (placement_spec _ c)
      intro o ho2
      obtain ⟨x, y, v, rfl, _, hg, hm⟩ := member_at b limit hb index.val c hin ho o ho2
      simp only [uncurry_apply_pair, lift, bind_ok]
      rw [hg]
      simp only [WP.spec_ok, Option.map_some]
      exact hm.symm
  · rw [List.getElem?_eq_none (by omega)]
    simp only [WP.spec_ok, Option.map_none]
    symm
    rw [List.getElem?_eq_none]
    unfold memberViews
    rw [extract_length]
    simpa [absSchema] using hin

/-- Invariant of every `MemberViews`: the cursor is the offset of the next member. -/
def ViewsOK (v : codec.MemberViews) (limit : Nat) : Prop :=
  BodyOK v.body limit ∧ v.index.val ≤ v.body.wire.members.length ∧
    v.cursor.val = offsetOf (absSchema v.body.wire.members.val) v.index.val

@[step]
theorem members_spec (b : codec.DecodedBody) (limit : Nat) (hb : BodyOK b limit) :
    codec.DecodedBody.impl.members b ⦃ r => r.body = b ∧ r.index.val = 0 ∧ ViewsOK r limit ⦄ := by
  simp [codec.DecodedBody.impl.members, ViewsOK, hb, offsetOf, bodyLength]

/-- `next_member` returns the spec's member at the current index and moves on by one. After the
last member it returns `None` and stays there. -/
@[step]
theorem next_member_spec (v : codec.MemberViews) (limit : Nat) (hv : ViewsOK v limit) :
    codec.MemberViews.impl.next_member v ⦃ p =>
      p.1.map absBytes = (memberViews v.body)[v.index.val]? ∧ p.2.body = v.body ∧
        p.2.index.val = min (v.index.val + 1) v.body.wire.members.length ∧ ViewsOK p.2 limit ⦄ := by
  obtain ⟨hb, hi, hc⟩ := hv
  have hfl : v.body.wire.members.length = v.body.wire.members.val.length := rfl
  unfold codec.MemberViews.impl.next_member
  rw [get_usize_eq]
  simp only [bind_ok]
  by_cases hin : v.index.val < v.body.wire.members.val.length
  · rw [List.getElem?_eq_getElem hin]
    simp only
    apply WP.spec_bind (placement_spec _ v.cursor)
    intro o ho
    obtain ⟨x, y, w, rfl, hy, hg, hm⟩ := member_at v.body limit hb v.index.val v.cursor hin hc o ho
    have hj := usize_succ v.index (n := v.body.wire.members.length) (by omega)
      (slice_len_le_max v.body.wire.members)
    simp only [uncurry_apply_pair, lift, bind_ok]
    rw [hg]
    simp only [bind_ok, WP.spec_ok, Option.map_some]
    refine ⟨hm.symm, trivial, by rw [hj]; omega, hb, ?_, ?_⟩
    · simp only [hj]; omega
    · simp only [hj]; exact hy
  · rw [List.getElem?_eq_none (by omega)]
    simp only [WP.spec_ok, Option.map_none]
    refine ⟨?_, trivial, by omega, hb, hi, hc⟩
    symm
    rw [List.getElem?_eq_none]
    unfold memberViews
    rw [extract_length]
    simpa [absSchema] using hin

/-! ## Decoding -/

theorem take_two (frame : Slice U8) (h : 2 ≤ frame.length) :
    (absBytes frame).take 2 = [0, 9] ↔
      (frame.val[0]'(by simp [Slice.length] at h; omega)).val = 0 ∧
        (frame.val[1]'(by simp [Slice.length] at h; omega)).val = 9 := by
  have h' : 2 ≤ frame.val.length := h
  obtain ⟨x0, x1, rest, hx⟩ : ∃ x0 x1 rest, frame.val = x0 :: x1 :: rest := by
    generalize frame.val = l at h'
    match l, h' with
    | x0 :: x1 :: rest, _ => exact ⟨_, _, _, rfl⟩
  simp only [absBytes, octets, hx, List.map_cons, List.take_succ_cons, List.take_zero,
    List.cons.injEq, and_true, List.getElem_cons_zero, List.getElem_cons_succ]
  constructor
  · rintro ⟨h0, h9⟩
    exact ⟨by rw [← u8_bv_toNat, h0]; rfl, by rw [← u8_bv_toNat, h9]; rfl⟩
  · rintro ⟨h0, h9⟩
    exact ⟨BitVec.eq_of_toNat_eq (by rw [u8_bv_toNat, h0]; rfl),
      BitVec.eq_of_toNat_eq (by rw [u8_bv_toNat, h9]; rfl)⟩

/-- The decoder returns the body, bound to its declaration, exactly when the spec's `decode`
succeeds for the single-writer endpoint. The spec's decoded value is then the member views of that
body. A refusal names the first failing check (`decodeRefusal`). -/
@[step]
theorem decode_spec (d : codec.Xcdr2Decoder) (limit : Nat) (hw : WireOK d.wire limit)
    (frame : Slice U8) :
    codec.Xcdr2Decoder.impl.decode d frame ⦃ r =>
      match r with
      | .Ok body => decodeRefusal (absSchema d.wire.members.val) (absBytes frame) = none ∧
          body.wire = d.wire ∧ BodyOK body limit ∧
          absBytes body.octets = bodyBytes (absBytes frame) ∧
          decode (single (absSchema d.wire.members.val) limit) (absBytes frame) =
            some (memberViews body)
      | .Err e => decodeRefusal (absSchema d.wire.members.val) (absBytes frame) = some e ∧
          decode (single (absSchema d.wire.members.val) limit) (absBytes frame) = none ⦄ := by
  have hwire := hw
  obtain ⟨hv, hbody, _⟩ := hw
  obtain ⟨_, _, hn, _, hsz⟩ := validSchema_facts hv
  set fields := d.wire.members with hfields
  set s := absSchema fields.val with hs
  rw [decode_single s limit hv]
  unfold codec.Xcdr2Decoder.impl.decode
  rw [← hfields]
  simp only [lift, bind_ok]
  have hlenv : (UScalar.cast .U64 (Slice.len frame)).val = frame.length := by
    rw [cast_u64_usize]; simp
  have hab : (absBytes frame).length = frame.length := absBytes_length _
  have hfl : frame.val.length = frame.length := rfl
  split
  · rename_i h8
    apply (WP.spec_ok _).mpr
    have : (absBytes frame).length < 8 := by
      rw [hab, ← hlenv]; scalar_tac
    refine ⟨refusal_truncated this, ?_⟩
    rw [ite_eq_left this]
  · rename_i h8
    have h8' : 8 ≤ frame.length := by
      have : ¬ (UScalar.cast .U64 (Slice.len frame)).val < 8 := by scalar_tac
      omega
    have n1 : ¬ (absBytes frame).length < 8 := by omega
    rw [ite_eq_right n1]
    step with octet_spec as ⟨o0, ho0⟩
    have x0 : o0.val = (frame.val[0]'(by omega)).val := by
      rw [ho0]; exact octet_at frame 0 (by omega)
    have ht := take_two frame (by omega)
    split
    · rename_i hne
      apply (WP.spec_ok _).mpr
      simp only [bne_iff_ne, ne_eq] at hne
      have : o0.val ≠ 0 := fun h => hne (UScalar.eq_of_val_eq (by simpa using h))
      refine ⟨refusal_encapsulation n1 (fun h => this (x0 ▸ (ht.mp h).1)), ?_⟩
      rw [ite_eq_left (fun h => this (x0 ▸ (ht.mp h).1))]
    · rename_i hne
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
      have e0 : (frame.val[0]'(by omega)).val = 0 := by
        rw [← x0]; simpa using congrArg UScalar.val hne
      step with octet_spec as ⟨o1, ho1⟩
      have x1 : o1.val = (frame.val[1]'(by omega)).val := by
        rw [ho1]; exact octet_at frame 1 (by omega)
      split
      · rename_i hne1
        apply (WP.spec_ok _).mpr
        simp only [bne_iff_ne, ne_eq] at hne1
        have : o1.val ≠ 9 := fun h => hne1 (UScalar.eq_of_val_eq (by simpa using h))
        refine ⟨refusal_encapsulation n1 (fun h => this (x1 ▸ (ht.mp h).2)), ?_⟩
        rw [ite_eq_left (fun h => this (x1 ▸ (ht.mp h).2))]
      · rename_i hne1
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne1
        have e1 : (frame.val[1]'(by omega)).val = 9 := by
          rw [← x1]; simpa using congrArg UScalar.val hne1
        have n2 : ¬ ((absBytes frame).take 2 ≠ [0, 9]) := fun h => h (ht.mpr ⟨e0, e1⟩)
        rw [ite_eq_right n2]
        step with delimiter_spec frame h8' as ⟨dl, hdl, hdl32⟩
        step with octet_spec as ⟨o3, ho3⟩
        step as ⟨t, ht3⟩
        have hot := octet_lt frame 3
        have htr : t.val = trailer (absBytes frame) := by
          rw [ht3, ho3]; simp [trailer]
        have h3v : ((3#usize : Usize).val) = 3 := by simp
        have hsum : (core.num.U64.wrapping_add (core.num.U64.wrapping_add dl 8#u64) t).val =
            8 + delimiter (absBytes frame) + trailer (absBytes frame) := by
          have : t.val < 4 := by rw [ht3]; omega
          rw [u64_wadd _ _ (by rw [u64_wadd _ _ (by simp; omega)]; simp; omega),
            u64_wadd _ _ (by simp; omega), htr, hdl]
          simp; omega
        split
        · rename_i hneq
          apply (WP.spec_ok _).mpr
          simp only [bne_iff_ne, ne_eq] at hneq
          have : (absBytes frame).length ≠ 8 + delimiter (absBytes frame) +
              trailer (absBytes frame) := by
            intro h; apply hneq
            apply UScalar.eq_of_val_eq; rw [hlenv, hsum, ← hab, h]
          refine ⟨refusal_length n1 n2 this, ?_⟩
          rw [ite_eq_left this]
        · rename_i hneq
          have heqv : (absBytes frame).length = 8 + delimiter (absBytes frame) +
              trailer (absBytes frame) := by
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hneq
            rw [hab, ← hlenv, hneq, hsum]
          have n3 : ¬ ((absBytes frame).length ≠ 8 + delimiter (absBytes frame) +
              trailer (absBytes frame)) := fun h => h heqv
          rw [ite_eq_right n3]
          simp only [core.num.U64.is_multiple_of, UScalar.is_multiple_of, bind_ok]
          have h4v : ((4#u64 : U64).val) = 4 := by simp
          by_cases hm : (absBytes frame).length % 4 = 0
          · have hb : ((UScalar.cast .U64 (Slice.len frame)).val % (4#u64 : U64).val == 0) = true := by
              rw [hlenv, h4v, ← hab]; simpa using hm
            rw [hb]
            simp only [↓reduceIte]
            rw [ite_eq_right (c := (absBytes frame).length % 4 ≠ 0) (fun h => h hm)]
            step with size_class_body_length_spec as ⟨bl, hbl⟩
            split
            · rename_i hdne
              apply (WP.spec_ok _).mpr
              simp only [bne_iff_ne, ne_eq] at hdne
              have : bodyLength 8 s ≠ delimiter (absBytes frame) := by
                intro h; apply hdne
                apply UScalar.eq_of_val_eq; rw [hdl, hbl, hbody, h]
              refine ⟨refusal_unknown n1 n2 n3 (fun h => h hm) this, ?_⟩
              rw [ite_eq_left this]
            · rename_i hdne
              have hde : dl.val = bodyLength 8 s := by
                simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hdne
                rw [hdne, hbl, hbody]
              rw [ite_eq_right (c := bodyLength 8 s ≠ delimiter (absBytes frame))
                (fun h => h (by rw [← hdl, hde]))]
              have hw8 : (core.num.U64.wrapping_add dl 8#u64).val = 8 + dl.val := by
                rw [u64_wadd _ _ (by simp; omega)]; simp; omega
              have hcast : (UScalar.cast .Usize (core.num.U64.wrapping_add dl 8#u64)).val =
                  8 + dl.val := by
                have hle : (core.num.U64.wrapping_add dl 8#u64).val ≤ frame.length := by
                  rw [hw8]; have := heqv; rw [hab, ← hdl] at this; omega
                rw [cast_usize_le _ (n := frame.length) hle (slice_len_le_max frame), hw8]
              have h8u : ((8#usize : Usize).val) = 8 := by simp
              obtain ⟨body, hget, hbv⟩ := get_range_ex frame 8#usize
                (UScalar.cast .Usize (core.num.U64.wrapping_add dl 8#u64)) (by rw [hcast, h8u]; omega)
                (by rw [hcast]; omega)
              rw [hget]
              simp only [bind_ok]
              have key : ∀ body : Slice U8, body.val = frame.val.slice 8 (8 + dl.val) →
                  absBytes body = bodyBytes (absBytes frame) ∧ body.length = bodyLength 8 s := by
                intro body hb
                have e1 : absBytes body = ((absBytes frame).drop 8).take dl.val := by
                  simp only [absBytes, hb, octets_slice]
                  congr 1
                  omega
                have e2 : absBytes body = bodyBytes (absBytes frame) := by
                  rw [e1, bodyBytes, ← hdl]
                refine ⟨e2, ?_⟩
                have := congrArg List.length e1
                rw [absBytes_length, List.length_take, List.length_drop, hab] at this
                rw [this, ← hde]
                have := heqv
                rw [hab, ← hdl] at this
                omega
              have h0u : ((0#usize : Usize).val) = 0 := by simp
              have h0v : ((0#u64 : U64).val) = 0 := by simp
              have hk := key body (hbv.trans (by rw [hcast, h8u]))
              refine WP.spec_bind (scan_walk_spec fields body fields.length 0#usize 0#u64 (by simp)
                ?_ ?_ ?_) ?_
              · rw [h0u, List.drop_zero]; exact hsz
              · rw [h0u, h0v, List.drop_zero]; simpa using hn
              · rw [h0u, h0v, List.drop_zero, hk.2, ← hs]
                simp
              intro r hr
              rw [h0u, h0v, List.drop_zero, List.drop_zero, Nat.add_zero, ← hs, hk.1] at hr
              have hrs := refusal_scan (s := s) n1 n2 n3 (fun h => h hm)
                (fun h => h (by rw [← hdl, hde]))
              by_cases hsc : scan 8 s (bodyBytes (absBytes frame)) = true
              · rw [ite_eq_left hsc] at hr hrs
                obtain ⟨_, rfl⟩ := hr
                simp only [hsc, ↓reduceIte, WP.spec_ok]
                refine ⟨hrs, trivial, ⟨hwire, hk.2, ?_⟩, hk.1, ?_⟩
                · show scan 8 s (absBytes body) = true
                  rw [hk.1]; exact hsc
                · unfold memberViews
                  show _ = some (extract 8 s.length s (absBytes body))
                  rw [hk.1]
              · rw [ite_eq_right hsc] at hr hrs
                subst hr
                simp only [Bool.not_eq_true] at hsc
                simp only [hsc, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                exact ⟨hrs, trivial⟩
          · have hb : ((UScalar.cast .U64 (Slice.len frame)).val % (4#u64 : U64).val == 0) = false := by
              rw [hlenv, h4v, ← hab]; simpa using hm
            rw [hb]
            simp only [Bool.false_eq_true, ↓reduceIte]
            apply (WP.spec_ok _).mpr
            refine ⟨refusal_misaligned n1 n2 n3 hm, ?_⟩
            rw [ite_eq_left hm]

end UpWireXcdr2Core

-- SPDX-License-Identifier: Apache-2.0
import UpWireXcdr2Core.Primitive
import UpWireXcdr2Core.Walk

/-!
# `up_wire_xcdrv2::bounds` refines `bodyLength`, `extent` and `validSchema`

Each walk over the members is the bounded loop `walk` with its own one-member step. The proofs
are inductions on the number of remaining iterations. Member `index` and its successors are the
spec schema `absSchema (fields.val.drop index)`; a cursor `c` relative to the body is the spec
position `8 + c`.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Wires UPProtocol.Wires.XCDR2

namespace UpWireXcdr2Core
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false

/-! ## Slice access -/

theorem get_usize_eq {α} (s : Slice α) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = ok s.val[i.val]? := by
  simp [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq]

theorem drop_cons {α} (l : List α) (i : Nat) (h : i < l.length) :
    l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons h

/-! ## Body length -/

theorem bodyLength_cons (p : Nat) (f : Field) (fs : Schema) :
    bodyLength p (f :: fs) = gap p f + size f + bodyLength (p + (gap p f + size f)) fs := rfl

theorem size_le_bodyLength : ∀ (p : Nat) (s : Schema), ∀ f ∈ s, size f ≤ bodyLength p s
  | _, [], _, h => by simp at h
  | p, g :: gs, f, h => by
    rw [bodyLength_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := size_le_bodyLength (p + (gap p g + size g)) gs f h; omega

/-- The members `index .. stop`. -/
def span (l : List primitive.Xcdr2Field) (index stop : Nat) : List primitive.Xcdr2Field :=
  (l.drop index).take (stop - index)

theorem span_cons (l : List primitive.Xcdr2Field) (i n : Nat) (hi : i < n) (hl : i < l.length) :
    span l i n = l[i] :: span l (i + 1) n := by
  unfold span
  rw [drop_cons l i hl, show n - i = (n - (i + 1)) + 1 by omega, List.take_succ_cons]

theorem span_nil (l : List primitive.Xcdr2Field) (i n : Nat) (h : n ≤ i) : span l i n = [] := by
  simp [span, Nat.sub_eq_zero_of_le h]

theorem span_zero (l : List primitive.Xcdr2Field) (n : Nat) : span l 0 n = l.take n := by
  simp [span]

/-- `Layout::step` moves the cursor past the member's gap and octets. -/
theorem layout_step_spec (fields : Slice primitive.Xcdr2Field) (i : Usize) (c : U64)
    (hin : i.val < fields.val.length) :
    bounds.Layout.Insts.Up_wire_xcdrv2WalkMemberStepSetupError.step ⟨fields⟩ i c ⦃ r =>
      match r with
      | .Ok d => c.val < 2 ^ 32 ∧ Sized (absField fields.val[i.val]) ∧
          d.val = c.val + bodyLength (8 + c.val) (absSchema [fields.val[i.val]])
      | .Err e => ¬ (c.val < 2 ^ 32 ∧ Sized (absField fields.val[i.val])) ∧
          e = .BodyTooLarge ⦄ := by
  unfold bounds.Layout.Insts.Up_wire_xcdrv2WalkMemberStepSetupError.step
  rw [get_usize_eq, List.getElem?_eq_getElem hin]
  simp only [bind_ok]
  step with placement_spec as ⟨o, ho⟩
  cases o with
  | none => simp only [WP.spec_ok]; exact ⟨ho, trivial⟩
  | some p =>
    obtain ⟨a, b⟩ := p
    obtain ⟨hc, hsz, ha, hb⟩ := ho
    simp only [uncurry_apply_pair, WP.spec_ok]
    refine ⟨hc, hsz, ?_⟩
    simp only [absSchema, List.map_cons, List.map_nil, bodyLength]
    omega

/-- Walking the members `i .. n` adds their `bodyLength`, or stops when no member layout below
2^32 exists. -/
theorem layout_walk_spec (fields : Slice primitive.Xcdr2Field) (n : Usize)
    (hn : n.val ≤ fields.length) :
    ∀ (t : Nat) (i : Usize) (c : U64), n.val - i.val = t →
      walk.walk_loop bounds.Layout.Insts.Up_wire_xcdrv2WalkMemberStepSetupError ⟨fields⟩ n i c ⦃ r =>
        if (∀ g ∈ absSchema (span fields.val i.val n.val), Sized g) ∧
            c.val + bodyLength (8 + c.val) (absSchema (span fields.val i.val n.val)) < 2 ^ 32
        then ∃ d, r = .Ok d ∧
          d.val = c.val + bodyLength (8 + c.val) (absSchema (span fields.val i.val n.val))
        else ∀ d, r = .Ok d → 2 ^ 32 ≤ d.val ⦄ := by
  intro t
  induction t with
  | zero =>
    intro i c ht
    rw [walk_end _ _ _ _ _ (by omega), span_nil _ _ _ (by omega)]
    simp only [WP.spec_ok, absSchema, List.map_nil, List.not_mem_nil, false_imp_iff,
      imp_true_iff, true_and, bodyLength, add_zero]
    split
    · exact ⟨c, rfl, rfl⟩
    · intro d hd; cases hd; omega
  | succ t ih =>
    intro i c ht
    have hlt : i.val < fields.val.length := by simp only [Slice.length] at hn; omega
    rw [walk_next _ _ _ _ _ (by omega), span_cons _ _ _ (by omega) hlt]
    apply WP.spec_bind (layout_step_spec fields i c hlt)
    intro r hr
    set f := fields.val[i.val] with hf
    cases r with
    | Err e =>
      simp only [WP.spec_ok]
      rw [ite_eq_right]
      · intro d hd; cases hd
      · rintro ⟨hs, hb⟩
        exact hr.1 ⟨by omega, hs _ (by simp [absSchema])⟩
    | Ok d =>
      obtain ⟨hc, hsz, hd⟩ := hr
      have hd' : d.val = c.val + (gap (8 + c.val) (absField f) + size (absField f)) := by
        rw [hd]; simp only [absSchema, List.map_cons, List.map_nil, bodyLength]; omega
      have hj := usize_succ i (n := fields.length) (by simp only [Slice.length]; omega)
        (slice_len_le_max fields)
      simp only
      apply WP.spec_mono (ih (core.num.Usize.wrapping_add i 1#usize) d (by rw [hj]; omega))
      intro r hr
      rw [hj] at hr
      have hstep : c.val + bodyLength (8 + c.val) (absSchema (f :: span fields.val (i.val + 1) n.val))
          = d.val + bodyLength (8 + d.val) (absSchema (span fields.val (i.val + 1) n.val)) := by
        rw [absSchema_cons, bodyLength_cons, show 8 + d.val = 8 + c.val +
          (gap (8 + c.val) (absField f) + size (absField f)) by omega]
        omega
      rw [hstep, absSchema_cons]
      simp only [List.forall_mem_cons, hsz, true_and]
      exact hr

/-- `body_length` is `bodyLength 8` of the first `n` members, when each is `Sized` and the total
is below 2^32. -/
@[step]
theorem body_length_spec (fields : Slice primitive.Xcdr2Field) (n : Usize)
    (hn : n.val ≤ fields.length) :
    bounds.body_length fields n ⦃ r =>
      r.map (·.val) =
        if (∀ g ∈ absSchema (fields.val.take n.val), Sized g) ∧
            bodyLength 8 (absSchema (fields.val.take n.val)) < 2 ^ 32
        then some (bodyLength 8 (absSchema (fields.val.take n.val))) else none ⦄ := by
  unfold bounds.body_length
  have h0 : ((0#usize : Usize).val) = 0 := by simp
  have h0v : ((0#u64 : U64).val) = 0 := by simp
  have hL : primitive.LENGTH_LIMIT.val = 2 ^ 32 := by simp [primitive.LENGTH_LIMIT]
  apply WP.spec_bind (layout_walk_spec fields n hn n.val 0#usize 0#u64 (by simp))
  intro r hr
  rw [h0, h0v, span_zero, Nat.zero_add, Nat.add_zero] at hr
  split at hr
  · rename_i hc
    obtain ⟨d, rfl, hd⟩ := hr
    have hlt : d < primitive.LENGTH_LIMIT := by
      have := hc.2; scalar_tac
    simp only [hlt, ↓reduceIte, WP.spec_ok, Option.map_some]
    rw [ite_eq_left hc, hd]
  · rename_i hc
    rw [ite_eq_right hc]
    cases r with
    | Err e => simp only [WP.spec_ok, Option.map_none]
    | Ok d =>
      have hge : ¬ d < primitive.LENGTH_LIMIT := by
        have := hr d rfl; scalar_tac
      simp only [hge, ↓reduceIte, WP.spec_ok, Option.map_none]

/-! ## Unique names -/

theorem label_eq_spec (a b : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b ⦃ r => r = decide (a = b) ⦄ := by
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b ?_)
  · intro r hr
    cases r <;> simp_all
  · intro x y
    simp only [core.cmp.PartialEqU8, liftFun2, core.cmp.impls.PartialEqU8.ne, WP.spec_ok]
    simp

/-- The outcome of a check that leaves the cursor alone. -/
def pass (c : U64) (p : Prop) [Decidable p] (e : bounds.SetupError) :
    core.result.Result U64 bounds.SetupError :=
  if p then .Ok c else .Err e

theorem label_absent_step_spec (fields : Slice primitive.Xcdr2Field) (label : Slice U8)
    (i : Usize) (c : U64) (hin : i.val < fields.val.length) :
    bounds.LabelAbsent.Insts.Up_wire_xcdrv2WalkMemberStepSetupError.step ⟨fields, label⟩ i c ⦃ r =>
      r = pass c (fields.val[i.val].label ≠ label) .DuplicateName ⦄ := by
  unfold bounds.LabelAbsent.Insts.Up_wire_xcdrv2WalkMemberStepSetupError.step pass
  rw [get_usize_eq, List.getElem?_eq_getElem hin]
  simp only [bind_ok]
  apply WP.spec_bind (label_eq_spec _ _)
  intro b hb
  subst hb
  by_cases he : fields.val[i.val].label = label <;> simp [he]

theorem label_absent_walk_spec (fields : Slice primitive.Xcdr2Field) (label : Slice U8)
    (c : U64) :
    ∀ (t : Nat) (i : Usize), fields.length - i.val = t →
      walk.walk_loop bounds.LabelAbsent.Insts.Up_wire_xcdrv2WalkMemberStepSetupError ⟨fields, label⟩
        (Slice.len fields) i c ⦃ r =>
          r = pass c (label ∉ (fields.val.drop i.val).map (·.label)) .DuplicateName ⦄ := by
  have hl : (Slice.len fields).val = fields.val.length := by simp
  have hfl : fields.length = fields.val.length := rfl
  intro t
  induction t with
  | zero =>
    intro i ht
    rw [walk_end _ _ _ _ _ (by omega), List.drop_eq_nil_of_le (by omega)]
    simp [pass]
  | succ t ih =>
    intro i ht
    have hlt : i.val < fields.val.length := by omega
    rw [walk_next _ _ _ _ _ (by omega), drop_cons _ _ hlt]
    apply WP.spec_bind (label_absent_step_spec fields label i c hlt)
    intro r hr
    subst hr
    by_cases he : fields.val[i.val].label = label
    · simp only [pass, he, ne_eq, not_true_eq_false, ↓reduceIte, WP.spec_ok, List.map_cons,
        List.mem_cons, true_or]
    · simp only [pass, he, ne_eq, not_false_eq_true, ↓reduceIte]
      have hj := usize_succ i (n := fields.length) (by omega) (slice_len_le_max fields)
      apply WP.spec_mono (ih (core.num.Usize.wrapping_add i 1#usize) (by rw [hj]; omega))
      intro r hr
      rw [hr, hj]
      simp only [pass, List.map_cons, List.mem_cons, Ne.symm he, false_or]

theorem distinct_names_step_spec (fields : Slice primitive.Xcdr2Field) (i : Usize) (c : U64)
    (hin : i.val < fields.val.length) :
    bounds.DistinctNames.Insts.Up_wire_xcdrv2WalkMemberStepSetupError.step ⟨fields⟩ i c ⦃ r =>
      r = pass c (fields.val[i.val].label ∉ (fields.val.drop (i.val + 1)).map (·.label))
        .DuplicateName ⦄ := by
  unfold bounds.DistinctNames.Insts.Up_wire_xcdrv2WalkMemberStepSetupError.step
  rw [get_usize_eq, List.getElem?_eq_getElem hin]
  have hj := usize_succ i (n := fields.length) hin (slice_len_le_max fields)
  simp only [bind_ok, lift]
  apply WP.spec_mono (label_absent_walk_spec fields _ c _ _ rfl)
  intro r hr
  rw [hr, hj]

theorem distinct_names_walk_spec (fields : Slice primitive.Xcdr2Field) (c : U64) :
    ∀ (t : Nat) (i : Usize), fields.length - i.val = t →
      walk.walk_loop bounds.DistinctNames.Insts.Up_wire_xcdrv2WalkMemberStepSetupError ⟨fields⟩
        (Slice.len fields) i c ⦃ r =>
          r = pass c ((fields.val.drop i.val).map (·.label)).Nodup .DuplicateName ⦄ := by
  have hl : (Slice.len fields).val = fields.val.length := by simp
  have hfl : fields.length = fields.val.length := rfl
  intro t
  induction t with
  | zero =>
    intro i ht
    rw [walk_end _ _ _ _ _ (by omega), List.drop_eq_nil_of_le (by omega)]
    simp [pass]
  | succ t ih =>
    intro i ht
    have hlt : i.val < fields.val.length := by omega
    rw [walk_next _ _ _ _ _ (by omega), drop_cons _ _ hlt]
    apply WP.spec_bind (distinct_names_step_spec fields i c hlt)
    intro r hr
    subst hr
    by_cases hm : fields.val[i.val].label ∈ (fields.val.drop (i.val + 1)).map (·.label)
    · simp only [pass, hm, not_true_eq_false, ↓reduceIte, WP.spec_ok, List.map_cons,
        List.nodup_cons, false_and]
    · simp only [pass, hm, not_false_eq_true, ↓reduceIte]
      have hj := usize_succ i (n := fields.length) (by omega) (slice_len_le_max fields)
      apply WP.spec_mono (ih (core.num.Usize.wrapping_add i 1#usize) (by rw [hj]; omega))
      intro r hr
      rw [hr, hj]
      simp only [pass, List.map_cons, List.nodup_cons, hm, not_false_eq_true, true_and]

theorem absLabel_inj {a b : Slice U8} : absLabel a = absLabel b ↔ a = b := by
  constructor
  · intro h
    simp only [absLabel, String.ofList_inj] at h
    apply Slice.ext
    apply List.map_injective_iff.mpr _ h
    intro x y hxy
    have hx : x.val < 256 := by scalar_tac
    have hy : y.val < 256 := by scalar_tac
    have := congrArg Char.toNat hxy
    simp only [Char.toNat_ofNat] at this
    apply UScalar.eq_of_val_eq
    split at this <;> split at this <;> omega
  · rintro rfl; rfl

/-- Unique Rust labels are exactly unique spec names. -/
theorem nodup_names (l : List primitive.Xcdr2Field) :
    (l.map (·.label)).Nodup ↔ ((absSchema l).map Field.name).Nodup := by
  have : (absSchema l).map Field.name = (l.map (·.label)).map absLabel := by
    simp [absSchema, absField, Function.comp_def]
  rw [this, List.nodup_map_iff (fun _ _ h => absLabel_inj.mp h)]

/-! ## Dimensions and defaults -/

theorem contains_zero_spec (s : Slice U32) :
    core.slice.Slice.contains core.cmp.PartialEqU32 s 0#u32 ⦃ r =>
      r = decide (∃ d ∈ s.val, d.val = 0) ⦄ := by
  unfold core.slice.Slice.contains
  simp only [core.cmp.PartialEqU32]
  generalize s.val = l
  induction l with
  | nil => exact (WP.spec_ok _).mpr (by simp)
  | cons d l ih =>
    simp only [List.anyM, liftFun2, core.cmp.impls.PartialEqU32.eq, bind_ok]
    by_cases hd : (0#u32 : U32) = d
    · have : d.val = 0 := by rw [← hd]; simp
      simp only [hd, decide_true, bind_tc_ok]
      have hx : (∃ d_1 ∈ d :: l, d_1.val = 0) := ⟨d, List.mem_cons_self, this⟩
      exact (WP.spec_ok (p := fun r => r = decide (∃ d_1 ∈ d :: l, d_1.val = 0)) true).mpr
        (by simp only [hx, decide_true])
    · have : d.val ≠ 0 := by intro h; apply hd; apply UScalar.eq_of_val_eq; rw [h]; simp
      simp only [hd, decide_false, bind_tc_ok]
      apply WP.spec_mono ih
      intro r hr; rw [hr]; simp [this]

/-- A member passes the per-member setup checks. -/
def Checked (f : primitive.Xcdr2Field) : Prop :=
  (∀ d ∈ (absField f).dimensions, 0 < d) ∧
    ∀ bs, f.default_bits = some bs →
      Sized (absField f) ∧ validBits (absField f) (absBytes bs) = true

theorem bool_of_ne_false {b : Bool} (h : ¬ b = false) : b = true := by
  cases b <;> simp_all

/-- A declared default is legal for a member the Rust core represents (`Sized`). -/
def defaultOK (f : Field) : Bool :=
  match f.defaultBits with
  | none => true
  | some bs => decide (Sized f) && validBits f bs

/-- Refusal of the per-member checks in declaration order: the first member with a zero
dimension gives `EmptyDimension`, otherwise the first with an ill-typed default gives
`InvalidDefault`. Stated in the spec's vocabulary only. -/
def memberRefusal : Schema → Option bounds.SetupError
  | [] => none
  | f :: fs =>
    if f.dimensions.all (fun d => decide (0 < d)) = false then some .EmptyDimension
    else if defaultOK f = false then some .InvalidDefault
    else memberRefusal fs

theorem memberRefusal_err : ∀ (s : Schema) (e : bounds.SetupError), memberRefusal s = some e →
    e = .EmptyDimension ∨ e = .InvalidDefault
  | [], _, h => by simp [memberRefusal] at h
  | f :: fs, e, h => by
    unfold memberRefusal at h
    split at h
    · cases h; simp
    · split at h
      · cases h; simp
      · exact memberRefusal_err fs e h

theorem dims_all_iff (f : primitive.Xcdr2Field) :
    (absField f).dimensions.all (fun d => decide (0 < d)) = true ↔
      ∀ d ∈ (absField f).dimensions, 0 < d := by
  simp [List.all_eq_true]

theorem defaultOK_iff (f : primitive.Xcdr2Field) :
    defaultOK (absField f) = true ↔
      ∀ bs, f.default_bits = some bs →
        Sized (absField f) ∧ validBits (absField f) (absBytes bs) = true := by
  cases hd : f.default_bits with
  | none => simp [defaultOK, absField, hd]
  | some bits =>
    have : (absField f).defaultBits = some (absBytes bits) := by simp [absField, hd]
    simp [defaultOK, this, Bool.and_eq_true]

theorem memberRefusal_none : ∀ (l : List primitive.Xcdr2Field),
    memberRefusal (absSchema l) = none ↔ ∀ g ∈ l, Checked g
  | [] => by simp [memberRefusal, absSchema]
  | f :: l => by
    rw [absSchema_cons]
    unfold memberRefusal
    simp only [List.forall_mem_cons, Checked]
    by_cases h1 : (absField f).dimensions.all (fun d => decide (0 < d)) = false
    · rw [ite_eq_left h1]
      have : ¬ ∀ d ∈ (absField f).dimensions, 0 < d := by
        rw [← dims_all_iff]; simp [h1]
      simp [this]
    · rw [ite_eq_right h1]
      have hd : ∀ d ∈ (absField f).dimensions, 0 < d :=
        (dims_all_iff f).mp (bool_of_ne_false h1)
      by_cases h2 : defaultOK (absField f) = false
      · rw [ite_eq_left h2]
        have : ¬ ∀ bs, f.default_bits = some bs →
            Sized (absField f) ∧ validBits (absField f) (absBytes bs) = true := by
          rw [← defaultOK_iff]; simp [h2]
        simp [this]
      · rw [ite_eq_right h2, memberRefusal_none l]
        have : ∀ bs, f.default_bits = some bs →
            Sized (absField f) ∧ validBits (absField f) (absBytes bs) = true :=
          (defaultOK_iff f).mp (bool_of_ne_false h2)
        simp only [Checked] at *
        exact ⟨fun h => ⟨⟨hd, this⟩, h⟩, fun h => h.2⟩

/-- The outcome of the member checks for a refusal `e`. -/
def refusing (c : U64) : Option bounds.SetupError → core.result.Result U64 bounds.SetupError
  | none => .Ok c
  | some e => .Err e

/-- `MemberChecks::step` reports exactly `memberRefusal` for its member. -/
theorem member_checks_step_spec (fields : Slice primitive.Xcdr2Field) (i : Usize) (c : U64)
    (hin : i.val < fields.val.length) :
    bounds.MemberChecks.Insts.Up_wire_xcdrv2WalkMemberStepSetupError.step ⟨fields⟩ i c ⦃ r =>
      r = refusing c (memberRefusal (absSchema [fields.val[i.val]])) ⦄ := by
  unfold bounds.MemberChecks.Insts.Up_wire_xcdrv2WalkMemberStepSetupError.step
  rw [get_usize_eq, List.getElem?_eq_getElem hin]
  simp only [bind_ok]
  set f := fields.val[i.val] with hf
  have hone : memberRefusal (absSchema [f]) =
      if (absField f).dimensions.all (fun d => decide (0 < d)) = false then some .EmptyDimension
      else if defaultOK (absField f) = false then some .InvalidDefault else none := by
    simp only [absSchema, List.map_cons, List.map_nil, memberRefusal]
  rw [hone]
  apply WP.spec_bind (contains_zero_spec _)
  intro b hb
  subst hb
  have hdims : (absField f).dimensions.all (fun d => decide (0 < d)) = false ↔
      ∃ d ∈ f.dimensions.val, d.val = 0 := by
    rw [← Bool.not_eq_true, dims_all_iff]
    simp only [absField, List.mem_map]
    constructor
    · intro h; by_contra h'; apply h; rintro _ ⟨d, hd, rfl⟩; by_contra h0
      exact h' ⟨d, hd, by omega⟩
    · rintro ⟨d, hd, h0⟩ h; have := h d.val ⟨d, hd, rfl⟩; omega
  by_cases hz : ∃ d ∈ f.dimensions.val, d.val = 0
  · rw [ite_eq_left (hdims.mpr hz)]
    simp only [hz, decide_true, ↓reduceIte, WP.spec_ok, refusing]
  · rw [ite_eq_right (fun h => hz (hdims.mp h))]
    simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
    cases hdef : f.default_bits with
    | none =>
      have : defaultOK (absField f) = true := by simp [defaultOK, absField, hdef]
      simp only [WP.spec_ok, this, Bool.true_eq_false, ↓reduceIte, refusing]
    | some bits =>
      simp only
      apply WP.spec_bind (admits_spec _ bits)
      intro a ha
      subst ha
      have hok : defaultOK (absField f) = (decide (Sized (absField f)) &&
          validBits (absField f) (absBytes bits)) := by
        simp [defaultOK, absField, hdef]
      rw [← hok]
      by_cases hv : defaultOK (absField f) = true
      · simp only [hv, ↓reduceIte, Bool.true_eq_false, WP.spec_ok, refusing]
      · simp only [Bool.not_eq_true] at hv
        simp only [hv, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, refusing]

theorem memberRefusal_cons (f : Field) (fs : Schema) :
    memberRefusal (f :: fs) = (memberRefusal [f]).or (memberRefusal fs) := by
  simp only [memberRefusal]
  split_ifs <;> simp

/-- The walk reports exactly `memberRefusal` for the members from `i` on. -/
theorem member_checks_walk_spec (fields : Slice primitive.Xcdr2Field) (c : U64) :
    ∀ (t : Nat) (i : Usize), fields.length - i.val = t →
      walk.walk_loop bounds.MemberChecks.Insts.Up_wire_xcdrv2WalkMemberStepSetupError ⟨fields⟩
        (Slice.len fields) i c ⦃ r =>
          r = refusing c (memberRefusal (absSchema (fields.val.drop i.val))) ⦄ := by
  have hl : (Slice.len fields).val = fields.val.length := by simp
  have hfl : fields.length = fields.val.length := rfl
  intro t
  induction t with
  | zero =>
    intro i ht
    rw [walk_end _ _ _ _ _ (by omega), List.drop_eq_nil_of_le (by omega)]
    simp [refusing, absSchema, memberRefusal]
  | succ t ih =>
    intro i ht
    have hlt : i.val < fields.val.length := by omega
    rw [walk_next _ _ _ _ _ (by omega), drop_cons _ _ hlt, absSchema_cons, memberRefusal_cons]
    apply WP.spec_bind (member_checks_step_spec fields i c hlt)
    intro r hr
    subst hr
    have h1 : absSchema [fields.val[i.val]] = [absField fields.val[i.val]] := rfl
    rw [h1]
    cases memberRefusal [absField fields.val[i.val]] with
    | some e => simp only [refusing, WP.spec_ok, Option.some_or]
    | none =>
      simp only [refusing, Option.none_or]
      have hj := usize_succ i (n := fields.length) (by omega) (slice_len_le_max fields)
      apply WP.spec_mono (ih (core.num.Usize.wrapping_add i 1#usize) (by rw [hj]; omega))
      intro r hr
      rw [hr, hj]
      rfl

/-! ## Setup -/

/-- The refusal `SizeClass::new` reports, as the conjuncts of `validSchema` in the order it
checks them: member count, then the per-member checks, body length, frame extent and names.
`none` exactly when `validSchema` holds (`size_class_new_spec`). -/
def setupRefusal (limit : Nat) (s : Schema) : Option bounds.SetupError :=
  if 268402688 < s.length then some .TooManyFields
  else match memberRefusal s with
    | some e => some e
    | none =>
      if 2 ^ 32 ≤ bodyLength 8 s then some .BodyTooLarge
      else if limit < extent s then some .ExceedsBound
      else if (s.map Field.name).Nodup then none
      else some .DuplicateName

theorem memberRefusal_none_iff : ∀ (s : Schema), (∀ f ∈ s, size f < 2 ^ 32) →
    (memberRefusal s = none ↔ (s.all fun f => f.dimensions.all (fun d => decide (0 < d)) &&
      match f.defaultBits with
      | none => true
      | some bs => validBits f bs) = true)
  | [], _ => by simp [memberRefusal]
  | f :: fs, h => by
    have hf : size f < 2 ^ 32 := h f List.mem_cons_self
    have ih := memberRefusal_none_iff fs (fun g hg => h g (List.mem_cons_of_mem _ hg))
    unfold memberRefusal
    simp only [List.all_cons, Bool.and_eq_true]
    by_cases h1 : f.dimensions.all (fun d => decide (0 < d)) = false
    · rw [ite_eq_left h1]; simp [h1]
    · rw [ite_eq_right h1]
      have h1' := bool_of_ne_false h1
      have hsz : Sized f := ⟨by simpa [List.all_eq_true] using h1', hf⟩
      have hd : defaultOK f = (match f.defaultBits with
          | none => true
          | some bs => validBits f bs) := by
        unfold defaultOK; split <;> simp [hsz]
      by_cases h2 : defaultOK f = false
      · rw [ite_eq_left h2]; rw [hd] at h2; simp [h2]
      · rw [ite_eq_right h2, ih]
        have h2' := bool_of_ne_false h2
        rw [hd] at h2'
        simp [h1', h2']

/-- The setup refusal is absent exactly when `validSchema` holds. -/
theorem setupRefusal_none (limit : Nat) (s : Schema) :
    setupRefusal limit s = none ↔ validSchema limit s = true := by
  have h256 : (256 : Nat) ^ 4 = 2 ^ 32 := by norm_num
  have hv : validSchema limit s = true ↔ s.length ≤ 268402688 ∧ (s.map Field.name).Nodup ∧
      bodyLength 8 s < 2 ^ 32 ∧ ¬ limit < extent s ∧
      (s.all fun f => f.dimensions.all (fun d => decide (0 < d)) &&
        match f.defaultBits with
        | none => true
        | some bs => validBits f bs) = true := by
    unfold validSchema extent
    simp only [Bool.and_eq_true, decide_eq_true_eq, h256, not_lt, and_assoc]
    exact Iff.rfl
  rw [hv]
  unfold setupRefusal
  by_cases h0 : 268402688 < s.length
  · rw [ite_eq_left h0]
    simp only [reduceCtorEq, false_iff, not_and]
    intro h; omega
  rw [ite_eq_right h0]
  by_cases hn : 2 ^ 32 ≤ bodyLength 8 s
  · have : ¬ (s.length ≤ 268402688 ∧ (s.map Field.name).Nodup ∧ bodyLength 8 s < 2 ^ 32 ∧
        ¬ limit < extent s ∧ (s.all fun f => f.dimensions.all (fun d => decide (0 < d)) &&
          match f.defaultBits with
          | none => true
          | some bs => validBits f bs) = true) := fun h => by omega
    cases memberRefusal s with
    | some e => simp only [reduceCtorEq, false_iff]; exact this
    | none => simp only [ite_eq_left hn, reduceCtorEq, false_iff]; exact this
  have hsz : ∀ f ∈ s, size f < 2 ^ 32 := fun f hf => by
    have := size_le_bodyLength 8 s f hf; omega
  have hm := memberRefusal_none_iff s hsz
  cases hr : memberRefusal s with
  | some e =>
    simp only [reduceCtorEq, false_iff]
    intro h; have := hm.mpr h.2.2.2.2; rw [hr] at this; cases this
  | none =>
    have ha := hm.mp hr
    simp only [ite_eq_right hn]
    have hn' : bodyLength 8 s < 2 ^ 32 := by omega
    by_cases hx : limit < extent s
    · rw [ite_eq_left hx]
      simp only [reduceCtorEq, false_iff]
      intro h; exact h.2.2.2.1 hx
    · rw [ite_eq_right hx]
      by_cases hd : (s.map Field.name).Nodup
      · rw [ite_eq_left hd]; simp only [true_iff]; exact ⟨by omega, hd, hn', hx, ha⟩
      · rw [ite_eq_right hd]; simp only [reduceCtorEq, false_iff]; intro h; exact hd h.2.1

/-- `SizeClass::new` accepts exactly the declarations satisfying `validSchema` and fixes the
spec's `bodyLength 8` and `extent`. A refusal names the first failing conjunct. -/
@[step]
theorem size_class_new_spec (limits : bounds.CodecBounds) (fields : Slice primitive.Xcdr2Field) :
    bounds.SizeClass.impl.new limits fields ⦃ r =>
      match r with
      | .Ok sc => validSchema limits.max_size.val (absSchema fields.val) = true ∧
          setupRefusal limits.max_size.val (absSchema fields.val) = none ∧
          sc.delimiter.val = bodyLength 8 (absSchema fields.val) ∧
          sc.frame_length.val = extent (absSchema fields.val)
      | .Err e => validSchema limits.max_size.val (absSchema fields.val) = false ∧
          setupRefusal limits.max_size.val (absSchema fields.val) = some e ⦄ := by
  unfold bounds.SizeClass.impl.new
  have hML : bounds.MEMBER_LIMIT.val = 268402688 := by simp [bounds.MEMBER_LIMIT]
  dsimp only
  have h0 : ((0#usize : Usize).val) = 0 := by simp
  set s := absSchema fields.val with hs
  have hlen : s.length = fields.length := by simp [hs, absSchema, Slice.length]
  -- The per-member conditions of `validSchema`.
  have hall : (s.all fun f => f.dimensions.all (fun d => decide (0 < d)) &&
      match f.defaultBits with
      | none => true
      | some bs => validBits f bs) = true ↔
      ∀ g ∈ fields.val, (∀ d ∈ (absField g).dimensions, 0 < d) ∧
        ∀ bs, g.default_bits = some bs → validBits (absField g) (absBytes bs) = true := by
    simp only [hs, absSchema, List.all_map, List.all_eq_true, Function.comp_apply, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq]
    apply forall_congr'; intro g; apply forall_congr'; intro _
    apply and_congr Iff.rfl
    cases hd : g.default_bits <;> simp [absField, hd]
  split
  · rename_i h
    apply (WP.spec_ok _).mpr
    have : ¬ s.length ≤ 268402688 := by rw [hlen]; scalar_tac
    refine ⟨by simp only [validSchema]; simp [this], ?_⟩
    unfold setupRefusal
    rw [ite_eq_left (by omega)]
  · rename_i h
    have hle : s.length ≤ 268402688 := by rw [hlen]; scalar_tac
    have hcount : ¬ 268402688 < s.length := by omega
    apply WP.spec_bind (member_checks_walk_spec fields 0#u64 fields.length 0#usize (by simp))
    intro r hr0
    rw [h0, List.drop_zero, ← hs] at hr0
    subst hr0
    cases hr0 : memberRefusal s with
    | some e =>
      apply (WP.spec_ok _).mpr
      refine ⟨?_, by unfold setupRefusal; rw [ite_eq_right hcount, hr0]⟩
      have hr : ¬ ∀ g ∈ fields.val, Checked g := by
        rw [← memberRefusal_none, ← hs, hr0]; simp
      simp only [validSchema, hle, decide_true, Bool.true_and, Bool.and_eq_false_iff]
      by_cases hb : bodyLength 8 s < 2 ^ 32
      · right
        rw [Bool.eq_false_iff]
        intro ha
        apply hr
        intro g hg
        have ⟨hd, hdef⟩ := hall.mp ha g hg
        have hsz : Sized (absField g) := ⟨hd, by
          have := size_le_bodyLength 8 s (absField g) (by simp [hs, absSchema]; exact ⟨g, hg, rfl⟩)
          omega⟩
        exact ⟨hd, fun bs hbs => ⟨hsz, hdef bs hbs⟩⟩
      · left
        have hb' : ¬ bodyLength 8 s < 4294967296 := by simpa using hb
        simp [hb']
    | none =>
      simp only [refusing]
      have hr : ∀ g ∈ fields.val, Checked g := by rw [← memberRefusal_none, ← hs]; exact hr0
      have hchk := hall.mpr (fun g hg => ⟨(hr g hg).1, fun bs hbs => ((hr g hg).2 bs hbs).2⟩)
      have hsized : bodyLength 8 s < 2 ^ 32 → ∀ g ∈ s, Sized g := by
        intro hn g hg
        simp only [hs, absSchema, List.mem_map] at hg
        obtain ⟨f, hf, rfl⟩ := hg
        exact ⟨(hr f hf).1, by
          have := size_le_bodyLength 8 s (absField f) (by simp [hs, absSchema]; exact ⟨f, hf, rfl⟩)
          omega⟩
      have hfull : fields.val.take (Slice.len fields).val = fields.val := by simp
      apply WP.spec_bind (body_length_spec fields (Slice.len fields) (by simp))
      intro o ho
      rw [hfull, ← hs] at ho
      cases o with
      | none =>
        apply (WP.spec_ok _).mpr
        have hn : ¬ bodyLength 8 s < 2 ^ 32 := by
          intro hn
          rw [ite_eq_left ⟨hsized hn, hn⟩] at ho
          simp at ho
        have hn' : ¬ bodyLength 8 s < 4294967296 := by simpa using hn
        refine ⟨by simp [validSchema, hn'], ?_⟩
        unfold setupRefusal
        rw [ite_eq_right hcount, hr0]
        simp only
        rw [ite_eq_left (by omega)]
      | some body =>
        have ⟨hsz, hn, hbody⟩ : (∀ g ∈ s, Sized g) ∧ bodyLength 8 s < 2 ^ 32 ∧
            body.val = bodyLength 8 s := by
          split at ho
          · rename_i hc; exact ⟨hc.1, hc.2, by simpa using ho⟩
          · simp at ho
        have hb32 : body.val < 2 ^ 32 := by omega
        simp only [lift, bind_ok]
        step with padding_spec as ⟨p, hp⟩
        have h8 : (core.num.U64.wrapping_add body 8#u64).val = body.val + 8 := by
          rw [u64_wadd _ _ (by simp; omega)]; simp
        have hext : (core.num.U64.wrapping_add (core.num.U64.wrapping_add body 8#u64) p).val =
            extent s := by
          have := padding_lt body.val
          rw [u64_wadd _ _ (by rw [h8]; omega), h8, hp, hbody, extent]
          omega
        split
        · rename_i hx
          apply (WP.spec_ok _).mpr
          have hxe : extent s > limits.max_size.val := by rw [← hext]; exact hx
          have : ¬ 8 + bodyLength 8 s + padding (bodyLength 8 s) ≤ limits.max_size.val := by
            simp only [extent] at hxe; omega
          refine ⟨by simp [validSchema, this], ?_⟩
          unfold setupRefusal
          rw [ite_eq_right hcount, hr0]
          simp only
          rw [ite_eq_right (by omega), ite_eq_left hxe]
        · rename_i hx
          have hle' : 8 + bodyLength 8 s + padding (bodyLength 8 s) ≤ limits.max_size.val := by
            have : extent s ≤ limits.max_size.val := by rw [← hext]; exact Nat.le_of_not_lt hx
            simpa [extent] using this
          apply WP.spec_bind (distinct_names_walk_spec fields 0#u64 fields.length 0#usize (by simp))
          intro d hd
          subst hd
          rw [h0, List.drop_zero]
          have hnd := nodup_names fields.val
          rw [← hs] at hnd
          have hxe : ¬ limits.max_size.val < extent s := by simp only [extent]; omega
          by_cases hu : (fields.val.map (·.label)).Nodup
          · simp only [pass, hu, ↓reduceIte]
            apply (WP.spec_ok _).mpr
            refine ⟨?_, ?_, hbody, hext⟩
            rotate_left
            · unfold setupRefusal
              rw [ite_eq_right hcount, hr0]
              simp only
              rw [ite_eq_right (by omega), ite_eq_right hxe, ite_eq_left (hnd.mp hu)]
            unfold validSchema
            rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
            exact ⟨hle, ⟨hnd.mp hu, hn, hle'⟩, hchk⟩
          · simp only [pass, hu, ↓reduceIte]
            apply (WP.spec_ok _).mpr
            refine ⟨by simp [validSchema, ← hnd, hu], ?_⟩
            unfold setupRefusal
            rw [ite_eq_right hcount, hr0]
            simp only
            rw [ite_eq_right (by omega), ite_eq_right hxe, ite_eq_right (fun h => hu (hnd.mpr h))]

/-! ## Accessors and equality -/

@[step]
theorem size_class_body_length_spec (sc : bounds.SizeClass) :
    bounds.SizeClass.impl.body_length sc ⦃ r => r = sc.delimiter ⦄ := by
  simp [bounds.SizeClass.impl.body_length]

@[step]
theorem size_class_extent_spec (sc : bounds.SizeClass) :
    bounds.SizeClass.impl.extent sc ⦃ r => r = sc.frame_length ⦄ := by
  simp [bounds.SizeClass.impl.extent]

theorem codec_bounds_eq_spec (a b : bounds.CodecBounds) :
    bounds.CodecBounds.Insts.CoreCmpPartialEqCodecBounds.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  obtain ⟨x⟩ := a
  obtain ⟨y⟩ := b
  simp [bounds.CodecBounds.Insts.CoreCmpPartialEqCodecBounds.eq]

theorem size_class_eq_spec (a b : bounds.SizeClass) :
    bounds.SizeClass.Insts.CoreCmpPartialEqSizeClass.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  obtain ⟨x1, x2⟩ := a
  obtain ⟨y1, y2⟩ := b
  unfold bounds.SizeClass.Insts.CoreCmpPartialEqSizeClass.eq
  by_cases h : x1 = y1 <;> simp [h]

theorem setup_error_eq_spec (a b : bounds.SetupError) :
    bounds.SetupError.Insts.CoreCmpPartialEqSetupError.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  cases a <;> cases b <;> simp [bounds.SetupError.Insts.CoreCmpPartialEqSetupError.eq,
    bounds.SetupError.read_discriminant]

end UpWireXcdr2Core

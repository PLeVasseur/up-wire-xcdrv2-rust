-- SPDX-License-Identifier: Apache-2.0
import UpWireXcdr2Core.Encode

/-!
# `up_wire_xcdrv2::codec` decoding refines `delimiter`, `trailer`, `structural`, `scan`,
# `extract` and `decode` with canonical options and zero padding

A wire's endpoint is `single w limit`: its reader is the only approved writer. In addition to the
spec's structural checks and Boolean scan, the decoder enforces canonical encapsulation options
(`frame[2] = 0`, `frame[3] < 4`) and zero alignment-gap and trailing padding octets. The decoder
returns the body bound to its declaration (`BodyOK`); `member` and `next_member` cut each member
view from it, which is `materialize` for a single writer (there is no missing suffix, so no
defaults are synthesised).
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Wires UPProtocol.Wires.XCDR2

namespace UpWireXcdr2Core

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
      ite_eq_right n5, decide_eq_true h5, h6, guard, ↓reduceIte]
    simp [h6, materialize_self]
  · simp_all

/-! ## Canonical encapsulation options and zero padding -/

/-- Canonical encapsulation options: byte 2 is zero and the upper six bits of byte 3 are zero. -/
def canonicalOptions (bs : Bytes) : Prop :=
  ((bs.drop 2).headD 0) = 0 ∧ ((bs.drop 3).headD 0).toNat < 4

instance (bs : Bytes) : Decidable (canonicalOptions bs) := by
  unfold canonicalOptions
  infer_instance

/-- All trailing padding octets after the declared body are zero. -/
def zeroTrailer (bs : Bytes) : Bool :=
  (bs.drop (8 + delimiter bs)).all (fun b => b == 0)

/-- All internal alignment-gap octets before each member are zero. -/
def zeroGaps (p : Nat) : Schema → Bytes → Bool
  | [], _ => true
  | f :: fs, bs =>
    let step := gap p f + size f
    (bs.take (gap p f)).all (fun b => b == 0) &&
      zeroGaps (p + step) fs (bs.drop step)

/-- Per-member body scan refusal: nonzero alignment gap (`NonZeroPadding`) before Boolean check
(`InvalidBoolean`). -/
def scanRefusal (p : Nat) : Schema → Bytes → Option codec.Xcdr2Error
  | [], _ => none
  | f :: fs, bs =>
    let step := gap p f + size f
    if (bs.take (gap p f)).all (fun b => b == 0) = false then some .NonZeroPadding
    else if (decide (f.kind ≠ .boolean) || boolRun (size f) (bs.drop (gap p f))) = false then
      some .InvalidBoolean
    else scanRefusal (p + step) fs (bs.drop step)

theorem scanRefusal_cons (p : Nat) (f : Field) (fs : Schema) (bs : Bytes) :
    scanRefusal p (f :: fs) bs =
      (scanRefusal p [f] bs).or
        (scanRefusal (p + (gap p f + size f)) fs (bs.drop (gap p f + size f))) := by
  simp only [scanRefusal]
  split_ifs <;> simp

theorem scanRefusal_none : ∀ (p : Nat) (s : Schema) (bs : Bytes),
    scanRefusal p s bs = none ↔ zeroGaps p s bs = true ∧ scan p s bs = true
  | _, [], _ => by simp [scanRefusal, zeroGaps, scan]
  | p, f :: fs, bs => by
    rw [scanRefusal, zeroGaps, scan]
    cases hg : (bs.take (gap p f)).all (fun b => b == 0) <;>
      cases hb : (decide (f.kind ≠ .boolean) || boolRun (size f) (bs.drop (gap p f))) <;>
      simp [scanRefusal_none]

/-- The refusal `decode` reports for a single-writer endpoint: structural checks (with canonical
options), zero trailing padding, then member-by-member alignment gaps and Boolean scan. -/
def decodeRefusal (s : Schema) (bs : Bytes) : Option codec.Xcdr2Error :=
  if bs.length < 8 then some .Truncated
  else if bs.take 2 ≠ [0, 9] ∨ ¬ canonicalOptions bs then some .Encapsulation
  else if bs.length ≠ 8 + delimiter bs + trailer bs then some .LengthMismatch
  else if bs.length % 4 ≠ 0 then some .Misaligned
  else if bodyLength 8 s ≠ delimiter bs then some .UnknownWriter
  else if zeroTrailer bs = false then some .NonZeroPadding
  else scanRefusal 8 s (bodyBytes bs)

/-- With `validSchema`, `decodeRefusal` is absent iff the frame is canonical and `decode` accepts it. -/
theorem decodeRefusal_none (s : Schema) (limit : Nat) (hv : validSchema limit s = true)
    (bs : Bytes) :
    decodeRefusal s bs = none ↔
      canonicalOptions bs ∧ zeroTrailer bs = true ∧ zeroGaps 8 s (bodyBytes bs) = true ∧
      decode (single s limit) bs ≠ none := by
  rw [decode_single s limit hv, decodeRefusal]
  by_cases h1 : bs.length < 8
  · rw [ite_eq_left h1, ite_eq_left h1]; simp
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : bs.take 2 ≠ [0, 9]
  · rw [ite_eq_left (Or.inl h2), ite_eq_left h2]; simp
  rw [ite_eq_right h2]
  by_cases hc : canonicalOptions bs
  swap
  · rw [ite_eq_left (Or.inr hc)]; simp [hc]
  have hnc : ¬ (bs.take 2 ≠ [0, 9] ∨ ¬ canonicalOptions bs) := fun h => h.elim h2 (· hc)
  rw [ite_eq_right hnc]
  by_cases h3 : bs.length ≠ 8 + delimiter bs + trailer bs
  · rw [ite_eq_left h3, ite_eq_left h3]; simp
  rw [ite_eq_right h3, ite_eq_right h3]
  by_cases h4 : bs.length % 4 ≠ 0
  · rw [ite_eq_left h4, ite_eq_left h4]; simp
  rw [ite_eq_right h4, ite_eq_right h4]
  by_cases h5 : bodyLength 8 s ≠ delimiter bs
  · rw [ite_eq_left h5, ite_eq_left h5]; simp
  rw [ite_eq_right h5, ite_eq_right h5]
  cases ht : zeroTrailer bs with
  | false => simp
  | true =>
    simp only [Bool.true_eq_false, ↓reduceIte, hc, true_and, scanRefusal_none]
    cases scan 8 s (bodyBytes bs) <;> simp

section refusal
variable {s : Schema} {bs : Bytes}

theorem refusal_truncated (h1 : bs.length < 8) : decodeRefusal s bs = some .Truncated := by
  rw [decodeRefusal, ite_eq_left h1]

theorem refusal_encapsulation (h1 : ¬ bs.length < 8)
    (h2 : bs.take 2 ≠ [0, 9] ∨ ¬ canonicalOptions bs) :
    decodeRefusal s bs = some .Encapsulation := by
  rw [decodeRefusal, ite_eq_right h1, ite_eq_left h2]

theorem refusal_length (h1 : ¬ bs.length < 8)
    (h2 : ¬ (bs.take 2 ≠ [0, 9] ∨ ¬ canonicalOptions bs))
    (h3 : bs.length ≠ 8 + delimiter bs + trailer bs) :
    decodeRefusal s bs = some .LengthMismatch := by
  rw [decodeRefusal, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]

theorem refusal_misaligned (h1 : ¬ bs.length < 8)
    (h2 : ¬ (bs.take 2 ≠ [0, 9] ∨ ¬ canonicalOptions bs))
    (h3 : ¬ bs.length ≠ 8 + delimiter bs + trailer bs) (h4 : bs.length % 4 ≠ 0) :
    decodeRefusal s bs = some .Misaligned := by
  rw [decodeRefusal, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]

theorem refusal_unknown (h1 : ¬ bs.length < 8)
    (h2 : ¬ (bs.take 2 ≠ [0, 9] ∨ ¬ canonicalOptions bs))
    (h3 : ¬ bs.length ≠ 8 + delimiter bs + trailer bs) (h4 : ¬ bs.length % 4 ≠ 0)
    (h5 : bodyLength 8 s ≠ delimiter bs) :
    decodeRefusal s bs = some .UnknownWriter := by
  rw [decodeRefusal, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
    ite_eq_left h5]

theorem refusal_trailer (h1 : ¬ bs.length < 8)
    (h2 : ¬ (bs.take 2 ≠ [0, 9] ∨ ¬ canonicalOptions bs))
    (h3 : ¬ bs.length ≠ 8 + delimiter bs + trailer bs) (h4 : ¬ bs.length % 4 ≠ 0)
    (h5 : ¬ bodyLength 8 s ≠ delimiter bs) (h6 : zeroTrailer bs = false) :
    decodeRefusal s bs = some .NonZeroPadding := by
  rw [decodeRefusal, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
    ite_eq_right h5, ite_eq_left h6]

theorem refusal_scan (h1 : ¬ bs.length < 8)
    (h2 : ¬ (bs.take 2 ≠ [0, 9] ∨ ¬ canonicalOptions bs))
    (h3 : ¬ bs.length ≠ 8 + delimiter bs + trailer bs) (h4 : ¬ bs.length % 4 ≠ 0)
    (h5 : ¬ bodyLength 8 s ≠ delimiter bs) (h6 : ¬ zeroTrailer bs = false) :
    decodeRefusal s bs = scanRefusal 8 s (bodyBytes bs) := by
  rw [decodeRefusal, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
    ite_eq_right h5, ite_eq_right h6]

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

/-! ## Body scan (alignment gaps and Boolean octets) -/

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

theorem get_range_from_ex {α} (s : Slice α) (a : Usize) (ha : a.val ≤ s.length) :
    ∃ v : Slice α, core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice α) s
      { start := a } = ok (some v) ∧ v.val = s.val.drop a.val := by
  refine ⟨s.drop a, ?_, by simp [Slice.drop]⟩
  change core.slice.index.SliceIndexRangeFromUsizeSlice.get { start := a } s = _
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.get
  rw [ite_eq_left ha]

theorem u64_to_usize_small_spec (x : U64) (h : x.val < 2 ^ 32) :
    primitive.u64_to_usize x ⦃ r => ∃ u, r = some u ∧ u.val = x.val ⦄ := by
  apply WP.spec_mono (u64_to_usize_spec x)
  intro r hr
  cases r with
  | none =>
    have := usize_size_ge
    have := usize_max_eq
    omega
  | some u => exact ⟨u, rfl, hr⟩

theorem u64_to_usize_le_spec (x : U64) {n : Nat} (h : x.val ≤ n) (hn : n ≤ Usize.max) :
    primitive.u64_to_usize x ⦃ r => ∃ u, r = some u ∧ u.val = x.val ⦄ := by
  apply WP.spec_mono (u64_to_usize_spec x)
  intro r hr
  cases r with
  | none => omega
  | some u => exact ⟨u, rfl, hr⟩

/-- `BodyScan::step` checks one member's zero alignment gap and (for Boolean) valid octets,
advancing the cursor past the member. -/
theorem scan_step_spec (fields : Slice primitive.Xcdr2Field) (body : Slice U8) (i : Usize) (c : U64)
    (hin : i.val < fields.val.length) (hsz : Sized (absField fields.val[i.val]))
    (hc : c.val + bodyLength (8 + c.val) (absSchema [fields.val[i.val]]) < 2 ^ 32)
    (hb : c.val + bodyLength (8 + c.val) (absSchema [fields.val[i.val]]) ≤ body.length) :
    codec.BodyScan.Insts.Up_wire_xcdrv2WalkMemberStepXcdr2Error.step ⟨fields, body⟩ i c ⦃ r =>
      match scanRefusal (8 + c.val) (absSchema [fields.val[i.val]]) ((absBytes body).drop c.val) with
      | none => ∃ d, r = .Ok d ∧
          d.val = c.val + bodyLength (8 + c.val) (absSchema [fields.val[i.val]])
      | some e => r = .Err e ⦄ := by
  unfold codec.BodyScan.Insts.Up_wire_xcdrv2WalkMemberStepXcdr2Error.step
  rw [get_usize_eq, List.getElem?_eq_getElem hin]
  simp only [bind_ok]
  set f := fields.val[i.val]
  have hone : bodyLength (8 + c.val) (absSchema [f]) =
      gap (8 + c.val) (absField f) + size (absField f) := by
    simp only [absSchema, List.map_cons, List.map_nil, bodyLength]; omega
  rw [hone] at hc hb ⊢
  have hsr : scanRefusal (8 + c.val) (absSchema [f]) ((absBytes body).drop c.val) =
      if (((absBytes body).drop c.val).take (gap (8 + c.val) (absField f))).all (fun b => b == 0) =
          false then some .NonZeroPadding
      else if (decide ((absField f).kind ≠ .boolean) || boolRun (size (absField f))
          (((absBytes body).drop c.val).drop (gap (8 + c.val) (absField f)))) = false then
        some .InvalidBoolean
      else none := by
    simp only [absSchema, List.map_cons, List.map_nil, scanRefusal]
  rw [hsr]
  step with placement_spec as ⟨o, ho⟩
  cases o with
  | none => exfalso; exact ho ⟨by omega, hsz⟩
  | some p =>
    obtain ⟨a, b⟩ := p
    obtain ⟨_, _, ha, hbv⟩ := ho
    simp only [uncurry_apply_pair]
    have hbd : b.val = c.val + (gap (8 + c.val) (absField f) + size (absField f)) := by omega
    apply WP.spec_bind (u64_to_usize_small_spec c (by omega))
    rintro _ ⟨cu, rfl, hcu⟩
    apply WP.spec_bind (u64_to_usize_small_spec a (by omega))
    rintro _ ⟨au, rfl, hau⟩
    apply WP.spec_bind (u64_to_usize_small_spec b (by omega))
    rintro _ ⟨bu, rfl, hbu⟩
    simp only
    obtain ⟨gapSlice, hgetGap, hgapVal⟩ := get_range_ex body cu au (by omega) (by omega)
    rw [hgetGap]
    simp only [bind_ok]
    apply WP.spec_bind (zero_octets_spec gapSlice)
    intro gz hgz
    subst hgz
    have hgapBytes : absBytes gapSlice =
        ((absBytes body).drop c.val).take (gap (8 + c.val) (absField f)) := by
      simp only [absBytes, hgapVal, octets_slice, hcu, hau]
      congr 1
      omega
    rw [hgapBytes]
    by_cases hgz0 : (((absBytes body).drop c.val).take (gap (8 + c.val) (absField f))).all
        (fun b => b == 0) = false
    · simp only [hgz0, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    · have hgz1 : (((absBytes body).drop c.val).take (gap (8 + c.val) (absField f))).all
          (fun b => b == 0) = true := Bool.eq_true_of_not_eq_false hgz0
      simp only [hgz1, Bool.true_eq_false, ↓reduceIte]
      cases hk : f.kind
      case Boolean =>
        obtain ⟨octSlice, hgetOct, hoctVal⟩ := get_range_ex body au bu (by omega) (by omega)
        rw [hgetOct]
        simp only [bind_ok]
        apply WP.spec_bind (boolean_octets_spec octSlice)
        intro r hr
        subst hr
        have hsl : absBytes octSlice =
            (((absBytes body).drop c.val).drop (gap (8 + c.val) (absField f))).take
              (size (absField f)) := by
          simp only [absBytes, hoctVal, octets_slice, hau, hbu, List.drop_drop]
          rw [ha, hbv, ← ha, Nat.add_sub_cancel_left]
        have hbk : (absField f).kind = .boolean := by simp [absField, absKind, hk]
        have hlen : size (absField f) ≤ (((absBytes body).drop c.val).drop
            (gap (8 + c.val) (absField f))).length := by
          rw [List.length_drop, List.length_drop, absBytes_length]; omega
        rw [hsl, hbk, ← boolRun_eq _ _ hlen]
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_or]
        by_cases hrun : boolRun (size (absField f))
            (((absBytes body).drop c.val).drop (gap (8 + c.val) (absField f))) = true
        · simp only [hrun, Bool.true_eq_false, ↓reduceIte, WP.spec_ok]
          exact ⟨b, rfl, hbd⟩
        · have hrunf : boolRun (size (absField f))
              (((absBytes body).drop c.val).drop (gap (8 + c.val) (absField f))) = false := by
            cases h : boolRun (size (absField f))
              (((absBytes body).drop c.val).drop (gap (8 + c.val) (absField f))) <;> simp_all
          simp only [hrunf, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      all_goals
        have hbk : (absField f).kind ≠ .boolean := by simp [absField, absKind, hk]
        simp only [hbk, ne_eq, not_false_eq_true, decide_true, Bool.true_or, Bool.true_eq_false,
          ↓reduceIte, WP.spec_ok]
        exact ⟨b, rfl, hbd⟩

/-- The walk reports exactly `scanRefusal` for the members from `i` on. -/
theorem scan_walk_spec (fields : Slice primitive.Xcdr2Field) (body : Slice U8) :
    ∀ (t : Nat) (i : Usize) (c : U64), fields.length - i.val = t →
      (∀ g ∈ absSchema (fields.val.drop i.val), Sized g) →
      c.val + bodyLength (8 + c.val) (absSchema (fields.val.drop i.val)) < 2 ^ 32 →
      c.val + bodyLength (8 + c.val) (absSchema (fields.val.drop i.val)) ≤ body.length →
      walk.walk_loop codec.BodyScan.Insts.Up_wire_xcdrv2WalkMemberStepXcdr2Error ⟨fields, body⟩
        (Slice.len fields) i c ⦃ r =>
        match scanRefusal (8 + c.val) (absSchema (fields.val.drop i.val)) ((absBytes body).drop c.val) with
        | none => ∃ d, r = .Ok d
        | some e => r = .Err e ⦄ := by
  have hl : (Slice.len fields).val = fields.val.length := by simp
  have hfl : fields.length = fields.val.length := rfl
  intro t
  induction t with
  | zero =>
    intro i c ht _ _ _
    rw [walk_end _ _ _ _ _ (by omega), List.drop_eq_nil_of_le (by omega)]
    simp [absSchema, scanRefusal]
  | succ t ih =>
    intro i c ht hsz hc hb
    have hlt : i.val < fields.val.length := by omega
    rw [walk_next _ _ _ _ _ (by omega)]
    rw [drop_cons _ _ hlt] at hsz hc hb ⊢
    simp only [absSchema_cons, List.forall_mem_cons, bodyLength_cons] at hsz hc hb ⊢
    set f := fields.val[i.val] with hf
    rw [scanRefusal_cons]
    have hone : bodyLength (8 + c.val) (absSchema [f]) =
        gap (8 + c.val) (absField f) + size (absField f) := by
      simp only [absSchema, List.map_cons, List.map_nil, bodyLength]; omega
    have hs1 : absSchema [f] = [absField f] := rfl
    apply WP.spec_bind (scan_step_spec fields body i c hlt hsz.1 (by rw [← hf, hone]; omega)
      (by rw [← hf, hone]; omega))
    intro r hr
    rw [← hf, hone, hs1] at hr
    cases h1 : scanRefusal (8 + c.val) [absField f] ((absBytes body).drop c.val) with
    | none =>
      rw [h1] at hr
      obtain ⟨d, rfl, hd⟩ := hr
      simp only [Option.none_or]
      have hj := usize_succ i (n := fields.length) (by omega) (slice_len_le_max fields)
      have hpos : 8 + d.val = 8 + c.val + (gap (8 + c.val) (absField f) + size (absField f)) := by
        omega
      have hdrop : (absBytes body).drop d.val =
          ((absBytes body).drop c.val).drop (gap (8 + c.val) (absField f) + size (absField f)) := by
        rw [List.drop_drop, hd]
      have h := ih (core.num.Usize.wrapping_add i 1#usize) d (by rw [hj]; omega)
        (by rw [hj]; exact hsz.2) (by rw [hj, hpos]; omega) (by rw [hj, hpos]; omega)
      rw [hj, hpos, hdrop] at h
      exact h
    | some e =>
      rw [h1] at hr
      subst hr
      simp only [Option.some_or, WP.spec_ok]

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
the declaration was accepted at setup and the octets passed the structural checks, zero-gap scan
and Boolean scan. -/
def BodyOK (b : codec.DecodedBody) (limit : Nat) : Prop :=
  WireOK b.wire limit ∧ b.octets.length = bodyLength 8 (absSchema b.wire.members.val) ∧
    scan 8 (absSchema b.wire.members.val) (absBytes b.octets) = true ∧
    zeroGaps 8 (absSchema b.wire.members.val) (absBytes b.octets) = true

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
    ∃ x y xu yu v, o = some (x, y) ∧ y.val = offsetOf (absSchema b.wire.members.val) (i + 1) ∧
      primitive.u64_to_usize x = ok (some xu) ∧ primitive.u64_to_usize y = ok (some yu) ∧
      core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) b.octets
        { start := xu, «end» := yu } = ok (some v) ∧
      (memberViews b)[i]? = some (absBytes v) := by
  obtain ⟨⟨hv, _, _⟩, hbl, _, _⟩ := hb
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
    obtain ⟨ox, hux, xu, rfl, hcx⟩ := ok_of_spec (u64_to_usize_small_spec x (by omega))
    obtain ⟨oy, huy, yu, rfl, hcy⟩ := ok_of_spec (u64_to_usize_small_spec y (by omega))
    obtain ⟨v, hg, hvv⟩ := get_range_ex b.octets xu yu
      (by rw [hcx, hcy]; omega) (by rw [hcy, hbl]; omega)
    refine ⟨x, y, xu, yu, v, rfl, by omega, hux, huy, hg, ?_⟩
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
      obtain ⟨x, y, xu, yu, v, rfl, _, hux, huy, hg, hm⟩ :=
        member_at b limit hb index.val c hin ho o ho2
      simp only [uncurry_apply_pair]
      rw [hux, huy]
      simp only [bind_ok]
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

/-- `remaining` returns the exact count of unread members. -/
@[step]
theorem remaining_spec (v : codec.MemberViews) :
    codec.MemberViews.impl.remaining v ⦃ r =>
      r.val = v.body.wire.members.length - v.index.val ⦄ := by
  unfold codec.MemberViews.impl.remaining
  simp only [WP.spec_ok, core.num.Usize.saturating_sub, UScalar.saturating_sub]
  have hl : (Slice.len v.body.wire.members).val = v.body.wire.members.length := by simp
  have hb : v.body.wire.members.length ≤ Usize.max := slice_len_le_max _
  have hmax := usize_max_eq
  rw [UScalar.size_def] at hmax
  change (BitVec.ofNat UScalarTy.Usize.numBits
    (Max.max 0 ((Slice.len v.body.wire.members).val - v.index.val))).toNat =
    v.body.wire.members.length - v.index.val
  rw [BitVec.toNat_ofNat, hl, Nat.max_eq_right (Nat.zero_le _)]
  exact Nat.mod_eq_of_lt (by omega)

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
    obtain ⟨x, y, xu, yu, w, rfl, hy, hux, huy, hg, hm⟩ :=
      member_at v.body limit hb v.index.val v.cursor hin hc o ho
    have hj := usize_succ v.index (n := v.body.wire.members.length) (by omega)
      (slice_len_le_max v.body.wire.members)
    simp only [uncurry_apply_pair]
    rw [hux, huy]
    simp only [lift, bind_ok]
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

/-- The decoder returns the body, bound to its declaration, iff the frame satisfies canonical
encapsulation options, zero alignment-gap and trailing padding, and the spec's `decode` for the
single-writer endpoint. A refusal names the first failing check (`decodeRefusal`). -/
@[step]
theorem decode_spec (d : codec.Xcdr2Decoder) (limit : Nat) (hw : WireOK d.wire limit)
    (frame : Slice U8) :
    codec.Xcdr2Decoder.impl.decode d frame ⦃ r =>
      match r with
      | .Ok body => decodeRefusal (absSchema d.wire.members.val) (absBytes frame) = none ∧
          canonicalOptions (absBytes frame) ∧ zeroTrailer (absBytes frame) = true ∧
          body.wire = d.wire ∧ BodyOK body limit ∧
          absBytes body.octets = bodyBytes (absBytes frame) ∧
          decode (single (absSchema d.wire.members.val) limit) (absBytes frame) =
            some (memberViews body)
      | .Err e => decodeRefusal (absSchema d.wire.members.val) (absBytes frame) = some e ∧
          (canonicalOptions (absBytes frame) → zeroTrailer (absBytes frame) = true →
            zeroGaps 8 (absSchema d.wire.members.val) (bodyBytes (absBytes frame)) = true →
            decode (single (absSchema d.wire.members.val) limit) (absBytes frame) = none) ⦄ := by
  have hwire := hw
  obtain ⟨hv, hbody, _⟩ := hw
  obtain ⟨_, _, hn, _, hsz⟩ := validSchema_facts hv
  set fields := d.wire.members with hfields
  set s := absSchema fields.val with hs
  rw [decode_single s limit hv]
  unfold codec.Xcdr2Decoder.impl.decode
  rw [← hfields]
  step with usize_to_u64_spec as ⟨len64, hlen64⟩
  have hlenv : len64.val = frame.length := by rw [hlen64, Slice.len_val]
  have hab : (absBytes frame).length = frame.length := absBytes_length _
  have hfl : frame.val.length = frame.length := rfl
  split
  · rename_i h8
    apply (WP.spec_ok _).mpr
    have : (absBytes frame).length < 8 := by rw [hab, ← hlenv]; scalar_tac
    refine ⟨refusal_truncated this, fun _ _ _ => ?_⟩
    rw [ite_eq_left this]
  · rename_i h8
    have h8' : 8 ≤ frame.length := by
      have : ¬ len64.val < 8 := by scalar_tac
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
      have hbad0 : (absBytes frame).take 2 ≠ [0, 9] := by
        intro h
        apply hne
        apply UScalar.eq_of_val_eq
        have := (ht.mp h).1
        simpa [x0] using this
      refine ⟨refusal_encapsulation n1 (Or.inl hbad0), fun _ _ _ => ?_⟩
      rw [ite_eq_left hbad0]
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
        have hbad1 : (absBytes frame).take 2 ≠ [0, 9] := by
          intro h
          apply hne1
          apply UScalar.eq_of_val_eq
          have := (ht.mp h).2
          simpa [x1] using this
        refine ⟨refusal_encapsulation n1 (Or.inl hbad1), fun _ _ _ => ?_⟩
        rw [ite_eq_left hbad1]
      · rename_i hne1
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne1
        have e1 : (frame.val[1]'(by omega)).val = 9 := by
          rw [← x1]; simpa using congrArg UScalar.val hne1
        have n2t : ¬ ((absBytes frame).take 2 ≠ [0, 9]) := fun h => h (ht.mpr ⟨e0, e1⟩)
        rw [ite_eq_right n2t]
        step with octet_spec as ⟨o2, ho2⟩
        split
        · rename_i hne2
          apply (WP.spec_ok _).mpr
          simp only [bne_iff_ne, ne_eq] at hne2
          have hnc : ¬ canonicalOptions (absBytes frame) := by
            intro hc
            apply hne2
            apply UScalar.eq_of_val_eq
            have h20 : ((absBytes frame).drop 2).headD 0 = 0 := hc.1
            rw [ho2, h20]
            rfl
          exact ⟨refusal_encapsulation n1 (Or.inr hnc), fun hc _ _ => absurd hc hnc⟩
        · rename_i hne2
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne2
          have hc2 : ((absBytes frame).drop 2).headD 0 = 0 := by
            apply BitVec.eq_of_toNat_eq
            have h0' : o2.val = 0 := by rw [hne2]; rfl
            rw [← ho2, h0']
            rfl
          step with octet_spec as ⟨o3, ho3⟩
          split
          · rename_i hge3
            apply (WP.spec_ok _).mpr
            have hge4 : 4 ≤ o3.val := hge3
            have hnc : ¬ canonicalOptions (absBytes frame) := by
              intro hc
              have := hc.2
              rw [ho3] at hge4
              omega
            exact ⟨refusal_encapsulation n1 (Or.inr hnc), fun hc _ _ => absurd hc hnc⟩
          · rename_i hge3
            have hlt4 : o3.val < 4 := Nat.lt_of_not_le hge3
            have hc3 : (((absBytes frame).drop 3).headD 0).toNat < 4 := by rw [← ho3]; exact hlt4
            have hcan : canonicalOptions (absBytes frame) := ⟨hc2, hc3⟩
            have n2 : ¬ ((absBytes frame).take 2 ≠ [0, 9] ∨ ¬ canonicalOptions (absBytes frame)) := by
              rintro (h | h)
              · exact n2t h
              · exact h hcan
            step with delimiter_spec frame h8' as ⟨dl, hdl, hdl32⟩
            simp only [lift, bind_ok]
            have htr : o3.val = trailer (absBytes frame) := by
              unfold trailer
              rw [← ho3]
              exact (Nat.mod_eq_of_lt hlt4).symm
            have hsum : (core.num.U64.wrapping_add (core.num.U64.wrapping_add dl 8#u64) o3).val =
                8 + delimiter (absBytes frame) + trailer (absBytes frame) := by
              rw [u64_wadd _ _ (by rw [u64_wadd _ _ (by simp; omega)]; simp; omega),
                u64_wadd _ _ (by simp; omega), htr, hdl]
              simp; omega
            split
            · rename_i hneq
              apply (WP.spec_ok _).mpr
              simp only [bne_iff_ne, ne_eq] at hneq
              have hlenNe : (absBytes frame).length ≠ 8 + delimiter (absBytes frame) +
                  trailer (absBytes frame) := by
                intro h; apply hneq
                apply UScalar.eq_of_val_eq; rw [hlenv, hsum, ← hab, h]
              refine ⟨refusal_length n1 n2 hlenNe, fun _ _ _ => ?_⟩
              rw [ite_eq_left hlenNe]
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
              · have hb : (len64.val % (4#u64 : U64).val == 0) = true := by
                  rw [hlenv, h4v, ← hab]; simpa using hm
                rw [hb]
                simp only [↓reduceIte]
                rw [ite_eq_right (c := (absBytes frame).length % 4 ≠ 0) (fun h => h hm)]
                step with size_class_body_length_spec as ⟨bl, hbl⟩
                split
                · rename_i hdne
                  apply (WP.spec_ok _).mpr
                  simp only [bne_iff_ne, ne_eq] at hdne
                  have hunk : bodyLength 8 s ≠ delimiter (absBytes frame) := by
                    intro h; apply hdne
                    apply UScalar.eq_of_val_eq; rw [hdl, hbl, hbody, h]
                  refine ⟨refusal_unknown n1 n2 n3 (fun h => h hm) hunk, fun _ _ _ => ?_⟩
                  rw [ite_eq_left hunk]
                · rename_i hdne
                  have hde : dl.val = bodyLength 8 s := by
                    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hdne
                    rw [hdne, hbl, hbody]
                  have n5 : ¬ (bodyLength 8 s ≠ delimiter (absBytes frame)) :=
                    fun h => h (by rw [← hdl, hde])
                  rw [ite_eq_right n5]
                  have hw8 : (core.num.U64.wrapping_add dl 8#u64).val = 8 + dl.val := by
                    rw [u64_wadd _ _ (by simp; omega)]; simp; omega
                  have hle : (core.num.U64.wrapping_add dl 8#u64).val ≤ frame.length := by
                    rw [hw8]; have := heqv; rw [hab, ← hdl] at this; omega
                  apply WP.spec_bind (u64_to_usize_le_spec _ hle (slice_len_le_max frame))
                  rintro _ ⟨bodyEnd, rfl, hbe⟩
                  simp only
                  have hbeVal : bodyEnd.val = 8 + dl.val := by rw [hbe, hw8]
                  have h8u : ((8#usize : Usize).val) = 8 := by simp
                  obtain ⟨body, hget, hbv⟩ := get_range_ex frame 8#usize bodyEnd
                    (by rw [hbeVal, h8u]; omega) (by rw [hbeVal]; omega)
                  rw [hget]
                  simp only [bind_ok]
                  obtain ⟨trSlice, hgetTr, htrVal⟩ := get_range_from_ex frame bodyEnd (by omega)
                  rw [hgetTr]
                  simp only [bind_ok]
                  apply WP.spec_bind (zero_octets_spec trSlice)
                  intro zt hzt
                  subst hzt
                  have htrEq : absBytes trSlice = (absBytes frame).drop (8 + delimiter (absBytes frame)) := by
                    simp only [absBytes, htrVal, octets_drop, hbeVal, hdl]
                  have hztEq : (absBytes trSlice).all (fun b => b == 0) = zeroTrailer (absBytes frame) := by
                    rw [htrEq]; rfl
                  rw [hztEq]
                  by_cases htr0 : zeroTrailer (absBytes frame) = false
                  · simp only [htr0, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                    exact ⟨refusal_trailer n1 n2 n3 (fun h => h hm) n5 htr0,
                      fun _ htrTrue _ => False.elim htrTrue⟩
                  · have htr1 : zeroTrailer (absBytes frame) = true :=
                      Bool.eq_true_of_not_eq_false htr0
                    simp only [htr1, ↓reduceIte]
                    have key : absBytes body = bodyBytes (absBytes frame) ∧
                        body.length = bodyLength 8 s := by
                      have e1 : absBytes body = ((absBytes frame).drop 8).take dl.val := by
                        simp only [absBytes, hbv, octets_slice, h8u, hbeVal]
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
                    refine WP.spec_bind (scan_walk_spec fields body fields.length 0#usize 0#u64
                      (by simp) ?_ ?_ ?_) ?_
                    · rw [h0u, List.drop_zero]; exact hsz
                    · rw [h0u, h0v, List.drop_zero]; simpa using hn
                    · rw [h0u, h0v, List.drop_zero, key.2, ← hs]; simp
                    intro r hr
                    rw [h0u, h0v, List.drop_zero, List.drop_zero, Nat.add_zero, ← hs, key.1] at hr
                    have hrs := refusal_scan (s := s) n1 n2 n3 (fun h => h hm) n5 htr0
                    cases hsr : scanRefusal 8 s (bodyBytes (absBytes frame)) with
                    | none =>
                      rw [hsr] at hr hrs
                      obtain ⟨_, rfl⟩ := hr
                      obtain ⟨hzg, hsc⟩ := (scanRefusal_none 8 s (bodyBytes (absBytes frame))).mp hsr
                      simp only [WP.spec_ok, hsc, ↓reduceIte]
                      refine ⟨hrs, hcan, trivial, trivial, ⟨hwire, key.2, ?_, ?_⟩, key.1, ?_⟩
                      · show scan 8 s (absBytes body) = true
                        rw [key.1]; exact hsc
                      · show zeroGaps 8 s (absBytes body) = true
                        rw [key.1]; exact hzg
                      · unfold memberViews
                        show _ = some (extract 8 s.length s (absBytes body))
                        rw [key.1]
                    | some e =>
                      rw [hsr] at hr hrs
                      subst hr
                      simp only [WP.spec_ok]
                      refine ⟨hrs, fun _ _ hzg => ?_⟩
                      have hscFalse : scan 8 s (bodyBytes (absBytes frame)) = false := by
                        cases hsc : scan 8 s (bodyBytes (absBytes frame)) with
                        | false => rfl
                        | true =>
                          have hnone := (scanRefusal_none 8 s (bodyBytes (absBytes frame))).mpr ⟨hzg, hsc⟩
                          rw [hnone] at hsr
                          cases hsr
                      simp [hscFalse]
              · have hb : (len64.val % (4#u64 : U64).val == 0) = false := by
                  rw [hlenv, h4v, ← hab]; simpa using hm
                rw [hb]
                simp only [Bool.false_eq_true, ↓reduceIte]
                apply (WP.spec_ok _).mpr
                refine ⟨refusal_misaligned n1 n2 n3 hm, fun _ _ _ => ?_⟩
                rw [ite_eq_left hm]

end UpWireXcdr2Core

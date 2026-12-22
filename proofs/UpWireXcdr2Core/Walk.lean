-- SPDX-License-Identifier: Apache-2.0
import UpWireXcdr2Core.Common

/-!
# One iteration of the bounded member loops

`walk` and `write_members` are index loops over an abstract one-member step. These lemmas state
what one iteration does. The refinement proofs instantiate the step and count iterations down.
-/

open Aeneas Aeneas.Std Result

namespace UpWireXcdr2Core

theorem walk_unfold {S E : Type} (inst : walk.MemberStep S E) (m : S) (stop i : Usize) (c : U64) :
    walk.walk_loop inst m stop i c =
      (do let r ← walk.walk_loop.body inst m stop i c
          match r with
          | ControlFlow.cont (j, d) => walk.walk_loop inst m stop j d
          | ControlFlow.done x => ok x) := by
  rw [walk.walk_loop, loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨j, d⟩ | x <;> rfl

theorem write_unfold {W : Type} (inst : walk.MemberWrite W) (m : W) (stop i : Usize) (c : U64)
    (out : Slice U8) :
    walk.write_members_loop inst m stop out i c =
      (do let r ← walk.write_members_loop.body inst m stop out i c
          match r with
          | ControlFlow.cont (out', j, d) => walk.write_members_loop inst m stop out' j d
          | ControlFlow.done x => ok x) := by
  rw [walk.write_members_loop, loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨out', j, d⟩ | x <;> rfl

theorem walk_end {S E : Type} (inst : walk.MemberStep S E) (m : S) (stop i : Usize) (c : U64)
    (h : stop.val ≤ i.val) : walk.walk_loop inst m stop i c = ok (.Ok c) := by
  have hi : ¬ i < stop := by scalar_tac
  rw [walk_unfold]
  simp only [walk.walk_loop.body, hi, ↓reduceIte, bind_ok]

theorem walk_next {S E : Type} (inst : walk.MemberStep S E) (m : S) (stop i : Usize) (c : U64)
    (h : i.val < stop.val) :
    walk.walk_loop inst m stop i c =
      (do let r ← inst.step m i c
          match r with
          | .Ok d => walk.walk_loop inst m stop (core.num.Usize.wrapping_add i 1#usize) d
          | .Err e => ok (.Err e)) := by
  have hi : i < stop := by scalar_tac
  rw [walk_unfold]
  simp only [walk.walk_loop.body, hi, ↓reduceIte]
  refine (Aeneas.Std.bind_assoc _ _ _).trans ?_
  congr 1
  funext r
  cases r <;> simp only [lift, bind_ok]

theorem write_end {W : Type} (inst : walk.MemberWrite W) (m : W) (stop i : Usize) (c : U64)
    (out : Slice U8) (h : stop.val ≤ i.val) :
    walk.write_members_loop inst m stop out i c = ok out := by
  have hi : ¬ i < stop := by scalar_tac
  rw [write_unfold]
  simp only [walk.write_members_loop.body, hi, ↓reduceIte, bind_ok]

theorem write_next {W : Type} (inst : walk.MemberWrite W) (m : W) (stop i : Usize) (c : U64)
    (out : Slice U8) (h : i.val < stop.val) :
    walk.write_members_loop inst m stop out i c =
      (do let (d, out') ← inst.write m i c out
          walk.write_members_loop inst m stop out' (core.num.Usize.wrapping_add i 1#usize) d) := by
  have hi : i < stop := by scalar_tac
  rw [write_unfold]
  simp only [walk.write_members_loop.body, hi, ↓reduceIte]
  refine (Aeneas.Std.bind_assoc _ _ _).trans ?_
  congr 1
  funext r
  rcases r with ⟨d, out'⟩
  simp only [lift, bind_ok, uncurry_apply_pair]

end UpWireXcdr2Core

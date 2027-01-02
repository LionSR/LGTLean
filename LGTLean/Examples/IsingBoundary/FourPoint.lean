/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Walk
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Splitting the cost of a simultaneous switch

The sum of the two squared diagonals of four points in a Hilbert
space is bounded by the sum of their four squared sides. Here one
reindexes each term by a simultaneous switch of the two histories.
Consequently a common switch may be split into sub-switches without
a factor depending on their number.
-/

open Finset
open scoped InnerProductSpace

noncomputable section

namespace LGT.Ising.Boundary

variable {V E X : Type*} [DecidableEq V] [Fintype V]
  [SeminormedAddCommGroup X] [InnerProductSpace ℝ X]
local notation "𝕊" => V → ZMod 2

variable {src dst : E → V} {P : Finset V} {w : Finset E → (V → ZMod 2) → ℝ}
  {h : (V → ZMod 2) → ℝ} {f : (V → ZMod 2) → X}
  {D F : Finset E}

private theorem four_points (A B C D : X) :
    dist A D ^ 2 + dist B C ^ 2 ≤
      dist A B ^ 2 + dist C D ^ 2 + (dist A C ^ 2 + dist B D ^ 2) := by
  have hn := sq_nonneg ‖A - B - (C - D)‖
  simp only [dist_eq_norm, norm_sub_sq_real, inner_sub_left, inner_sub_right] at hn ⊢
  linarith only [hn]

/-- A mask realizable in both edge differences. -/
def Common (src dst : E → V) (P : Finset V) (D F : Finset E) (a : 𝕊) : Prop :=
  Supported P a ∧ CanSwitch src dst D a ∧ CanSwitch src dst F a

omit [Fintype V] in
theorem Common.add {c d : 𝕊} (hc : Common src dst P D F c) (hd : Common src dst P D F d) :
    Common src dst P D F (c + d) := ⟨hc.1.add hd.1, hc.2.1.add hd.2.1, hc.2.2.add hd.2.2⟩

omit [Fintype V] in
theorem Common.swap {c : 𝕊} (hc : Common src dst P D F c) :
    Common src dst P F D c := ⟨hc.1, hc.2.2, hc.2.1⟩

omit [InnerProductSpace ℝ X] in
private theorem reindex (hs : IsSwitchable src dst P w)
    {c : 𝕊} (hc : Common src dst P D F c) (a : 𝕊) :
    remaining w h f D F a a =
      ∑ u, w D u * w F u * cost f (u + c) (u + c + a) := by
  rw [remaining_self, ← Equiv.sum_comp (Equiv.addRight c)]
  simp only [Equiv.coe_addRight, hs hc.2.1 hc.1, hs hc.2.2 hc.1]

theorem IsSwitchable.split (hs : IsSwitchable src dst P w) (hw : ∀ D u, 0 ≤ w D u)
    {c d : 𝕊} (hc : Common src dst P D F c) (hd : Common src dst P D F d) :
    remaining w h f D F (c + d) (c + d) ≤
      remaining w h f D F c c + remaining w h f D F d d := by
  apply le_of_mul_le_mul_left _ (two_pos (α := ℝ))
  rw [two_mul, mul_add, two_mul, two_mul]
  conv_lhs => rhs; rw [reindex hs hc]
  conv_rhs => lhs; rhs; rw [reindex hs hd]
  conv_rhs => rhs; rhs; rw [reindex hs hc]
  simp only [remaining_self, ← sum_add_distrib]
  refine sum_le_sum fun u _ ↦ ?_
  rw [← mul_add, ← mul_add, ← mul_add, ← mul_add, ← add_assoc, ← add_assoc (u + c), cancel_pair,
    add_right_comm u d c]
  exact mul_le_mul_of_nonneg_left (four_points (f u) (f (u + c)) (f (u + d)) (f (u + c + d)))
    (mul_nonneg (hw _ _) (hw _ _))

end LGT.Ising.Boundary

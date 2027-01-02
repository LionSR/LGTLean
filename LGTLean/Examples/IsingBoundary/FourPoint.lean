/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Walk
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Splitting the cost of a switch that is allowed in two edge sets

Subsets of a finite set `V` are written as indicator functions `u : V → ZMod 2`, so that symmetric
difference is addition, and `pairCharge x y = δ_x + δ_y` is the pair `{x, y}` (empty if `x = y`).
For a graph with edges `e` from `src e` to `dst e`, the boundary `bdry D` of an edge set `D` is its
set of vertices of odd degree, and `CanSwitch src dst D a` means that some subset of `D` has
boundary `a`. Let `P ⊆ V` be a set of terminals. Nonnegative weights `w D u`, for edge sets `D` and
vertex sets `u`, are switchable (`IsSwitchable`) if `w D (u + a) = w D u` for all `a ⊆ P` with
`CanSwitch src dst D a`. In the application `w D u` is the total weight of the pairs of edge sets
with symmetric difference `D` whose first member has boundary `u`.

Let `D` and `F` be two edge sets, `f` a map from vertex sets to a real inner product space and
`cost f u v = ‖f u − f v‖²`. The quantity
`remaining w h f D F a a = ∑_u w D u * w F u * cost f u (u + a)` is the weighted cost of the jump by
`a`. If `c` and `d` are boundaries of subsets both of `D` and of `F`, then the cost of the jump by
`c + d` is at most the sum of the costs of the jumps by `c` and by `d`. There is no factor `2`, so a
jump may be split into any number of parts without loss.

The proof groups the configurations `u, u + c, u + d, u + c + d`, whose weights agree, and uses that
for four points of an inner product space the sum of the squares of the two diagonals is at most the
sum of the squares of the four sides.

## Main definitions

* `LGT.Ising.Boundary.Common`: sets of terminals that are boundaries in both `D` and `F`.

## Main results

* `LGT.Ising.Boundary.IsSwitchable.split`: subadditivity of the cost for such sets.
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

/-- The set `a` consists of terminals and is the boundary of a subset of `D` and also the boundary
of a subset of `F`. -/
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

/-- For nonnegative switchable weights and sets `c, d ⊆ P` that are boundaries of subsets of both
`D` and `F`, the cost of the jump by `c + d` is at most the sum of the costs of the jumps by `c` and
by `d`. The values of `f` lie in a real inner product space. -/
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

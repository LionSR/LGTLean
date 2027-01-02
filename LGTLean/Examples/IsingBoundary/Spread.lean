/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Histories
import LGTLean.Examples.IsingBoundary.CycleWalk

/-!
# The variance as a sum of step costs

Subsets of a finite set `V` are written as indicator functions `u : V → ZMod 2`, so that symmetric
difference is addition, and `pairCharge x y = δ_x + δ_y` is the pair `{x, y}` (empty if `x = y`).
For a function `h ≥ 0` of the subsets of `V` and a map `f` from subsets to a metric space, put
`mass h = ∑_u h(u)²`, `cost f u v = dist (f u) (f v) ^ 2` and
`spread h f = ∑_{u,v} h(u)² h(v)² cost f u v`, which is `2 (mass h)²` times the variance of `f`
under the probability proportional to `h²`. The energy of the moves by a pair is `edgeEnergy h f x y
= ∑_u min (h(u)²) (h(u + δ_x + δ_y)²) cost f u (u + δ_x + δ_y)`. `Histories src dst P w h` expresses
that `h ≥ 0` is a moment function with an expansion over edge sets:
`∑_{bdry D = a} w D u = h u * h (u + a)` with switchable weights `w ≥ 0`, and `h u * h (u + a) ≠ 0`
only if `a ⊆ P`. `collect g` is the sum of `g D F` over all pairs of edge sets with
`bdry D = bdry F`.

Writing `v = u + a` in the definition of the spread and expanding `h(u)² h(u + a)²` in two
independent copies gives a sum over pairs of edge sets with the same boundary `a`. For each such
pair the jump by `a` costs at most twice the costs of pair moves in either copy
(`IsSwitchable.compare_walk`). By symmetry in the two copies this gives
`spread h f ≤ 4 ∑_{x,p,y ∈ P} collect (charge x p y)`, where `charge w h f D F x p y` is the cost of
a step in which one copy moves by `{x, y}` while the other one differs from it by `{x, p}`. Here `f`
takes values in a real inner product space.

## Main results

* `LGT.Ising.Boundary.Histories.walk`: the bound above.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

variable {V E X : Type*} [DecidableEq V] [Fintype V] [Fintype E] [PseudoMetricSpace X]
local notation "𝕊" => V → ZMod 2

variable {src dst : E → V} {P : Finset V} {w : Finset E → (V → ZMod 2) → ℝ}
  {h : (V → ZMod 2) → ℝ}

/-- The spread as a sum over jumps: `∑_a ∑_u h(u)² h(u + a)² cost f u (u + a)`. -/
theorem spread_eq (h : 𝕊 → ℝ) (f : 𝕊 → X) :
    spread h f = ∑ a, ∑ u, h u ^ 2 * h (u + a) ^ 2 * cost f u (u + a) := by
  rw [spread, sum_comm (f := fun a u ↦ h u ^ 2 * h (u + a) ^ 2 * cost f u (u + a))]
  exact sum_congr rfl fun u _ ↦
    (Equiv.sum_comp (Equiv.addLeft u) (fun v ↦ h u ^ 2 * h v ^ 2 * cost f u v)).symm

/-- For a fixed jump `a`, the product `h(u)² h(u + a)²` is the sum of `w D u * w F u` over the pairs
of edge sets `D, F` with boundary `a`. -/
theorem Histories.spread_at (H : Histories src dst P w h) (f : 𝕊 → X) (a : 𝕊) :
    (∑ u, h u ^ 2 * h (u + a) ^ 2 * cost f u (u + a)) =
      ∑ D ∈ layer src dst a, ∑ F ∈ layer src dst a, ∑ u,
        w D u * w F u * cost f u (u + a) := by
  conv_rhs =>
    enter [2, D]
    rw [sum_comm]
  rw [sum_comm (s := layer src dst a)]
  refine sum_congr rfl fun u _ ↦ ?_
  simp only [← sum_mul]
  rw [H.joint, ← sq, mul_pow]

private theorem layer_step {Y : Type*} [SeminormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (H : Histories src dst P w h) (f : 𝕊 → Y) (a : 𝕊) :
    (∑ u, h u ^ 2 * h (u + a) ^ 2 * cost f u (u + a)) ≤
      4 *
        ∑ D ∈ layer src dst a, ∑ F ∈ layer src dst a,
          ∑ x ∈ P, fromVertex P w h f D F x := by
  by_cases ha : Supported P a
  · rw [H.spread_at f a]
    have hi (D F : Finset E) (hd : D ∈ layer src dst a) (hf : F ∈ layer src dst a) :=
      H.switch.compare_walk (h := h) (f := f) H.nonneg ha (mem_filter.mp hd).2 (mem_filter.mp hf).2
    have hc := sum_le_sum (s := layer src dst a) fun D hd ↦ sum_le_sum
      (s := layer src dst a) fun F hf ↦ hi D F hd hf
    simp only [← mul_sum, sum_add_distrib] at hc
    let B (D F : Finset E) := ∑ x ∈ P, fromVertex P w h f D F x
    have he : (∑ D ∈ layer src dst a, ∑ F ∈ layer src dst a, B F D) =
        ∑ D ∈ layer src dst a, ∑ F ∈ layer src dst a, B D F := sum_comm
    unfold B at he
    rw [he] at hc
    linarith only [hc]
  have ht (u : 𝕊) : h u * h (u + a) = 0 := by
    by_contra ht
    exact ha (H.support a u ht)
  simp only [← mul_pow, ht, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, sum_const_zero]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
    sum_nonneg fun _ _ ↦ fromVertex_nonneg H.nonneg _ _ _)

/-- The unnormalized variance of `f` is at most four times the sum, over `x, p, y ∈ P` and over the
pairs of edge sets with equal boundaries, of the costs of the steps of the walk. The number of
terminals does not enter. -/
theorem Histories.walk {Y : Type*} [SeminormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (H : Histories src dst P w h) (f : 𝕊 → Y) :
    spread h f ≤ 4 *
      ∑ x ∈ P, ∑ p ∈ P, ∑ y ∈ P, collect src dst (fun D F ↦ charge w h f D F x p y) := by
  rw [spread_eq]
  have hc := sum_le_sum (s := univ) (fun a _ ↦ layer_step H f a)
  rw [← mul_sum] at hc
  change _ ≤ 4 *
    collect src dst (fun D F ↦ ∑ x ∈ P, fromVertex P w h f D F x) at hc
  simp only [fromVertex, collect_sum] at hc
  exact hc

end LGT.Ising.Boundary

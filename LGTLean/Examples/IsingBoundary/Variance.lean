/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Limits
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The Poincaré inequality as a bound on a variance

Subsets of a finite set `V` are written as indicator functions `u : V → ZMod 2`, so that symmetric
difference is addition, and `pairCharge x y = δ_x + δ_y` is the pair `{x, y}` (empty if `x = y`).
For a function `h ≥ 0` of the subsets of `V` and a map `f` from subsets to a metric space, put
`mass h = ∑_u h(u)²`, `cost f u v = dist (f u) (f v) ^ 2` and
`spread h f = ∑_{u,v} h(u)² h(v)² cost f u v`, which is `2 (mass h)²` times the variance of `f`
under the probability proportional to `h²`. The energy of the moves by a pair is `edgeEnergy h f x y
= ∑_u min (h(u)²) (h(u + δ_x + δ_y)²) cost f u (u + δ_x + δ_y)`. `HasComparison h f` is the
inequality `spread h f ≤ 4 ∑_{x,y} pairLoad x y * edgeEnergy h f x y`, where
`pairLoad x y = ∑_p (c_{xp} + c_{yp} + max (c_{xp}, c_{yp}))` and
`c_{xy} = ∑_u h(u) h(u + δ_x + δ_y)` (`overlap`).

For a finite probability `p` and a function `f` with values in a real inner product space,
`∑_i p_i ‖f_i − ∑_j p_j f_j‖² = (1/2) ∑_{i,j} p_i p_j ‖f_i − f_j‖²`. With this identity the
comparison inequality becomes a bound on the variance of `f` under `law h`, the probability
proportional to `h²`.

## Main results

* `LGT.Ising.Boundary.variance_eq_half`: the identity.
* `LGT.Ising.Boundary.HasComparison.variance`: the variance of `f` under `π = law h` is at most `6
  |J| ∑_{x,y} ∑_u min (π(u), π(u + δ_x + δ_y)) ‖f(u) − f(u + δ_x + δ_y)‖²`.
-/

open Finset
open scoped InnerProductSpace

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {X J : Type*} [SeminormedAddCommGroup X] [InnerProductSpace ℝ X] [Fintype J]

/-- For real weights `p` with sum one, the variance of a function with values in a real inner
product space is half the weighted sum of the squared distances of its values. -/
theorem variance_eq_half (p : J → ℝ) (hp : ∑ i, p i = 1) (f : J → X) :
    (∑ i, p i * ‖f i - ∑ j, p j • f j‖ ^ 2) =
      (∑ i, ∑ j, p i * p j * dist (f i) (f j) ^ 2) / 2 := by
  let c := ∑ j, p j • f j
  let g (i : J) := f i - c
  have hc : ∑ i, p i • g i = 0 := by
    simp only [g, smul_sub, sum_sub_distrib, ← sum_smul, hp, one_smul, c, sub_self]
  have he (i : J) : (∑ j, p i * p j * dist (f i) (f j) ^ 2) =
      p i * ‖g i‖ ^ 2 + p i * ∑ j, p j * ‖g j‖ ^ 2 := by
    have hz : ∑ j, p j * ⟪g i, g j⟫_ℝ = 0 := by
      simp only [← real_inner_smul_right, ← inner_sum, hc, inner_zero_right]
    calc
      _ = ∑ j, (p i * ‖g i‖ ^ 2 * p j - 2 * p i * (p j * ⟪g i, g j⟫_ℝ)
          + p i * (p j * ‖g j‖ ^ 2)) := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [dist_eq_norm, show f i - f j = g i - g j by unfold g; abel, norm_sub_sq_real]
        ring
      _ = _ := by simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hp, hz, mul_one,
          mul_zero, sub_zero]
  change ∑ i, p i * ‖g i‖ ^ 2 = _
  simp only [he, sum_add_distrib, ← sum_mul, hp, one_mul]
  ring

variable [DecidableEq J] {h : (J → ZMod 2) → ℝ} {f : (J → ZMod 2) → X}

/-- If `HasComparison h f` holds and `mass h > 0`, then the variance of `f` under the probability
`π = law h` is at most `6 |J|` times the sum over the ordered pairs `x, y` of the energies
`∑_u min (π(u), π(u + δ_x + δ_y)) ‖f(u) − f(u + δ_x + δ_y)‖²`. -/
theorem HasComparison.variance (hc : HasComparison h f) (hm : 0 < mass h) :
    (∑ u, law h u * ‖f u - ∑ v, law h v • f v‖ ^ 2) ≤ 6 * (Fintype.card J : ℝ) *
      ∑ x, ∑ y, ∑ u, min (law h u) (law h (u + pairCharge x y)) *
        ‖f u - f (u + pairCharge x y)‖ ^ 2 := by
  rw [variance_eq_half _ (sum_law hm)]
  simpa only [dist_eq_norm] using hc.normalized hm

end LGT.Ising.Boundary

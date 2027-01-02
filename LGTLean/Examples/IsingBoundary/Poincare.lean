/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Congestion

/-!
# A Poincaré inequality for squared moments

Subsets of a finite set `V` are written as indicator functions `u : V → ZMod 2`, so that symmetric
difference is addition, and `pairCharge x y = δ_x + δ_y` is the pair `{x, y}` (empty if `x = y`).
For a function `h ≥ 0` of the subsets of `V` and a map `f` from subsets to a metric space, put
`mass h = ∑_u h(u)²`, `cost f u v = dist (f u) (f v) ^ 2` and
`spread h f = ∑_{u,v} h(u)² h(v)² cost f u v`, which is `2 (mass h)²` times the variance of `f`
under the probability proportional to `h²`. The energy of the moves by a pair is
`edgeEnergy h f x y = ∑_u min (h(u)²) (h(u + δ_x + δ_y)²) cost f u (u + δ_x + δ_y)`.
`Histories src dst P w h` expresses that `h ≥ 0` is a moment function with an expansion over edge
sets: `∑_{bdry D = a} w D u = h u * h (u + a)` with switchable weights `w ≥ 0`, and
`h u * h (u + a) ≠ 0` only if `a ⊆ P`.

For a moment function `h` with such an expansion and `f` with values in a real inner product space,
`spread h f ≤ 12 #P mass h ∑_{x,y ∈ P} edgeEnergy h f x y`. For the probability
`π(u) = h(u)² / mass h` this is a Poincaré inequality for the random walk that adds pairs of
terminals: the variance of `f` is at most `6 #P ∑_{x,y ∈ P} ∑_u min (π(u), π(u + δ_x + δ_y)) ‖f(u) −
f(u + δ_x + δ_y)‖²`. No lower bound on correlations is assumed. If the row sums of the overlaps
`∑_u h(u) h(u + δ_x + δ_y)` are at most `k mass h`, then `12 #P` may be replaced by `16 k`.

## Main definitions

* `LGT.Ising.Boundary.pairEnergy`: the sum of the energies over all pairs of terminals.
* `LGT.Ising.Boundary.law`: the probability proportional to `h²`.

## Main results

* `LGT.Ising.Boundary.Histories.poincare`: the unnormalized inequality.
* `LGT.Ising.Boundary.poincare_normalized`: its normalized form.
* `LGT.Ising.Boundary.weightedPairs_susceptibility`: the variant with the constant `k`.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {V E X : Type*} [DecidableEq V] [Fintype V] [Fintype E] [PseudoMetricSpace X]
local notation "𝕊" => V → ZMod 2

variable {src dst : E → V} {P : Finset V} {w : Finset E → (V → ZMod 2) → ℝ}
  {h : (V → ZMod 2) → ℝ}

/-- The sum of the energies `edgeEnergy h f x y` over all ordered pairs of terminals. -/
def pairEnergy (P : Finset V) (h : 𝕊 → ℝ) (f : 𝕊 → X) :=
  ∑ x ∈ P, ∑ y ∈ P, edgeEnergy h f x y

/-- If all loads of pairs in `P` are at most `C`, then the weighted sum of the pair energies is at
most `C * pairEnergy P h f`. -/
theorem weightedPairs_le {C : ℝ} (f : 𝕊 → X)
    (hc : ∀ x ∈ P, ∀ y ∈ P, pairLoad P h x y ≤ C) :
    weightedPairs P h f ≤ C * pairEnergy P h f := by
  simp only [weightedPairs, pairEnergy, mul_sum]
  exact sum_le_sum fun x hx ↦ sum_le_sum fun y hy ↦
    mul_le_mul_of_nonneg_right (hc x hx y hy) (edgeEnergy_nonneg _ _ _)

/-- The bound `spread h f ≤ 4 * weightedPairs P h f` implies
`spread h f ≤ 12 * #P * mass h * pairEnergy P h f`. -/
theorem weightedPairs_size {f : 𝕊 → X}
    (hc : spread h f ≤ 4 * weightedPairs P h f) :
    spread h f ≤ 12 * (#P : ℝ) * mass h * pairEnergy P h f := by
  have he := weightedPairs_le (h := h) (P := P) f (fun x _ y _ ↦ pairLoad_size x y)
  linarith only [hc, he]

/-- Let `h ≥ 0` and `∑_{p ∈ P} overlap h x p ≤ k * mass h` for all `x ∈ P`. Then
`spread h f ≤ 4 * weightedPairs P h f` implies `spread h f ≤ 16 * k * mass h * pairEnergy P h f`. -/
theorem weightedPairs_susceptibility {f : 𝕊 → X}
    (hc : spread h f ≤ 4 * weightedPairs P h f) (hp : ∀ u, 0 ≤ h u) {k : ℝ}
    (hk : ∀ x ∈ P, (∑ p ∈ P, overlap h x p) ≤ k * mass h) :
    spread h f ≤ 16 * k * mass h * pairEnergy P h f := by
  have he := weightedPairs_le f (fun _ hx _ hy ↦ pairLoad_susceptibility hp hk hx hy)
  linarith only [hc, he]

/-- **Poincaré inequality, unnormalized.** The spread of `f` is at most `12 #P` times `∑_u h(u)²`
times the total energy of the pair moves. The function `h` may have zeros. -/
theorem Histories.poincare {Y : Type*} [SeminormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (H : Histories src dst P w h) (f : 𝕊 → Y) :
    spread h f ≤ 12 * (#P : ℝ) * mass h * pairEnergy P h f := by
  exact weightedPairs_size (H.weighted f)

/-- The probability `h(u)² / ∑_v h(v)²` proportional to the square of `h`. -/
def law (h : 𝕊 → ℝ) (u : 𝕊) := h u ^ 2 / mass h

theorem law_nonneg (u : 𝕊) : 0 ≤ law h u :=
  div_nonneg (sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem sum_law (hm : 0 < mass h) : ∑ u, law h u = 1 := by
  unfold law
  rw [← sum_div]
  exact div_self hm.ne'

/-- **Poincaré inequality, normalized.** If `spread h f ≤ 12 * #P * mass h * pairEnergy P h f` and
`mass h > 0`, then for the probability `π = law h` the quantity
`(1/2) ∑_{u,v} π(u) π(v) dist(f u, f v)²` is at most `6 #P ∑_{x,y ∈ P} ∑_u min (π(u), π(u + δ_x +
δ_y)) dist(f u, f(u + δ_x + δ_y))²`. -/
theorem poincare_normalized {f : 𝕊 → X}
    (hc : spread h f ≤ 12 * (#P : ℝ) * mass h * pairEnergy P h f)
    (hm : 0 < mass h) :
    (∑ u, ∑ v, law h u * law h v * dist (f u) (f v) ^ 2) / 2 ≤ 6 * (#P : ℝ) *
      ∑ x ∈ P, ∑ y ∈ P, ∑ u,
        min (law h u) (law h (u + pairCharge x y)) * dist (f u) (f (u + pairCharge x y)) ^ 2 := by
  simp only [law, div_mul_div_comm, min_div_div_right hm.le]
  simp only [div_mul_eq_mul_div, ← sum_div]
  change spread h f / (mass h * mass h) / 2 ≤
    6 * (#P : ℝ) * (pairEnergy P h f / mass h)
  field_simp
  linarith only [hc]

end LGT.Ising.Boundary

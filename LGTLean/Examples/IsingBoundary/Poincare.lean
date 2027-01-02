/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Congestion

/-!
# Poincaré comparison on terminal sets

The conductance of a pair move is the smaller weight at its endpoints.
Averaging over the possible third terminal costs the number of sites
in P. The average over first vertices pays for the length. There is
no lower bound on pair correlations in this comparison.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {V E X : Type*} [DecidableEq V] [Fintype V] [Fintype E] [PseudoMetricSpace X]
local notation "𝕊" => V → ZMod 2

variable {src dst : E → V} {P : Finset V} {w : Finset E → (V → ZMod 2) → ℝ}
  {h : (V → ZMod 2) → ℝ}

/-- The sum over all ordered pairs of terminals. -/
def pairEnergy (P : Finset V) (h : 𝕊 → ℝ) (f : 𝕊 → X) :=
  ∑ x ∈ P, ∑ y ∈ P, edgeEnergy h f x y

theorem weightedPairs_le {C : ℝ} (f : 𝕊 → X)
    (hc : ∀ x ∈ P, ∀ y ∈ P, pairLoad P h x y ≤ C) :
    weightedPairs P h f ≤ C * pairEnergy P h f := by
  simp only [weightedPairs, pairEnergy, mul_sum]
  exact sum_le_sum fun x hx ↦ sum_le_sum fun y hy ↦
    mul_le_mul_of_nonneg_right (hc x hx y hy) (edgeEnergy_nonneg _ _ _)

theorem weightedPairs_size {f : 𝕊 → X}
    (hc : spread h f ≤ 4 * weightedPairs P h f) :
    spread h f ≤ 12 * (#P : ℝ) * mass h * pairEnergy P h f := by
  have he := weightedPairs_le (h := h) (P := P) f (fun x _ y _ ↦ pairLoad_size x y)
  linarith only [hc, he]

theorem weightedPairs_susceptibility {f : 𝕊 → X}
    (hc : spread h f ≤ 4 * weightedPairs P h f) (hp : ∀ u, 0 ≤ h u) {k : ℝ}
    (hk : ∀ x ∈ P, (∑ p ∈ P, overlap h x p) ≤ k * mass h) :
    spread h f ≤ 16 * k * mass h * pairEnergy P h f := by
  have he := weightedPairs_le f (fun _ hx _ hy ↦ pairLoad_susceptibility hp hk hx hy)
  linarith only [hc, he]

/-- **Endpoint comparison.** The unnormalized pair variance is bounded
by 12 times the number of terminals times one partition
function times the total pair energy. This form allows zero weights. -/
theorem Histories.poincare {Y : Type*} [SeminormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (H : Histories src dst P w h) (f : 𝕊 → Y) :
    spread h f ≤ 12 * (#P : ℝ) * mass h * pairEnergy P h f := by
  exact weightedPairs_size (H.weighted f)

/-- Probability proportional to the squared spin moments. -/
def law (h : 𝕊 → ℝ) (u : 𝕊) := h u ^ 2 / mass h

theorem law_nonneg (u : 𝕊) : 0 ≤ law h u :=
  div_nonneg (sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem sum_law (hm : 0 < mass h) : ∑ u, law h u = 1 := by
  unfold law
  rw [← sum_div]
  exact div_self hm.ne'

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

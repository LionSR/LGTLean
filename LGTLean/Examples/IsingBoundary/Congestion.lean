/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.ChargeBound
import LGTLean.Examples.IsingBoundary.Spread

/-!
# Summing the three types of moves

For a fixed pair of terminals the weight depends on the equal-time
susceptibilities at its two ends. A direct bound by the size of the
terminal set recovers the comparison without susceptibility data.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

variable {V E X : Type*} [DecidableEq V] [Fintype V] [Fintype E] [PseudoMetricSpace X]
local notation "𝕊" => V → ZMod 2

variable {src dst : E → V} {P : Finset V} {w : Finset E → (V → ZMod 2) → ℝ}
  {h : (V → ZMod 2) → ℝ}

/-- The sum over the third, unobserved, terminal. -/
def pairLoad (P : Finset V) (h : 𝕊 → ℝ) (x y : V) :=
  ∑ p ∈ P, (overlap h x p + overlap h y p + max (overlap h x p) (overlap h y p))

/-- The energy for pair moves weighted by their respective bounds. -/
def weightedPairs (P : Finset V) (h : 𝕊 → ℝ) (f : 𝕊 → X) :=
  ∑ x ∈ P, ∑ y ∈ P, pairLoad P h x y * edgeEnergy h f x y

theorem pairLoad_size (x y : V) : pairLoad P h x y ≤ 3 * (#P : ℝ) * mass h := by
  calc
    _ ≤ ∑ _p ∈ P, (mass h + mass h + mass h) := sum_le_sum fun p _ ↦
      add_le_add (add_le_add (overlap_le _ _ _) (overlap_le _ _ _))
        (max_le (overlap_le _ _ _) (overlap_le _ _ _))
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem pairLoad_susceptibility (hp : ∀ u, 0 ≤ h u) {k : ℝ}
    (hk : ∀ x ∈ P, (∑ p ∈ P, overlap h x p) ≤ k * mass h)
    {x y : V} (hx : x ∈ P) (hy : y ∈ P) : pairLoad P h x y ≤ 4 * k * mass h := by
  calc
    _ ≤ ∑ p ∈ P, 2 * (overlap h x p + overlap h y p) := by
      refine sum_le_sum fun p _ ↦ ?_
      rw [two_mul]
      exact add_le_add le_rfl (max_le (le_add_of_nonneg_right (overlap_nonneg hp _ _))
        (le_add_of_nonneg_left (overlap_nonneg hp _ _)))
    _ ≤ _ := by rw [← mul_sum, sum_add_distrib]; linarith only [hk x hx, hk y hy]

private theorem count_three (P : Finset V) (g : V → V → ℝ) :
    (∑ x ∈ P, ∑ p ∈ P, ∑ y ∈ P,
      (overlap h y p * g x p + max (overlap h x p) (overlap h y p) * g x y +
        overlap h x p * g p y)) =
      ∑ x ∈ P, ∑ y ∈ P, pairLoad P h x y * g x y := by
  simp only [pairLoad, sum_mul, add_mul, sum_add_distrib]
  have h₁ : (∑ x ∈ P, ∑ p ∈ P, ∑ y ∈ P, overlap h y p * g x p) =
      ∑ x ∈ P, ∑ y ∈ P, ∑ p ∈ P, overlap h y p * g x y := by
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun p _ ↦ ?_
    rw [overlap_comm h p y]
  have h₂ : (∑ x ∈ P, ∑ p ∈ P, ∑ y ∈ P, overlap h x p * g p y) =
      ∑ x ∈ P, ∑ y ∈ P, ∑ p ∈ P, overlap h x p * g x y := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ sum_congr rfl fun p _ ↦ ?_
    rw [overlap_comm h p x]
  have h₃ : (∑ x ∈ P, ∑ p ∈ P, ∑ y ∈ P, max (overlap h x p) (overlap h y p) * g x y) =
      ∑ x ∈ P, ∑ y ∈ P, ∑ p ∈ P, max (overlap h x p) (overlap h y p) * g x y :=
    sum_congr rfl fun _ _ ↦ sum_comm
  rw [h₁, h₂, h₃]
  ring

theorem Histories.weighted {Y : Type*} [SeminormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (H : Histories src dst P w h) (f : 𝕊 → Y) : spread h f ≤ 4 * weightedPairs P h f := by
  refine (H.walk f).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [weightedPairs, ← count_three]
  exact sum_le_sum fun x _ ↦ sum_le_sum fun p _ ↦ sum_le_sum fun y _ ↦ H.charge_bound f x p y

end LGT.Ising.Boundary

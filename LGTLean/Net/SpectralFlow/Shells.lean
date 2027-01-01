/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Geometry

/-!
# Summing interactions at all scales

Use separate rates for the diameter of each support and the sum over all radii.
The weight `exp(a d^α)` pays for propagation, while a fixed decay `exp(-2 b r^β)`
pays for the polynomial number of centres and the volume of each support. The
resulting bound is uniform in `a ≤ b`, `α ∈ (0,1]`, and the number of sites.

This belongs with the weighted propagation estimate in QICLean once local nets move there.
-/

open Finset

noncomputable section

namespace ManyBody.SpectralFlow

variable {D P a α b β : ℝ} {m : ℕ}

/-- A summable bound for the strength of all shells taken together. -/
def totalStrength (D : ℝ) (m : ℕ) (P b β : ℝ) : ℝ :=
  (D * 2 ^ m) ^ 2 * P * Real.exp (2 * b) *
    ∑' r : ℕ, (1 + (r : ℝ)) ^ (m * 2) * Real.exp (-(2 * b) * (r : ℝ) ^ β)

/-- The product bound for one shell before inserting the weighted norm. -/
def shellBound (a α b β : ℝ) (r : ℕ) : ℝ :=
  Real.exp (-(2 * a * (r : ℝ) ^ α) - 2 * b * (r : ℝ) ^ β)

private theorem diameter_le (hα : 0 ≤ α) (hα' : α ≤ 1) (r : ℕ) :
    (2 * ((r + 1 : ℕ) : ℝ)) ^ α ≤ 2 * (r : ℝ) ^ α + 2 := by
  rw [two_mul, Nat.cast_add, Nat.cast_one]
  have h := Real.rpow_add_le_add_rpow (Nat.cast_nonneg r) zero_le_one hα hα'
  rw [Real.one_rpow] at h
  refine (Real.rpow_add_le_add_rpow (by positivity) (by positivity) hα hα').trans ?_
  linarith

private theorem strength_le (hD : 0 ≤ D) (hP : 0 ≤ P) (ha : 0 < a) (hα : 0 < α)
    (hα' : α ≤ 1) (hab : a ≤ b) (m r : ℕ) :
    strength D m (P * shellBound a α b β r) a α (r + 1) ≤
      (D * 2 ^ m) ^ 2 * P * Real.exp (2 * b) *
        ((1 + (r : ℝ)) ^ (m * 2) * Real.exp (-(2 * b) * (r : ℝ) ^ β)) := by
  have h1 : volumeBound D m (r + 1) ≤ D * 2 ^ m * (1 + (r : ℝ)) ^ m := by
    rw [volumeBound, mul_assoc, ← mul_pow, Nat.cast_add, Nat.cast_one]
    gcongr
    linarith [(Nat.cast_nonneg (α := ℝ) r)]
  have h2 := pow_le_pow_left₀ (volumeBound_nonneg hD m (r + 1)) h1 2
  have h3 : shellBound a α b β r *
      Real.exp (a * (2 * ((r + 1 : ℕ) : ℝ)) ^ α) ≤
      Real.exp (2 * b) * Real.exp (-(2 * b) * (r : ℝ) ^ β) := by
    rw [shellBound, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left (diameter_le hα.le hα' r) ha.le]
  refine (le_of_eq ?_).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_right h2 hP) h3 (by unfold shellBound; positivity)
    (by positivity)).trans_eq ?_)
  · unfold strength
    ring
  · rw [pow_mul]
    ring

theorem sum_strength_le (hD : 0 ≤ D) (hP : 0 ≤ P) (ha : 0 < a) (hα : 0 < α)
    (hα' : α ≤ 1) (hab : a ≤ b) (hβ : 0 < β) (m N : ℕ) :
    (∑ r ∈ range N, strength D m (P * shellBound a α b β r) a α (r + 1)) ≤
      totalStrength D m P b β := by
  refine (sum_le_sum fun r _ ↦ strength_le hD hP ha hα hα' hab m r).trans ?_
  rw [← mul_sum, totalStrength]
  exact mul_le_mul_of_nonneg_left
    ((Real.summable_nat_pow_mul_exp_neg_mul_rpow (m * 2)
      (mul_pos two_pos (ha.trans_le hab)) hβ).sum_le_tsum _
      (fun _ _ ↦ by positivity)) (by positivity)

variable {V A : Type*} [Fintype V] [DecidableEq V] [CStarAlgebra A] {g : Geometry V D m}
  {ρ : V → ℕ}

/-- **Bounded strength for the full family of shells**, including all centres and radii. -/
theorem Geometry.IsDistance.hasStrength_shells (h : g.IsDistance ρ)
    (hD : 0 ≤ D) (hP : 0 ≤ P) (ha : 0 < a) (hα : 0 < α) (hα' : α ≤ 1)
    (hab : a ≤ b) (hβ : 0 < β) (N : ℕ) {T : ℕ → V → A}
    (hT : ∀ r x, ‖T r x‖ ≤ P * shellBound a α b β r) :
    HasStrength (weight ρ a α) (totalStrength D m P b β)
      (fun i : Fin N × V ↦ g.ball i.2 (i.1.val + 1)) (fun i ↦ T i.1.val i.2) := by
  intro x
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (sum_strength_le hD hP ha hα hα' hab hβ m N) (weight_nonneg ..))
  rw [sum_filter, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range, sum_mul]
  refine sum_le_sum fun r _ ↦ ?_
  rw [← sum_filter]
  exact h.hasStrength hD ha.le hα.le hα' (mul_nonneg hP (Real.exp_pos _).le)
    (r.val + 1) (hT r.val) x

end ManyBody.SpectralFlow

end

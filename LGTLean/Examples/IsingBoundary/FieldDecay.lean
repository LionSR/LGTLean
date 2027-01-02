/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SeamBox
import LGTLean.Examples.IsingMixing

/-!
# Summing an exponential decay over a space-time torus

On the torus `(ℤ/L)² × ℤ/N` with time step `1/(m+1)`, a correlation that decays exponentially in
physical distance is bounded by `2 exp (−κ (d₀/(m+1) + d₁ + d₂))`, where `d₀` is the distance in
time and `d₁`, `d₂` are the distances of the two spatial coordinates on their cycles (`torusDist`).
The sum of this bound over all points is at most `2 (2 (1+κ)/κ)³ (m+1)`, for all `L` and `N`.

## Main results

* `LGT.Ising.Boundary.row_decay`: the bound on the sum.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement

variable {L N : ℕ} [NeZero L] [NeZero N] {κ : ℝ}

private theorem geometric (hκ : 0 < κ) (u : ZMod L) (m : ℕ) :
    ∑ z, Real.exp (-(κ / (m + 1))) ^ torusDist u z ≤ (2 * (1 + κ) / κ) * (m + 1) := by
  let t := κ / (m + 1)
  have ht : 0 < t := by unfold t; positivity
  have he : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine (sum_pow_torusDist_le u (Real.exp_pos _).le he).trans ?_
  have h : Real.exp (-t) ≤ 1 / (t + 1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp t)
  refine (div_le_div_of_nonneg_left (by positivity) ?_ (sub_le_sub_left h 1)).trans ?_
  · rw [sub_pos, div_lt_one (by positivity)]
    linarith
  have h₁ : 1 - 1 / (t + 1) = t / (t + 1) := by field_simp; ring
  rw [h₁]
  unfold t
  field_simp
  linarith only [mul_nonneg hκ.le (Nat.cast_nonneg m)]

/-- For `κ > 0` and every point `x` of the torus `(ℤ/L)² × ℤ/N`, the sum over `z` of
`2 exp (−κ (d₀/(m+1) + d₁ + d₂))`, with `d₀` the distance of `x` and `z` in time and `d₁`, `d₂`
their distances in the spatial coordinates, is at most `2 (2 (1+κ)/κ)³ (m+1)`. -/
theorem row_decay (hκ : 0 < κ) (x : Box (sides L N)) (m : ℕ) :
    (∑ z : Box (sides L N), 2 * Real.exp (-(κ * (torusDist (x none) (z none) / (m + 1) +
        ∑ μ : Fin 2, (torusDist (x (some μ)) (z (some μ)) : ℝ))))) ≤
      2 * (2 * (1 + κ) / κ) ^ 3 * (m + 1) := by
  let s : Option (Fin 2) → ℕ := fun i ↦ if i = none then m else 0
  let f (i) (v : ZMod (sides L N i)) : ℝ :=
    Real.exp (-(κ / (s i + 1))) ^ torusDist (x i) v
  have he (z : Box (sides L N)) : Real.exp (-(κ * (torusDist (x none) (z none) / (m + 1) +
        ∑ μ : Fin 2, (torusDist (x (some μ)) (z (some μ)) : ℝ)))) = ∏ i, f i (z i) := by
    unfold f
    rw [Fintype.prod_option, Fin.prod_univ_two, Fin.sum_univ_two]
    simp only [s, ite_true, reduceCtorEq, ite_false, Nat.cast_zero, zero_add, div_one,
      ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    ring
  simp only [he, ← mul_sum, sum_prod_box f]
  refine (mul_le_mul_of_nonneg_left (prod_le_prod₀
    (f := fun i ↦ ∑ z, f i z) (fun _ _ ↦ sum_nonneg fun _ _ ↦
    pow_nonneg (Real.exp_pos _).le _) (fun i _ ↦ geometric hκ (x i) (s i))) zero_le_two).trans
      (le_of_eq ?_)
  rw [Fintype.prod_option, Fin.prod_univ_two]
  simp only [s, ite_true, reduceCtorEq, ite_false, Nat.cast_zero]
  ring

end LGT.Ising.Boundary

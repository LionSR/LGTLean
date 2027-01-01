/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Green

/-!
# Uniform susceptibility of integer heights in three dimensions

The energy is `β` times the sum over nearest-neighbour bonds of squared
differences of the heights, with zero exterior heights on all six faces.
The box may have arbitrary side lengths. For every fixed `β > 0` the
variance of each linear combination is bounded by an explicit multiple
of the squared Euclidean norm of its coefficients, independently of
the side lengths. The proof uses the matrix version of the variance
identity in arXiv:2012.01400v3, (5.11), and two sizes of translations
of the dual charges.

This is a statement on the Euclidean lattice. A bound for the
continuous-time Hamiltonian would require control of the time mesh.
-/

open Matrix Finset
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian.Box

variable {l m n : ℕ}

/-- An explicit bound. No side length occurs. -/
def boundAt (β : ℝ) : ℝ :=
  16384 * (2 * π) ^ 3 * Real.exp (8 * π * (128 / (β / π))) * (128 / (β / π)) ^ 5

/-- Boltzmann weight of a height configuration on a three-dimensional box. -/
def weight (β : ℝ) (x : Sites l m n → ℤ) : ℝ :=
  Real.exp (-β * energy (embed x) (embed x))

theorem weight_eq (β : ℝ) :
    (weight β : (Sites l m n → ℤ) → ℝ) = wt (precision (β / π) l m n) := by
  ext x
  rw [weight, wt, precision_apply]
  congr 1
  field_simp [Real.pi_ne_zero]

theorem summable_weight {β : ℝ} (hβ : 0 < β) (l m n : ℕ) :
    Summable (weight β : (Sites l m n → ℤ) → ℝ) := by
  rw [weight_eq]
  exact summable_wt (precision_pos (div_pos hβ Real.pi_pos) _ _ _)

theorem weight_sum_pos {β : ℝ} (hβ : 0 < β) (l m n : ℕ) :
    0 < ∑' x : Sites l m n → ℤ, weight β x := by
  rw [weight_eq]
  exact mass_pos (precision_pos (div_pos hβ Real.pi_pos) _ _ _)

/-- Covariance in quadratic-form order for the integer-valued Gaussian
free field at every positive inverse temperature. Both series converge,
and the denominator is strictly positive even for a box of zero volume. -/
theorem uniform_susceptibility {β : ℝ} (hβ : 0 < β) (v : Sites l m n → ℝ) :
    Summable (fun x ↦ (embed x ⬝ᵥ v) ^ 2 * weight β x) ∧
    (∑' x, (embed x ⬝ᵥ v) ^ 2 * weight β x) /
      (∑' x : Sites l m n → ℤ, weight β x) ≤ boundAt β * ∑ i, v i ^ 2 := by
  rw [weight_eq]
  have ha := div_pos hβ Real.pi_pos
  have hA := precision_pos ha l m n
  exact ⟨summable_square_wt hA v,
    moment_le_of_fifth hA v (abs_green_le ha) (green_fifth_le ha)⟩

/-- The expected squared total height grows at most as the volume. -/
theorem total_height {β : ℝ} (hβ : 0 < β) (l m n : ℕ) :
    (∑' x : Sites l m n → ℤ, (∑ i, (x i : ℝ)) ^ 2 * weight β x) /
        (∑' x : Sites l m n → ℤ, weight β x) ≤ boundAt β * (l * (m * (n : ℝ))) := by
  simpa [dotProduct, embed, Sites] using
    (uniform_susceptibility hβ (fun _ : Sites l m n ↦ (1 : ℝ))).2

end ManyBody.IntegerGaussian.Box

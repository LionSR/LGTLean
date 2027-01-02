/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Green

/-!
# Bounded susceptibility of the integer Gaussian free field in three dimensions

To every site of the box `Sites l m n = Fin l × Fin m × Fin n` attach an integer height `x_i`. The
weight of a configuration is

`weight β x = exp (-β · energy x x)`,

where `energy x x` is the sum of the squared differences of the heights over nearest-neighbour
bonds, with zero heights outside the box on all six faces. For every `β > 0` and every real vector
`v`,

`E[(∑_i v_i x_i)²] ≤ boundAt β · ∑_i v_i²`,

with an explicit constant `boundAt β` which does not depend on the side lengths. In particular the
second moment of the total height grows at most like the volume.

The weight is that of an integer Gaussian `exp (-π x·Ax)` with `A = (β/π)(-Δ)`, and the fourth and
fifth powers of the entries of `A⁻¹` are summable along rows uniformly in the box
(`ManyBody.IntegerGaussian.Box.green_fifth_le`). The bound is then
`ManyBody.IntegerGaussian.moment_le_of_fifth`, which rests on the matrix version of the variance
identity in arXiv:2012.01400v3, (5.11), and on translations of the dual variables by one and two
units.

This is a statement on the Euclidean lattice. A bound for the continuous-time Hamiltonian would
require control of the time mesh.

## Main results

* `ManyBody.IntegerGaussian.Box.uniform_susceptibility`: the bound for every linear function.
* `ManyBody.IntegerGaussian.Box.total_height`: the case of the total height.
-/

open Matrix Finset
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian.Box

variable {l m n : ℕ}

/-- The constant `2¹⁴ (2π)³ exp (8πC) C⁵` with `C = 128 π/β` of the variance bound. It does not
depend on the side lengths of the box. -/
def boundAt (β : ℝ) : ℝ :=
  16384 * (2 * π) ^ 3 * Real.exp (8 * π * (128 / (β / π))) * (128 / (β / π)) ^ 5

/-- The Boltzmann weight `exp (-β · energy x x)` of an integer height configuration on the box
with zero heights outside. -/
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

/-- For `β > 0` and every real vector `v`, the series `∑_x (x·v)² weight β x` converges and its
quotient by `∑_x weight β x` is at most `boundAt β · ∑_i v_i²`. The constant does not depend on
the side lengths, and a box without sites is allowed. -/
theorem uniform_susceptibility {β : ℝ} (hβ : 0 < β) (v : Sites l m n → ℝ) :
    Summable (fun x ↦ (embed x ⬝ᵥ v) ^ 2 * weight β x) ∧
    (∑' x, (embed x ⬝ᵥ v) ^ 2 * weight β x) /
      (∑' x : Sites l m n → ℤ, weight β x) ≤ boundAt β * ∑ i, v i ^ 2 := by
  rw [weight_eq]
  have ha := div_pos hβ Real.pi_pos
  have hA := precision_pos ha l m n
  exact ⟨summable_square_wt hA v,
    moment_le_of_fifth hA v (abs_green_le ha) (green_fifth_le ha)⟩

/-- For `β > 0` the second moment of the total height `∑_i x_i` is at most `boundAt β` times the
number `l m n` of sites. -/
theorem total_height {β : ℝ} (hβ : 0 < β) (l m n : ℕ) :
    (∑' x : Sites l m n → ℤ, (∑ i, (x i : ℝ)) ^ 2 * weight β x) /
        (∑' x : Sites l m n → ℤ, weight β x) ≤ boundAt β * (l * (m * (n : ℝ))) := by
  simpa [dotProduct, embed, Sites] using
    (uniform_susceptibility hβ (fun _ : Sites l m n ↦ (1 : ℝ))).2

end ManyBody.IntegerGaussian.Box

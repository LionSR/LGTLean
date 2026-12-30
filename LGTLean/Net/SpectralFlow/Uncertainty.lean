/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Correctability

/-!
# An uncertainty estimate for crossing unitaries

If two unitaries commute up to a scalar phase, their two expectation values obey an
inequality depending only on the distance of that phase from one. We use the elementary
covariance inequality twice. The application to crossed families does not require the
test state to be in an invariant subspace.

This belongs with the matrix subspace tools in QICLean once their interface settles.
-/

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.SpectralFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem residual_norm_sq {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖y - ⟪x, y⟫_ℂ • x‖ ^ 2 = 1 - ‖⟪x, y⟫_ℂ‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hx, hy, inner_smul_right,
    ← inner_conj_symm y x, Complex.mul_conj, RCLike.re_to_complex, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  ring

private theorem covariance_bound {x y z : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    2 * ‖⟪y, z⟫_ℂ - ⟪y, x⟫_ℂ * ⟪x, z⟫_ℂ‖ ≤ 2 - ‖⟪y, x⟫_ℂ‖ ^ 2 - ‖⟪x, z⟫_ℂ‖ ^ 2 := by
  let u := y - ⟪x, y⟫_ℂ • x
  let v := z - ⟪x, z⟫_ℂ • x
  have hxx : ⟪x, x⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hx]
  have he : ⟪u, v⟫_ℂ = ⟪y, z⟫_ℂ - ⟪y, x⟫_ℂ * ⟪x, z⟫_ℂ := by
    simp only [u, v, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_conj_symm, hxx]
    ring
  rw [← he, norm_inner_symm y x]
  have hu : ‖u‖ ^ 2 = _ := residual_norm_sq hx hy
  have hv : ‖v‖ ^ 2 = _ := residual_norm_sq hx hz
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_inner_le_norm (𝕜 := ℂ) u v]

variable {n : Type*} [Fintype n] [DecidableEq n]
  {U V : Matrix n n ℂ} {x : EuclideanSpace ℂ n} {z : ℂ}

/-- Expectation of a matrix in a vector, with no implicit normalization. -/
def expect (x : EuclideanSpace ℂ n) (U : Matrix n n ℂ) := ⟪x, toEuclideanLin U x⟫_ℂ

theorem expect_star_mul (x : EuclideanSpace ℂ n) (U V : Matrix n n ℂ) :
    expect x (star U * V) = ⟪toEuclideanLin U x, toEuclideanLin V x⟫_ℂ := by
  rw [expect, toEuclideanLin_mul_apply, star_eq_conjTranspose,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

theorem expect_mul_sub_le (hx : ‖x‖ = 1)
    (hU : U ∈ unitary (Matrix n n ℂ)) (hV : V ∈ unitary (Matrix n n ℂ)) :
    2 * ‖expect x (U * V) - expect x U * expect x V‖ ≤
      2 - ‖expect x U‖ ^ 2 - ‖expect x V‖ ^ 2 := by
  have h := covariance_bound hx ((norm_unitary (Unitary.star_mem hU) x).trans hx)
    ((norm_unitary hV x).trans hx)
  rw [star_eq_conjTranspose, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left, ← toEuclideanLin_mul_apply] at h
  exact h

/-- **Crossing uncertainty.** The price of simultaneously having large absolute expectation
values is controlled by the distance of the crossing phase from one. -/
theorem crossing_uncertainty (hx : ‖x‖ = 1)
    (hU : U ∈ unitary (Matrix n n ℂ)) (hV : V ∈ unitary (Matrix n n ℂ))
    (hz : ‖z‖ = 1) (h : U * V = z • (V * U)) :
    ‖1 - z‖ * ‖expect x U‖ * ‖expect x V‖ ≤ 2 - ‖expect x U‖ ^ 2 - ‖expect x V‖ ^ 2 := by
  have he : expect x (U * V) = z * expect x (V * U) := by
    rw [h, expect, expect, map_smul, LinearMap.smul_apply, inner_smul_right]
  have h1 := expect_mul_sub_le hx hU hV
  have h2 := expect_mul_sub_le hx hV hU
  have h3 : (1 - z) * expect x U * expect x V =
      z * (expect x (V * U) - expect x V * expect x U) -
        (expect x (U * V) - expect x U * expect x V) := by rw [he]; ring
  rw [← norm_mul, ← norm_mul, h3]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul, hz]
  linarith

/-- If every pair consisting of a member of each family crosses with the same nontrivial
phase, one whole family has small expectation in the given unit vector. -/
theorem crossing_dichotomy {ι κ : Type*} {A : ι → Matrix n n ℂ} {B : κ → Matrix n n ℂ}
    (hx : ‖x‖ = 1) (hA : ∀ i, A i ∈ unitary (Matrix n n ℂ))
    (hB : ∀ j, B j ∈ unitary (Matrix n n ℂ)) (hz : ‖z‖ = 1)
    (h : ∀ i j, A i * B j = z • (B j * A i)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hs : 2 ≤ (2 + ‖1 - z‖) * ρ ^ 2) :
    (∀ i, ‖expect x (A i)‖ ≤ ρ) ∨ (∀ j, ‖expect x (B j)‖ ≤ ρ) := by
  by_contra! hn
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hn
  have h1 := crossing_uncertainty hx (hA i) (hB j) hz (h i j)
  have h2 : ‖1 - z‖ * ρ * ρ ≤ ‖1 - z‖ * ‖expect x (A i)‖ * ‖expect x (B j)‖ := by gcongr
  nlinarith

end ManyBody.SpectralFlow

end

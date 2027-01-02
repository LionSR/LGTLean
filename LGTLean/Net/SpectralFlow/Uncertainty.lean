/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GroundVectorLimit
import LGTLean.Net.SpectralFlow.Correctability

/-!
# An uncertainty relation for unitaries that commute up to a phase

Let `U` and `V` be unitary matrices with `U V = z V U`, `|z| = 1`, and let `x` be a unit vector.
Write `expect x A = ⟨x, A x⟩`. Then

    |1 - z| |⟨x, U x⟩| |⟨x, V x⟩| ≤ 2 - |⟨x, U x⟩| ^ 2 - |⟨x, V x⟩| ^ 2,

so that for `z ≠ 1` the two expectation values cannot both have modulus close to one. The proof
applies the bound `2 |⟨x, U V x⟩ - ⟨x, U x⟩ ⟨x, V x⟩| ≤ 2 - |⟨x, U x⟩| ^ 2 - |⟨x, V x⟩| ^ 2` to both
orders of the product.

If all members of a family `A i` commute with all members of a family `B j` up to the same phase
`z`, then one of the two families has expectation values of modulus at most `ρ` throughout, for
every `ρ ≥ 0` with `2 ≤ (2 + |1 - z|) ρ ^ 2`.

## Main definitions

* `ManyBody.SpectralFlow.expect`: the expectation value `⟨x, A x⟩`.

## Main results

* `ManyBody.SpectralFlow.crossing_uncertainty`: the inequality.
* `ManyBody.SpectralFlow.crossing_dichotomy`: the statement for two families.
-/

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.SpectralFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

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
  have hu : ‖u‖ ^ 2 = _ := norm_sub_inner_smul_sq hx hy
  have hv : ‖v‖ ^ 2 = _ := norm_sub_inner_smul_sq hx hz
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_inner_le_norm (𝕜 := ℂ) u v]

variable {n : Type*} [Fintype n] [DecidableEq n]
  {U V : Matrix n n ℂ} {x : EuclideanSpace ℂ n} {z : ℂ}

/-- The expectation value `⟨x, U x⟩`. The vector `x` is not normalized here. -/
def expect (x : EuclideanSpace ℂ n) (U : Matrix n n ℂ) := ⟪x, toEuclideanLin U x⟫_ℂ

/-- `⟨x, U* V x⟩ = ⟨U x, V x⟩`. -/
theorem expect_star_mul (x : EuclideanSpace ℂ n) (U V : Matrix n n ℂ) :
    expect x (star U * V) = ⟪toEuclideanLin U x, toEuclideanLin V x⟫_ℂ := by
  rw [expect, toEuclideanLin_mul_apply, star_eq_conjTranspose,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- For a unit vector `x` and unitaries `U`, `V`, the connected correlation satisfies
`2 |⟨x, U V x⟩ - ⟨x, U x⟩ ⟨x, V x⟩| ≤ 2 - |⟨x, U x⟩| ^ 2 - |⟨x, V x⟩| ^ 2`. -/
theorem expect_mul_sub_le (hx : ‖x‖ = 1)
    (hU : U ∈ unitary (Matrix n n ℂ)) (hV : V ∈ unitary (Matrix n n ℂ)) :
    2 * ‖expect x (U * V) - expect x U * expect x V‖ ≤
      2 - ‖expect x U‖ ^ 2 - ‖expect x V‖ ^ 2 := by
  have h := covariance_bound hx ((norm_toEuclideanLin_of_unitary (Unitary.star_mem hU) x).trans hx)
    ((norm_toEuclideanLin_of_unitary hV x).trans hx)
  rw [star_eq_conjTranspose, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left, ← toEuclideanLin_mul_apply] at h
  exact h

/-- **Uncertainty relation.** For a unit vector `x` and unitaries with `U V = z V U`, `|z| = 1`,
`|1 - z| |⟨x, U x⟩| |⟨x, V x⟩| ≤ 2 - |⟨x, U x⟩| ^ 2 - |⟨x, V x⟩| ^ 2`. -/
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

/-- Let `A i B j = z B j A i` for all `i`, `j`, with unitaries `A i`, `B j` and one phase `z`. Let
`ρ ≥ 0` satisfy `2 ≤ (2 + |1 - z|) ρ ^ 2`. For every unit vector `x`, either `|⟨x, A i x⟩| ≤ ρ` for
all `i`, or `|⟨x, B j x⟩| ≤ ρ` for all `j`. -/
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

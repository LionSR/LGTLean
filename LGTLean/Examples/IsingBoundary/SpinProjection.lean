/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Projection
import LGTLean.Examples.IsingBoundary.Homogeneity

/-!
# The imaginary time needed to reach the Ising ground state

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue. `HasEvenGap L a b d` means that `⟨f, M f⟩ ≤ (Λ − d) ‖f‖²` for every real
function `f` that is even, i.e. invariant under the flip `Z2.flipAll` of all spins, and orthogonal
to an eigenvector for the largest eigenvalue `Λ` of `M`.

Let `v = e^{T M} 1` be the evolution of the constant function `1` in imaginary time `T`
(`spinProjection L a b T`), and let `ψ` be the normalized ground state. The function `v` is even, so
only the even gap matters: with an even gap `d` one has `‖v‖² ≤ (1 + 2^(L²) e^{−2Td}) ⟨ψ, v⟩²`. By
the uniform bound `c b/L³⁸` on the even gap, a time `T ≥ (L² + u) L³⁸/(c b)` suffices for
`‖v‖² ≤ (1 + e^{−2u}) ⟨ψ, v⟩²`, for all `a ≥ 0`, `b > 0`, `L ≥ 1` and `u ≥ 0`.

## Main definitions

* `LGT.Ising.Boundary.spinProjection`: the evolution of the constant function.

## Main results

* `LGT.Ising.Boundary.spin_projection_bound`: the error for a given even gap.
* `LGT.Ising.Boundary.polynomial_spin_projection`: a polynomial time for all couplings.
-/

open Matrix Finset
open scoped Matrix.Norms.Operator

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2

variable {L : ℕ} [NeZero L] {a b d T : ℝ}

local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

/-- The function `e^{T M} 1` of the spin configurations, without normalization, where `M` is minus
the Ising Hamiltonian. -/
def spinProjection (L : ℕ) [NeZero L] (a b T : ℝ) :
    ((Fin 2 → ZMod L) → Multiplicative (ZMod 2)) → ℝ :=
  NormedSpace.exp (T • periodicMatrix L a b) *ᵥ fun _ ↦ 1

/-- The evolution of the constant function is invariant under the flip of all spins. -/
theorem spinProjection_even (a b T : ℝ) (U : 𝕌) :
    spinProjection L a b T (flipAll U) = spinProjection L a b T U := by
  let M := T • periodicMatrix L a b
  have he : M.submatrix flipAll flipAll = M := by
    ext x y
    simp only [M, submatrix_apply, Matrix.smul_apply, periodicMatrix, twistedMatrix_flipAll]
  have hs := ClassHeat.exp_submatrix_equiv M flipAll
  rw [he] at hs
  unfold spinProjection mulVec dotProduct
  rw [← sum_flipAll]
  exact sum_congr rfl fun V _ ↦ congrArg (· * 1)
    (congrArg (fun N ↦ N U V) hs.symm)

/-- Let `b > 0`, `T ≥ 0` and let the even gap be at least `d`. For the normalized ground state `ψ`,
the vector `v = e^{T M} 1` satisfies `⟨ψ, v⟩ ≠ 0` and `‖v‖² ≤ (1 + 2^(L²) e^{−2Td}) ⟨ψ, v⟩²`. -/
theorem spin_projection_bound (hb : 0 < b) (h : HasEvenGap L a b d)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i) (ht : 0 ≤ T) :
    let v := spinProjection L a b T
    0 < (𝕄).realCoefficient v i ^ 2 ∧
      ∑ x, v x ^ 2 ≤ (1 + 2 ^ (L ^ 2) * Real.exp (-(2 * T * d))) * (𝕄).realCoefficient v i ^ 2 := by
  have hu := uniform_overlap (𝕄) (twistedMatrix_nonneg _ _ hb.le)
    (twistedMatrix_top _ a hb hi).1
  have he := exp_norm_bound (𝕄) (fun _ ↦ 1) hu ht fun _ hj ↦
    h.coefficient_eq_zero_or hb hi (fun _ ↦ rfl) hj
  simpa only [spinProjection, periodicMatrix, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_fun,
    Fintype.card_multiplicative, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using he

/-- There is `c > 0` such that for all `L ≥ 1`, `a ≥ 0`, `b > 0`, `u ≥ 0` and
`T ≥ (L² + u) L³⁸/(c b)`, the vector `v = e^{T M} 1` has a nonzero scalar product with the
normalized ground state `ψ` and satisfies `‖v‖² ≤ (1 + e^{−2u}) ⟨ψ, v⟩²`. -/
theorem polynomial_spin_projection : ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L],
    ∀ a b : ℝ, 0 ≤ a → 0 < b →
    let M := isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
    ∀ i, (∀ j, M.eigenvalues j ≤ M.eigenvalues i) → ∀ u T : ℝ, 0 ≤ u →
      ((L : ℝ) ^ 2 + u) * (L : ℝ) ^ 38 / (c * b) ≤ T →
      let v := spinProjection L a b T
      0 < M.realCoefficient v i ^ 2 ∧
        ∑ x, v x ^ 2 ≤ (1 + Real.exp (-(2 * u))) * M.realCoefficient v i ^ 2 := by
  obtain ⟨c, hc, h⟩ := uniform_even
  refine ⟨c, hc, fun L _ a b ha hb i hi u T hu ht ↦ ?_⟩
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have ht₀ : 0 ≤ T := le_trans (by positivity) ht
  have he : (L : ℝ) ^ 2 + u ≤ T * (c * b / (L : ℝ) ^ 38) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact (div_le_iff₀ (by positivity)).mp ht
  obtain ⟨h₀, h₁⟩ := spin_projection_bound hb (h L a b ha hb) hi ht₀
  refine ⟨h₀, h₁.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) h₀.le)⟩
  have hh : (2 : ℝ) ^ (L ^ 2) ≤ Real.exp (2 * (L : ℝ) ^ 2) := by
    have hh := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num)
      (show 2 ≤ Real.exp 2 by linarith [Real.add_one_le_exp 2]) (L ^ 2)
    rw [← Real.exp_natCast_mul, Nat.cast_pow, mul_comm] at hh
    exact hh
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [he]

end LGT.Ising.Boundary

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-!
# The highest power of the fugacity in the Wilson determinant

The Wilson matrix with the chemical potential `μ` contains `z = exp(a μ)` in the hopping forward in
time, with the projector `1 - γ₀`, and `z⁻¹` in the hopping backward (`wilson`). Without the factor
`z ^ (2 n)` its determinant is a polynomial in `z⁻¹` (`det_wilson`), whose value at `z⁻¹ = 0` is
`(2 κ)^(2 n) det(T)² det(1 - κ ∑_i (H_i + H_i†))²` (`det_scaled_zero`). Here `n` is the number of
the sites times the number of colors. The matrices `T` and `H_i` are arbitrary.
-/

open Matrix Kronecker

namespace LGT.HeavyDense

/-- The spin index; `γ₀` is `1` on the left and `-1` on the right summand. -/
abbrev Spin : Type := Fin 2 ⊕ Fin 2

/-- The Pauli matrices. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The matrix `γ₀`. -/
def gammaTime : Matrix Spin Spin ℂ := fromBlocks 1 0 0 (-1)

/-- The matrices `γ_i`, `i = 1, 2, 3`. -/
def gammaSpace (i : Fin 3) : Matrix Spin Spin ℂ :=
  fromBlocks 0 (-Complex.I • pauli i) (Complex.I • pauli i) 0

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The Wilson matrix** for one flavor, with the hopping parameter `κ` and `z = exp(a μ)`. The
matrix `T` is the hopping in the direction of time and `H i` the hopping in the direction `i`, both
on the lattice sites and colors. -/
noncomputable def wilson (κ z : ℂ) (T : Matrix n n ℂ) (H : Fin 3 → Matrix n n ℂ) :
    Matrix (Spin × n) (Spin × n) ℂ :=
  1 - κ • (∑ i, ((1 - gammaSpace i) ⊗ₖ H i + (1 + gammaSpace i) ⊗ₖ (H i)ᴴ) +
    (z • ((1 - gammaTime) ⊗ₖ T) + z⁻¹ • ((1 + gammaTime) ⊗ₖ Tᴴ)))

/-- The Wilson matrix with the columns of `γ₀ = -1` multiplied by `w = z⁻¹`. -/
noncomputable def scaled (κ w : ℂ) (T : Matrix n n ℂ) (H : Fin 3 → Matrix n n ℂ) :
    Matrix (Spin × n) (Spin × n) ℂ :=
  (fromBlocks 1 0 0 (w • 1) : Matrix Spin Spin ℂ) ⊗ₖ (1 : Matrix n n ℂ) -
    κ • (∑ i, (((1 - gammaSpace i) * fromBlocks 1 0 0 (w • 1)) ⊗ₖ H i +
      ((1 + gammaSpace i) * fromBlocks 1 0 0 (w • 1)) ⊗ₖ (H i)ᴴ) +
      ((1 - gammaTime) ⊗ₖ T + w • ((1 + gammaTime) ⊗ₖ Tᴴ)))

theorem wilson_mul (κ : ℂ) {z : ℂ} (hz : z ≠ 0) (T : Matrix n n ℂ) (H : Fin 3 → Matrix n n ℂ) :
    wilson κ z T H * ((fromBlocks 1 0 0 (z⁻¹ • 1) : Matrix Spin Spin ℂ) ⊗ₖ (1 : Matrix n n ℂ)) =
      scaled κ z⁻¹ T H := by
  have h1 : (1 - gammaTime) * (fromBlocks 1 0 0 (z⁻¹ • 1) : Matrix Spin Spin ℂ) =
      z⁻¹ • (1 - gammaTime) := by
    rw [gammaTime, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
      fromBlocks_multiply, fromBlocks_smul]
    simp
  have h2 : (1 + gammaTime) * (fromBlocks 1 0 0 (z⁻¹ • 1) : Matrix Spin Spin ℂ) =
      1 + gammaTime := by
    rw [gammaTime, ← fromBlocks_one, fromBlocks_add, fromBlocks_multiply]
    simp
  rw [wilson, scaled, sub_mul, one_mul, smul_mul_assoc, add_mul, add_mul, Finset.sum_mul]
  simp only [add_mul, smul_mul_assoc, ← mul_kronecker_mul, mul_one, h1, h2, smul_kronecker,
    smul_smul, mul_inv_cancel₀ hz, one_smul]

theorem det_scale (w : ℂ) : ((fromBlocks 1 0 0 (w • 1) : Matrix Spin Spin ℂ) ⊗ₖ
    (1 : Matrix n n ℂ)).det = w ^ (2 * Fintype.card n) := by
  rw [det_kronecker, det_one, one_pow, mul_one, det_fromBlocks_zero₂₁, det_one, one_mul, det_smul,
    det_one, mul_one, Fintype.card_fin, ← pow_mul]

/-- The determinant without the highest power of `z`, as a function of `w = z⁻¹`. -/
theorem det_wilson (κ : ℂ) {z : ℂ} (hz : z ≠ 0) (T : Matrix n n ℂ) (H : Fin 3 → Matrix n n ℂ) :
    (z ^ (2 * Fintype.card n))⁻¹ * (wilson κ z T H).det = (scaled κ z⁻¹ T H).det := by
  rw [← wilson_mul κ hz, det_mul, det_scale, inv_pow, mul_comm]

/-- At `w = 0` the two spin subspaces separate. -/
theorem det_scaled_zero (κ : ℂ) (T : Matrix n n ℂ) (H : Fin 3 → Matrix n n ℂ) :
    (scaled κ 0 T H).det =
      (2 * κ) ^ (2 * Fintype.card n) * T.det ^ 2 * (1 - κ • ∑ i, (H i + (H i)ᴴ)).det ^ 2 := by
  let e : (Fin 2 × n) ⊕ (Fin 2 × n) ≃ Spin × n := (Equiv.sumProdDistrib _ _ _).symm
  have h : (scaled κ 0 T H).submatrix e e = fromBlocks
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 - κ • ∑ i, (H i + (H i)ᴴ))) 0
      (-κ • ∑ i, ((-Complex.I • pauli i) ⊗ₖ H i + (Complex.I • pauli i) ⊗ₖ (H i)ᴴ))
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (-(2 * κ) • T)) := by
    ext (⟨a, i⟩ | ⟨a, i⟩) (⟨b, j⟩ | ⟨b, j⟩)
    · by_cases hab : a = b <;> by_cases hij : i = j <;>
        simp [scaled, e, gammaTime, gammaSpace, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_add,
          fromBlocks_neg, fromBlocks_multiply, Matrix.sum_apply, one_apply, hab, hij]
    · simp [scaled, e, gammaTime, gammaSpace, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_add,
        fromBlocks_neg, fromBlocks_multiply, Matrix.sum_apply]
    · simp [scaled, e, gammaTime, gammaSpace, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_add,
        fromBlocks_neg, fromBlocks_multiply, Matrix.sum_apply]
    · by_cases hab : a = b
      · simp [scaled, e, gammaTime, gammaSpace, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_add,
          fromBlocks_neg, fromBlocks_multiply, Matrix.sum_apply, one_apply, hab]
        ring
      · simp [scaled, e, gammaTime, gammaSpace, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_add,
          fromBlocks_neg, fromBlocks_multiply, Matrix.sum_apply, one_apply, hab]
  rw [← det_submatrix_equiv_self e, h, det_fromBlocks_zero₁₂, det_kronecker, det_kronecker, det_one,
    det_smul, Fintype.card_fin]
  simp only [one_pow, one_mul]
  have : (-(2 * κ)) ^ Fintype.card n * ((-(2 * κ)) ^ Fintype.card n) =
      (2 * κ) ^ (2 * Fintype.card n) := by
    rw [← pow_add, ← two_mul, Even.neg_pow (even_two_mul _)]
  rw [← this]
  ring

end LGT.HeavyDense

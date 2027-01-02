/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrbitMultiplicities

/-!
# Hermitian spectral compression by weighted cells

The quotient of a Hermitian matrix is self-adjoint for the inner
product weighted by cell sizes. Conjugate by their square roots.
The resulting Hermitian matrix has exactly the original spectral set.
All polynomial trace weights stay unchanged. This file belongs in QICLean.
-/

open Matrix Polynomial Finset

noncomputable section

namespace ManyBody

variable {I J : Type*} [Fintype I] [DecidableEq J]

/-- Norm of a cell indicator. -/
def cellScale (c : I → J) (j : J) : ℂ := Real.sqrt #{i | c i = j}

/-- The matrix in the orthonormal basis of normalized cell indicators. -/
def normalizedQuotient (c : I → J) (B : Matrix J J ℂ) : Matrix J J ℂ :=
  .of fun i j ↦ cellScale c i * B i j / cellScale c j

namespace IsOrbitCompression

variable {A : Matrix I I ℂ} {B : Matrix J J ℂ} {c : I → J} {r : I → I}
    (h : IsOrbitCompression A B c r)

include h

theorem scale_ne (j : J) : cellScale c j ≠ 0 := by
  obtain ⟨i, hi⟩ := h.onto j
  have hp : 0 < #{i | c i = j} := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  unfold cellScale
  positivity

omit h in
theorem scale_sq (c : I → J) (j : J) :
    cellScale c j ^ 2 = (#{i | c i = j} : ℂ) := by
  rw [cellScale, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

theorem balance (hA : A.IsHermitian) (j k : J) :
    cellScale c j ^ 2 * B j k = cellScale c k ^ 2 * star (B k j) := by
  rw [scale_sq, scale_sq, ← nsmul_eq_mul, ← nsmul_eq_mul, ← sum_const, ← sum_const]
  let s (j : J) := univ.filter (fun i ↦ c i = j)
  calc
    _ = ∑ i ∈ s j, ∑ t ∈ s k, A i t := by
      refine sum_congr rfl fun i hi ↦ ?_
      unfold s
      rw [h.sum, (mem_filter.mp hi).2]
    _ = _ := by
      rw [Finset.sum_comm (f := fun i t ↦ A i t)]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [← (mem_filter.mp hi).2, ← h.sum i j, star_sum]
      exact sum_congr rfl fun t _ ↦ (hA.apply t i).symm

/-- The change of basis only uses the sizes of the cells. -/
theorem hermitian (hA : A.IsHermitian) : (normalizedQuotient c B).IsHermitian := by
  have hc (j : J) : star (cellScale c j) = cellScale c j := by simp [cellScale]
  refine IsHermitian.ext fun i j ↦ ?_
  simp only [normalizedQuotient, of_apply, star_div₀, star_mul, hc]
  field_simp [h.scale_ne]
  linear_combination - h.balance hA i j

variable [Fintype J]

theorem similar : normalizedQuotient c B * diagonal (cellScale c) =
    diagonal (cellScale c) * B := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  exact div_mul_cancel₀ _ (h.scale_ne j)

theorem charpoly_normalized : (normalizedQuotient c B).charpoly = B.charpoly :=
  Matrix.charpoly_eq_of_mul_eq_mul (by
    rw [det_diagonal]
    exact prod_ne_zero_iff.mpr fun i _ ↦ h.scale_ne i) h.similar

theorem similar_pow (n : ℕ) : normalizedQuotient c B ^ n * diagonal (cellScale c) =
    diagonal (cellScale c) * B ^ n := by
  have he : SemiconjBy (diagonal (cellScale c)) B (normalizedQuotient c B) := h.similar.symm
  exact (he.pow_right n).eq.symm

theorem aeval_diag (p : ℂ[X]) (j : J) :
    aeval (normalizedQuotient c B) p j j = aeval B p j j := by
  have he : aeval (normalizedQuotient c B) p * diagonal (cellScale c) =
      diagonal (cellScale c) * aeval B p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
    | monomial n a =>
      simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul,
        Matrix.mul_smul, h.similar_pow]
  have hd := congrArg (fun M ↦ M j j) he
  simp only [mul_diagonal, diagonal_mul] at hd
  exact mul_right_cancel₀ (h.scale_ne j) (hd.trans (mul_comm _ _))

variable [DecidableEq I]

theorem trace_normalized (p : ℂ[X]) :
    (aeval A p).trace =
      ∑ j, (cellWeight c r j : ℂ) * aeval (normalizedQuotient c B) p j j := by
  simp only [h.aeval_diag, h.trace]

theorem spectrum_normalized [Nonempty I] [Nonempty J] :
    spectrum ℂ A = spectrum ℂ (normalizedQuotient c B) := by
  rw [h.spectrum_eq]
  ext
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
    h.charpoly_normalized]

end IsOrbitCompression

end ManyBody

end

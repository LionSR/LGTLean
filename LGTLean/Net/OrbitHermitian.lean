/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrbitMultiplicities

/-!
# The Hermitian form of a quotient matrix

Let a Hermitian matrix `A` on a finite set `I` have a quotient `B` on a set `J` in the sense of
`ManyBody.IsOrbitCompression A B c r`: `c : I → J` is a partition such that the sums of `A i j` over
`j` in the class `k` are `B (c i) k`, and every `i` is mapped by a symmetry of `A` to a point `r i`
that is alone in its class. The matrix `B` need not be Hermitian. Let `s j` be the square root of
the size of the class `j` (`ManyBody.cellScale`). Then `H = diag(s) B diag(s)⁻¹`
(`ManyBody.normalizedQuotient`) is Hermitian: it is the matrix of `A` on the functions that are
constant on the classes, in the orthonormal basis of the normalized indicator functions. It has the
same eigenvalues as `A`, and the traces of polynomials of `A` are weighted sums of diagonal entries
of polynomials of `H`.

## Main results

* `ManyBody.IsOrbitCompression.hermitian`: `H` is Hermitian.
* `ManyBody.IsOrbitCompression.charpoly_normalized`: `H` and `B` have the same characteristic
  polynomial.
* `ManyBody.IsOrbitCompression.trace_normalized`: `tr p(A) = ∑_j w j (p(H))_{j j}`, where `w j` is
  the number of points whose representative is in the class `j` (`ManyBody.cellWeight`).
* `ManyBody.IsOrbitCompression.spectrum_normalized`: `A` and `H` have the same spectrum.
-/

open Matrix Polynomial Finset

noncomputable section

namespace ManyBody

variable {I J : Type*} [Fintype I] [DecidableEq J]

/-- The square root of the number of points in the class `j`, which is the norm of its indicator
function. -/
def cellScale (c : I → J) (j : J) : ℂ := Real.sqrt #{i | c i = j}

/-- The matrix `diag(s) B diag(s)⁻¹`, where `s j` is the square root of the size of the class
`j`. -/
def normalizedQuotient (c : I → J) (B : Matrix J J ℂ) : Matrix J J ℂ :=
  .of fun i j ↦ cellScale c i * B i j / cellScale c j

namespace IsOrbitCompression

variable {A : Matrix I I ℂ} {B : Matrix J J ℂ} {c : I → J} {r : I → I}
    (h : IsOrbitCompression A B c r)

include h

/-- No class is empty. -/
theorem scale_ne (j : J) : cellScale c j ≠ 0 := by
  obtain ⟨i, hi⟩ := h.onto j
  have hp : 0 < #{i | c i = j} := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  unfold cellScale
  positivity

omit h in
theorem scale_sq (c : I → J) (j : J) :
    cellScale c j ^ 2 = (#{i | c i = j} : ℂ) := by
  rw [cellScale, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

/-- For a Hermitian matrix `A` the quotient satisfies
`|class j| · B j k = |class k| · conj (B k j)`. -/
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

/-- If `A` is Hermitian, so is its normalized quotient. -/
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

/-- The normalized quotient has the characteristic polynomial of the quotient. -/
theorem charpoly_normalized : (normalizedQuotient c B).charpoly = B.charpoly :=
  Matrix.charpoly_eq_of_mul_eq_mul (by
    rw [det_diagonal]
    exact prod_ne_zero_iff.mpr fun i _ ↦ h.scale_ne i) h.similar

theorem similar_pow (n : ℕ) : normalizedQuotient c B ^ n * diagonal (cellScale c) =
    diagonal (cellScale c) * B ^ n := by
  have he : SemiconjBy (diagonal (cellScale c)) B (normalizedQuotient c B) := h.similar.symm
  exact (he.pow_right n).eq.symm

/-- Polynomials of the quotient and of the normalized quotient have the same diagonal entries. -/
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

/-- `tr p(A) = ∑_j w j (p(H))_{j j}` for every polynomial `p`, where `H` is the normalized quotient
and `w j` the number of points whose representative is in the class `j`. -/
theorem trace_normalized (p : ℂ[X]) :
    (aeval A p).trace =
      ∑ j, (cellWeight c r j : ℂ) * aeval (normalizedQuotient c B) p j j := by
  simp only [h.aeval_diag, h.trace]

/-- The normalized quotient has the same spectrum as `A`. -/
theorem spectrum_normalized [Nonempty I] [Nonempty J] :
    spectrum ℂ A = spectrum ℂ (normalizedQuotient c B) := by
  rw [h.spectrum_eq]
  ext
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
    h.charpoly_normalized]

end IsOrbitCompression

end ManyBody

end

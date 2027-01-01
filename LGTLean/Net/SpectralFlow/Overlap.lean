/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Correctability

/-!
# Small overlap from a family of symmetries

If a subspace is invariant under a finite family of unitaries, the squared overlap with
it is at most its dimension times the maximum average absolute Gram entry of the orbit.
The unitaries need not form a group. This form of Bessel's inequality lets one amplify
an uncertainty bound on many parallel strips without diagonalizing the symmetry algebra.

This belongs with the matrix subspace tools in QICLean once their interface settles.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.SpectralFlow

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem norm_sum_smul_sq_le {v : ι → E} {R : ℝ}
    (h : ∀ i, ∑ j, ‖⟪v i, v j⟫_ℂ‖ ≤ R) (c : ι → ℂ) :
    ‖∑ i, c i • v i‖ ^ 2 ≤ R * ∑ i, ‖c i‖ ^ 2 := by
  let f (i j : ι) := ‖c i‖ ^ 2 * ‖⟪v i, v j⟫_ℂ‖
  have h1 : ∑ i, ∑ j, f i j ≤ R * ∑ i, ‖c i‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    unfold f
    rw [← mul_sum, mul_comm R]
    exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
  have h2 : ∑ i, ∑ j, (f i j + f j i) / 2 ≤ R * ∑ i, ‖c i‖ ^ 2 := by
    simp only [← sum_div, sum_add_distrib]
    rw [sum_comm (f := fun i j ↦ f j i)]
    linarith
  refine le_trans ?_ h2
  have h3 (z : E) : (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    rw [← RCLike.ofReal_pow]
    exact Complex.ofReal_re _
  rw [← h3, sum_inner, Complex.re_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [inner_sum, Complex.re_sum]
  refine sum_le_sum fun j _ ↦ (Complex.re_le_norm _).trans ?_
  rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj]
  unfold f
  rw [norm_inner_symm (v j)]
  nlinarith [mul_nonneg (sq_nonneg (‖c i‖ - ‖c j‖)) (norm_nonneg ⟪v i, v j⟫_ℂ)]

/-- Bessel's inequality with an absolute row-sum bound on the Gram matrix. -/
theorem sum_norm_inner_sq_le_of_row [Nonempty ι] {v : ι → E} {R : ℝ}
    (h : ∀ i, ∑ j, ‖⟪v i, v j⟫_ℂ‖ ≤ R) {y : E} (hy : ‖y‖ = 1) :
    ∑ i, ‖⟪v i, y⟫_ℂ‖ ^ 2 ≤ R := by
  let c (i : ι) := ⟪v i, y⟫_ℂ
  let x := ∑ i, c i • v i
  have h1 : (⟪y, x⟫_ℂ).re = ∑ i, ‖c i‖ ^ 2 := by
    unfold x
    rw [inner_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm]
    exact congrArg Complex.re (Complex.mul_conj (c i)) |>.trans (Complex.normSq_eq_norm_sq _)
  have h2 : ∑ i, ‖c i‖ ^ 2 ≤ ‖x‖ := by
    rw [← h1]
    simpa only [hy, one_mul] using (Complex.re_le_norm _).trans (norm_inner_le_norm y x)
  have h3 := (pow_le_pow_left₀ (by positivity) h2 2).trans (norm_sum_smul_sq_le h c)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hR : 0 ≤ R := le_trans (by positivity) (h i)
  change ∑ i, ‖c i‖ ^ 2 ≤ R
  nlinarith [sq_nonneg ((∑ i, ‖c i‖ ^ 2) - R)]

variable {n : Type*} [Fintype n] [DecidableEq n]
  {W : Submodule ℂ (EuclideanSpace ℂ n)} {x y : EuclideanSpace ℂ n}

/-- **Orbit bound.** Every member of the family carries the target subspace into itself.
The test vector need not be normalized. -/
theorem overlap_le_of_gram [Nonempty ι] {U : ι → Matrix n n ℂ} {r : ℝ}
    (hu : ∀ i, U i ∈ unitary (Matrix n n ℂ))
    (hw : ∀ i, W ≤ W.comap (toEuclideanLin (U i)))
    (h : ∀ i, ∑ j, ‖⟪toEuclideanLin (U i) x, toEuclideanLin (U j) x⟫_ℂ‖ ≤
      Fintype.card ι * r) (hy : y ∈ W) (hy' : ‖y‖ = 1) :
    ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ Module.finrank ℂ W * r := by
  let b := stdOrthonormalBasis ℂ W
  let v (i : ι) := toEuclideanLin (U i) x
  have h1 (i) : ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ ∑ j, ‖⟪v i, (b j : EuclideanSpace ℂ n)⟫_ℂ‖ ^ 2 := by
    let z : W := ⟨toEuclideanLin (U i) y, hw i hy⟩
    have hz : ‖z‖ = 1 := (norm_toEuclideanLin_of_unitary (hu i) y).trans hy'
    have he : ⟪x, y⟫_ℂ = ⟪v i, (z : EuclideanSpace ℂ n)⟫_ℂ := (inner_unitary (hu i) x y).symm
    rw [he]
    simp only [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      b.sum_sq_norm_inner_left]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    simpa [hz] using norm_inner_le_norm (𝕜 := ℂ) (W.orthogonalProjectionOnto (v i)) z
  have h2 := sum_le_sum (s := univ) (fun i _ ↦ h1 i)
  rw [sum_comm (f := fun i j ↦ ‖⟪v i, (b j : EuclideanSpace ℂ n)⟫_ℂ‖ ^ 2)] at h2
  have h3 := h2.trans (sum_le_sum fun j _ ↦
    sum_norm_inner_sq_le_of_row h (y := (b j : EuclideanSpace ℂ n)) (b.orthonormal.1 j))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  rw [mul_left_comm] at h3
  exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < Fintype.card ι)).mp h3

end ManyBody.SpectralFlow

end

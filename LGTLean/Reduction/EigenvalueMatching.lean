/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.WeylPerturbation
import Mathlib.Analysis.Matrix.Spectrum

/-!
# The eigenvalues of a Hermitian matrix near those of a known one

Let `A` and `B` be Hermitian matrices with the index `I`, `‖(A - B) v‖ ≤ η ‖v‖` for all `v`, and let
the characteristic polynomial of `B` be `∏_i (X - λ_i)`. Then there is an orthonormal basis `v_i` of
eigenvectors of `A` with the same index, with eigenvalues that differ by at most `η` from `λ_i`
(`LGT.exists_eigenbasis_near`). This is Weyl's perturbation bound for the eigenvalues in increasing
order, without the order in the statement.

This file mentions no gauge theory and belongs in QICLean.
-/

open Matrix Polynomial

noncomputable section

namespace LGT

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- Two functions with the same values, counted with multiplicity, differ by a permutation. -/
theorem exists_perm_of_map_eq {α : Type*} {f g : I → α}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : Equiv.Perm I, ∀ i, g (σ i) = f i := by
  classical
  have h1 : ∀ c, Nonempty ({i // f i = c} ≃ {i // g i = c}) := fun c ↦ by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    have h2 := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at h2
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [Finset.card, Finset.filter_val, eq_comm] using h2
  exact ⟨Equiv.ofFiberEquiv fun c ↦ (h1 c).some, fun i ↦ Equiv.ofFiberEquiv_map _ i⟩

/-- Match any real factorization of a Hermitian characteristic polynomial
to the eigenvalues in the library's ordering. -/
theorem exists_perm_eigenvalues {B : Matrix I I ℂ} (hB : B.IsHermitian)
    {lam : I → ℝ} (hχ : B.charpoly = ∏ i, (X - C (lam i : ℂ))) :
    ∃ σ : Equiv.Perm I, ∀ i, hB.eigenvalues (σ i) = lam i := by
  have h1 : Finset.univ.val.map (fun i ↦ (lam i : ℂ)) =
      Finset.univ.val.map fun i ↦ (hB.eigenvalues i : ℂ) := by
    have h2 := congrArg Polynomial.roots hχ
    rw [hB.roots_charpoly_eq_eigenvalues, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2
      fun i _ ↦ X_sub_C_ne_zero _)] at h2
    simp only [roots_X_sub_C, Multiset.bind_singleton] at h2
    exact h2.symm
  obtain ⟨σ, hσ⟩ := exists_perm_of_map_eq h1
  exact ⟨σ, fun i ↦ Complex.ofReal_injective (hσ i)⟩

/-- **The eigenvalues near those of a known matrix.** -/
theorem exists_eigenbasis_near {A B : Matrix I I ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {lam : I → ℝ} (hχ : B.charpoly = ∏ i, (X - C (lam i : ℂ))) {η : ℝ}
    (h : ∀ v : EuclideanSpace ℂ I, ‖WithLp.toLp 2 ((A - B) *ᵥ v.ofLp)‖ ≤ η * ‖v‖) :
    ∃ (v : OrthonormalBasis I ℂ (EuclideanSpace ℂ I)) (τ : I → ℝ),
      (∀ i, A *ᵥ (v i).ofLp = (τ i : ℂ) • (v i).ofLp) ∧ (∀ i, |τ i - lam i| ≤ η) ∧
        A.charpoly = ∏ i, (X - C (τ i : ℂ)) := by
  obtain ⟨σ, hσ⟩ := exists_perm_eigenvalues hB hχ
  have h3 : ∀ i, |hA.eigenvalues i - hB.eigenvalues i| ≤ η := fun i ↦ by
    rw [abs_sub_comm]
    exact Perturbation.abs_eigenvalues_sub_le (isSymmetric_toEuclideanLin_iff.2 hB)
      (isSymmetric_toEuclideanLin_iff.2 hA) finrank_euclideanSpace (fun x ↦ by
        rw [← map_sub]
        exact h x) _
  refine ⟨hA.eigenvectorBasis.reindex σ.symm, fun i ↦ hA.eigenvalues (σ i), fun i ↦ ?_,
    fun i ↦ ?_, ?_⟩
  · rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm, hA.mulVec_eigenvectorBasis]
    rfl
  · rw [← hσ i]
    exact h3 _
  · rw [hA.charpoly_eq, ← Equiv.prod_comp σ]
    rfl

omit [DecidableEq I] in
/-- **The test of Schur** for a finite matrix: a bound of the sums of the rows and of the columns
bounds the norm. -/
theorem norm_toLp_mulVec_le {M : Matrix I I ℂ} {N : ℝ} (hN : 0 ≤ N)
    (hrow : ∀ i, ∑ j, ‖M i j‖ ≤ N) (hcol : ∀ j, ∑ i, ‖M i j‖ ≤ N) (v : EuclideanSpace ℂ I) :
    ‖(WithLp.toLp 2 (M *ᵥ v.ofLp) : EuclideanSpace ℂ I)‖ ≤ N * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
  have h1 : ∀ i, ‖(M *ᵥ v.ofLp) i‖ ^ 2 ≤ N * ∑ j, ‖M i j‖ * ‖v j‖ ^ 2 := fun i ↦ by
    have h2 : ‖(M *ᵥ v.ofLp) i‖ ≤ ∑ j, ‖M i j‖ * ‖v j‖ := (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ ↦ norm_nonneg (M i j))
      (g := fun j ↦ ‖M i j‖ * ‖v j‖ ^ 2) (fun j _ ↦ by positivity)
        fun j _ ↦ le_of_eq (by ring)).trans ?_
    exact mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun j _ ↦ by positivity)
  refine (Finset.sum_le_sum fun i _ ↦ h1 i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hN
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)

end LGT

end

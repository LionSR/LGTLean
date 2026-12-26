/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# An orthonormal family near a given one

Let `x_i` be finitely many orthonormal vectors and `y_i` vectors with
`‖∑ c_i (y_i - x_i)‖ ≤ ε ‖c‖`, `ε < 1`. Then the span of the `y_i` contains orthonormal vectors
`φ_i` with `‖φ_i - x_i‖ ≤ 2 ε` (`LGT.exists_orthonormal_near`). The bound does not depend on the
number of the vectors. The `φ_i` are the images of the `x_i` under the isometric part of the polar
decomposition of `x_i ↦ y_i`.

The file mentions no gauge theory and belongs in QICLean.
-/

open scoped InnerProductSpace

namespace LGT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*} [Fintype ι]

/-- The norm of a combination of orthonormal vectors. -/
theorem norm_sq_sum_smul_of_orthonormal {x : ι → H} (hx : Orthonormal ℂ x) (c : ι → ℂ) :
    ‖∑ i, c i • x i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  have h1 := hx.inner_sum c c Finset.univ
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ((‖∑ i, c i • x i‖ ^ 2 : ℝ) : ℂ) = ((∑ i, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  exact_mod_cast h2

/-- **An orthonormal family near a given one**, in the span of vectors near the given one. -/
theorem exists_orthonormal_near [CompleteSpace H] {x y : ι → H} (hx : Orthonormal ℂ x) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1)
    (h : ∀ c : ι → ℂ, ‖∑ i, c i • (y i - x i)‖ ^ 2 ≤ ε ^ 2 * ∑ i, ‖c i‖ ^ 2) :
    ∃ φ : ι → H, Orthonormal ℂ φ ∧ (∀ i, φ i ∈ Submodule.span ℂ (Set.range y)) ∧
      ∀ i, ‖φ i - x i‖ ≤ 2 * ε := by
  classical
  let L : (ι → H) → EuclideanSpace ℂ ι →ₗ[ℂ] H := fun y ↦
    { toFun := fun c ↦ ∑ i, c i • y i
      map_add' := fun c d ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by simp [mul_smul, Finset.smul_sum] }
  let T : EuclideanSpace ℂ ι →L[ℂ] H := LinearMap.toContinuousLinearMap (L y)
  have hT : ∀ c, T c = ∑ i, c i • y i := fun _ ↦ rfl
  have hTs : ∀ i, T (EuclideanSpace.single i 1) = y i := fun i ↦ by
    rw [hT, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  have hTx : ∀ c : EuclideanSpace ℂ ι, ‖T c - ∑ i, c i • x i‖ ≤ ε * ‖c‖ := fun c ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [hT, ← Finset.sum_sub_distrib, mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [← smul_sub]
    exact h c
  -- the eigenvectors of `T* T`
  have hS : ((T.adjoint ∘L T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
      EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).IsSymmetric := fun u v ↦ by
    change ⟪T.adjoint (T u), v⟫_ℂ = ⟪u, T.adjoint (T v)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hn : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι := finrank_euclideanSpace
  let b := hS.eigenvectorBasis hn
  have hbT : ∀ k l, k ≠ l → ⟪T (b k), T (b l)⟫_ℂ = 0 := fun k l hkl ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    have h1 := hS.apply_eigenvectorBasis hn l
    change T.adjoint (T (b l)) = _ at h1
    rw [h1, inner_smul_right, b.orthonormal.2 hkl, mul_zero]
  have hbx : ∀ k, ‖∑ i, (b k) i • x i‖ = 1 := fun k ↦ by
    have h1 := norm_sq_sum_smul_of_orthonormal hx (b k)
    rw [← EuclideanSpace.norm_sq_eq, b.orthonormal.1 k] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h1
  have ht : ∀ k, |1 - ‖T (b k)‖| ≤ ε := fun k ↦ by
    have h1 := hTx (b k)
    rw [b.orthonormal.1 k, mul_one] at h1
    have h2 := abs_norm_sub_norm_le (T (b k)) (∑ i, (b k) i • x i)
    rw [hbx k, abs_sub_comm] at h2
    exact h2.trans h1
  have ht0 : ∀ k, 0 < ‖T (b k)‖ := fun k ↦ by linarith [(abs_le.1 (ht k)).2]
  let u : Fin (Fintype.card ι) → H := fun k ↦ ((‖T (b k)‖⁻¹ : ℝ) : ℂ) • T (b k)
  have hu : Orthonormal ℂ u := by
    refine ⟨fun k ↦ ?_, fun k l hkl ↦ ?_⟩
    · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (ht0 k).ne']
    · change ⟪_ • T (b k), _ • T (b l)⟫_ℂ = 0
      rw [inner_smul_left, inner_smul_right, hbT k l hkl, mul_zero, mul_zero]
  let V : EuclideanSpace ℂ ι → H := fun c ↦ ∑ k, ⟪b k, c⟫_ℂ • u k
  have hVT : ∀ c, ‖V c - T c‖ ≤ ε * ‖c‖ := fun c ↦ by
    have h1 : V c - T c = ∑ k, (⟪b k, c⟫_ℂ * ((1 - ‖T (b k)‖ : ℝ) : ℂ)) • u k := by
      have h2 : T c = ∑ k, ⟪b k, c⟫_ℂ • T (b k) := by
        conv_lhs => rw [← b.sum_repr' c]
        simp only [map_sum, map_smul]
      rw [h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h3 : T (b k) = ((‖T (b k)‖ : ℝ) : ℂ) • u k := by
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ht0 k).ne', Complex.ofReal_one,
          one_smul]
      rw [mul_smul]
      nth_rw 1 [h3]
      rw [← smul_sub]
      congr 1
      push_cast
      rw [sub_smul, one_smul]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [h1, norm_sq_sum_smul_of_orthonormal hu, mul_pow, ← b.sum_sq_norm_inner_right c,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [norm_mul, mul_pow, mul_comm, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ht k) 2) (sq_nonneg _)
  refine ⟨fun i ↦ V (EuclideanSpace.single i 1), ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    change ⟪∑ k, _, ∑ k, _⟫_ℂ = _
    rw [hu.inner_sum]
    have h1 := b.sum_inner_mul_inner (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (h1.trans ?_)
    · rw [inner_conj_symm]
    · exact ((orthonormal_iff_ite.1 (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := ι))) i j)
  · refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    rw [hT]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · have h1 := hVT (EuclideanSpace.single i 1)
    have h2 := hTx (EuclideanSpace.single i 1)
    have h3 : ∑ j, (EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ ι) j • x j = x i := by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
      simp
    rw [h3] at h2
    have h4 : ‖(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ ι)‖ = 1 := by simp
    rw [h4, mul_one] at h1 h2
    calc _ = ‖(V (EuclideanSpace.single i 1) - T (EuclideanSpace.single i 1)) +
          (T (EuclideanSpace.single i 1) - x i)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)

end LGT

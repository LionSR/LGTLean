/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AlgebraEntropyLower

/-!
# Expectation values in a state and in its spectral decomposition

Let `ψ_y` be a square-summable family of vectors with the density operator `ρ`, let `u_i` be the
eigenvectors of `ρ` and `p_i > 0` the eigenvalues. For a bounded operator `O`

`∑_i p_i ⟨u_i, O u_i⟩ = ∑_y ⟨ψ_y, O ψ_y⟩`

(`LGT.IsEigenfamily.hasSum_expectation`): both are the trace of `ρ O`.
-/

open scoped InnerProductSpace

noncomputable section

namespace LGT

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] {Y : Type*}
  {ψ : Y → 𝓗} {ι : Type*} {u : ι → 𝓗} {p : ι → ℝ}

/-- If `∑_y ‖ψ_y‖² < ∞`, then `∑_y ⟨ψ_y, O ψ_y⟩` converges absolutely for every bounded operator
`O`. -/
theorem summable_inner_of_summable (hψ : Summable fun y ↦ ‖ψ y‖ ^ 2) (O : 𝓗 →L[ℂ] 𝓗) :
    Summable fun y ↦ ⟪ψ y, O (ψ y)⟫_ℂ := by
  refine Summable.of_norm_bounded (hψ.mul_left ‖O‖) fun y ↦ ?_
  calc _ ≤ ‖ψ y‖ * ‖O (ψ y)‖ := norm_inner_le_norm _ _
    _ ≤ ‖ψ y‖ * (‖O‖ * ‖ψ y‖) := by gcongr; exact O.le_opNorm _
    _ = _ := by ring

/-- **The expectation value of a bounded operator `O`** in the eigenvectors `u_i` of the density
operator of a square-summable family `ψ_y`: `∑_i p_i ⟨u_i, O u_i⟩ = ∑_y ⟨ψ_y, O ψ_y⟩`. -/
theorem IsEigenfamily.hasSum_expectation (h : IsEigenfamily ψ u p)
    (hψ : Summable fun y ↦ ‖ψ y‖ ^ 2) (O : 𝓗 →L[ℂ] 𝓗) :
    HasSum (fun i ↦ (p i : ℂ) * ⟪u i, O (u i)⟫_ℂ) (∑' y, ⟪ψ y, O (ψ y)⟫_ℂ) := by
  -- the double sum
  set f : Y × ι → ℂ := fun q ↦ ⟪u q.2, ψ q.1⟫_ℂ * ⟪ψ q.1, O (u q.2)⟫_ℂ with hf
  have h1 : ∀ {χ : Y → 𝓗}, Summable (fun y ↦ ‖χ y‖ ^ 2) →
      Summable fun q : Y × ι ↦ ‖⟪u q.2, χ q.1⟫_ℂ‖ ^ 2 := fun {χ} hχ ↦ by
    refine (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).2
      ⟨fun y ↦ h.orthonormal.inner_products_summable (x := χ y), ?_⟩
    exact hχ.of_nonneg_of_le (fun y ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
      fun y ↦ h.orthonormal.tsum_inner_products_le (x := χ y)
  have h2 : Summable fun y ↦ ‖ContinuousLinearMap.adjoint O (ψ y)‖ ^ 2 := by
    refine (hψ.mul_left (‖ContinuousLinearMap.adjoint O‖ ^ 2)).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) fun y ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
  have hfS : Summable f := by
    refine Summable.of_norm_bounded ((h1 hψ).add (h1 h2)) fun q ↦ ?_
    have h3 : ‖⟪ψ q.1, O (u q.2)⟫_ℂ‖ = ‖⟪u q.2, ContinuousLinearMap.adjoint O (ψ q.1)⟫_ℂ‖ := by
      rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
    rw [hf, norm_mul, h3]
    nlinarith [sq_nonneg (‖⟪u q.2, ψ q.1⟫_ℂ‖ - ‖⟪u q.2, ContinuousLinearMap.adjoint O (ψ q.1)⟫_ℂ‖),
      sq_nonneg ‖⟪u q.2, ψ q.1⟫_ℂ‖, sq_nonneg ‖⟪u q.2, ContinuousLinearMap.adjoint O (ψ q.1)⟫_ℂ‖]
  have h4 : ∀ y, HasSum (fun i ↦ f (y, i)) ⟪ψ y, O (ψ y)⟫_ℂ := fun y ↦ by
    refine (((h.hasSum_smul hψ y).mapL O).mapL (innerSL ℂ (ψ y))).congr_fun fun i ↦ ?_
    rw [map_smul, innerSL_apply_apply, inner_smul_right]
  have h5 : ∀ i, HasSum (fun y ↦ f (y, i)) ((p i : ℂ) * ⟪u i, O (u i)⟫_ℂ) := fun i ↦ by
    have h6 := hasSum_densityOperator_inner hψ (u i) (O (u i))
    have h7 : ⟪u i, densityOperator ψ (O (u i))⟫_ℂ = (p i : ℂ) * ⟪u i, O (u i)⟫_ℂ := by
      have h8 := (isPositive_densityOperator hψ).isSymmetric (u i) (O (u i))
      change ⟪densityOperator ψ (u i), O (u i)⟫_ℂ = ⟪u i, densityOperator ψ (O (u i))⟫_ℂ at h8
      rw [← h8, h.apply_eq, inner_smul_left, Complex.conj_ofReal]
    rwa [h7] at h6
  have h6 := hfS.hasSum
  have h7 := h6.prod_fiberwise h4
  rw [h7.tsum_eq]
  exact ((Equiv.prodComm ι Y).hasSum_iff.2 h6).prod_fiberwise h5

end LGT

end

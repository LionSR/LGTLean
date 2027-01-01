/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.KernelOperator
import LGTLean.Net.SectorTrial

/-!
# The mutual information of a symmetric Gibbs state

Let `ρ = ∑_κ p_κ |ψ_κ⟩⟨ψ_κ|` be the Gibbs state of `H = u_X + u_Y + S_X ⊗ 1 + 1 ⊗ S_Y + C` on a
subspace `𝓥` of `ℓ²(Y × X)` that is given by a symmetry: `Φ` belongs to `𝓥` if and only if its
operator `C_Φ` on `ℓ²(X ⊕ Y)` (`LGT.kernelOp`) commutes with a set `𝒢` of operators, and `Φ` is
fixed by a set `𝓡` of operators on `X`. For gauge transformations `U ⊗ V`, `𝒢` consists of the
operators `U ⊕ V̄`. Let `ℓ²(X ⊕ Y) = ⨁_k ℂ^{d_k} ⊗ ℓ²(M_k)` be the sectors of `𝒢`, and `P_k` the
probability of the sector `k` in the state of `X`. Then

`S(ρ_X) + S(ρ_Y) ≤ S(ρ) + 2 β ‖C‖ + ∑_k (η(P_k) + 2 P_k log d_k)`, `η t = -t log t`

(`LGT.IsThermalFamily.marginalEntropy_add_le_of_symmetry`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody
open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace LGT

/-! ### Eigenvectors of density operators under isometries -/

section Transfer

variable {𝓗 𝓗' : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  [NormedAddCommGroup 𝓗'] [InnerProductSpace ℂ 𝓗'] [CompleteSpace 𝓗'] {Q Q' ι : Type*}
  (L : 𝓗' →ₗᵢ[ℂ] 𝓗) {χ : Q → 𝓗} {χ' : Q' → 𝓗'} {j : Q' → Q}

theorem inner_adjoint_isometry (x : 𝓗') (y : 𝓗) :
    ⟪x, ContinuousLinearMap.adjoint L.toContinuousLinearMap y⟫_ℂ = ⟪L x, y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem adjoint_isometry_inner (x : 𝓗') (y : 𝓗) :
    ⟪ContinuousLinearMap.adjoint L.toContinuousLinearMap y, x⟫_ℂ = ⟪y, L x⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem adjoint_isometry_apply_self (x : 𝓗') :
    ContinuousLinearMap.adjoint L.toContinuousLinearMap (L x) = x :=
  ext_inner_left ℂ fun y ↦ by rw [inner_adjoint_isometry, L.inner_map_map]

/-- The density operator of the images of the vectors under an isometry. -/
theorem densityOperator_isometry (hj : Function.Injective j) (hχ : ∀ q, χ (j q) = L (χ' q))
    (h0 : ∀ q ∉ Set.range j, χ q = 0) (hs : Summable fun q ↦ ‖χ q‖ ^ 2) (x : 𝓗) :
    densityOperator χ x =
      L (densityOperator χ' (ContinuousLinearMap.adjoint L.toContinuousLinearMap x)) := by
  have hs' : Summable fun q ↦ ‖χ' q‖ ^ 2 :=
    (hs.comp_injective hj).congr fun q ↦ by simp [hχ]
  refine ext_inner_left ℂ fun y ↦ ?_
  have h1 := hasSum_densityOperator_inner hs y x
  rw [← hj.hasSum_iff fun q hq ↦ by rw [h0 q hq, inner_zero_right, zero_mul]] at h1
  rw [← adjoint_isometry_inner]
  refine h1.unique ((hasSum_densityOperator_inner hs' _ _).congr_fun fun q ↦ ?_)
  rw [adjoint_isometry_inner, inner_adjoint_isometry, ← hχ]
  rfl

/-- **Eigenvectors of a density operator that lives on a part of the space.** -/
theorem IsEigenfamily.of_isometry (hj : Function.Injective j) (hχ : ∀ q, χ (j q) = L (χ' q))
    (h0 : ∀ q ∉ Set.range j, χ q = 0) (hs : Summable fun q ↦ ‖χ q‖ ^ 2) {u : ι → 𝓗} {a : ι → ℝ}
    (hu : IsEigenfamily χ u a) :
    (∀ i, L (ContinuousLinearMap.adjoint L.toContinuousLinearMap (u i)) = u i) ∧
    IsEigenfamily χ' (fun i ↦ ContinuousLinearMap.adjoint L.toContinuousLinearMap (u i)) a := by
  have hρ := densityOperator_isometry L hj hχ h0 hs
  set A := ContinuousLinearMap.adjoint L.toContinuousLinearMap with hA
  have h1 : ∀ i, L (A (u i)) = u i := fun i ↦ by
    have ha : (a i : ℂ) ≠ 0 := by exact_mod_cast (hu.pos i).ne'
    have h2 : u i = L ((a i : ℂ)⁻¹ • densityOperator χ' (A (u i))) := by
      rw [map_smul, ← hρ, hu.apply_eq, smul_smul, inv_mul_cancel₀ ha, one_smul]
    rw [h2, adjoint_isometry_apply_self]
  refine ⟨h1, ⟨?_, hu.pos, fun i ↦ ?_, fun x hx ↦ ?_⟩⟩
  · classical
    have h3 := hu.orthonormal
    rw [orthonormal_iff_ite] at h3 ⊢
    intro i i'
    rw [adjoint_isometry_inner, h1, h3]
  · refine L.injective ?_
    rw [← hρ, hu.apply_eq, map_smul, h1]
  · refine L.injective ?_
    have h2 := hu.apply_eq_zero (L x) fun i ↦ by rw [← h1 i, L.inner_map_map, hx]
    rwa [hρ, adjoint_isometry_apply_self, ← map_zero L] at h2

theorem inner_star_star {Y : Type*} (f g : ℓ²(Y, ℂ)) : ⟪star f, star g⟫_ℂ = ⟪g, f⟫_ℂ := by
  refine (lp.hasSum_inner (𝕜 := ℂ) _ _).unique
    ((lp.hasSum_inner (𝕜 := ℂ) g f).congr_fun fun y ↦ ?_)
  rw [RCLike.inner_apply, RCLike.inner_apply]
  change star (g y) * star (star (f y)) = f y * star (g y)
  rw [star_star, mul_comm]

theorem densityOperator_star {Y : Type*} {χ : Q → ℓ²(Y, ℂ)} (hs : Summable fun q ↦ ‖χ q‖ ^ 2)
    (x : ℓ²(Y, ℂ)) :
    densityOperator (fun q ↦ star (χ q)) x = star (densityOperator χ (star x)) := by
  refine ext_inner_left ℂ fun y ↦ ?_
  have hs' : Summable fun q ↦ ‖star (χ q)‖ ^ 2 := by simpa only [norm_star] using hs
  have h1 := hasSum_densityOperator_inner hs (star x) (star y)
  have h2 : ⟪y, star (densityOperator χ (star x))⟫_ℂ = ⟪star x, densityOperator χ (star y)⟫_ℂ := by
    conv_lhs => rw [← star_star y]
    rw [inner_star_star]
    exact (isPositive_densityOperator hs).isSymmetric _ _
  rw [h2]
  refine (hasSum_densityOperator_inner hs' y x).unique (h1.congr_fun fun q ↦ ?_)
  conv_lhs => rw [← star_star y, ← star_star x]
  rw [inner_star_star, inner_star_star, mul_comm]

/-- The complex conjugates of the eigenvectors. -/
theorem IsEigenfamily.star {Y : Type*} {χ : Q → ℓ²(Y, ℂ)} (hs : Summable fun q ↦ ‖χ q‖ ^ 2)
    {u : ι → ℓ²(Y, ℂ)} {a : ι → ℝ} (hu : IsEigenfamily χ u a) :
    IsEigenfamily (fun q ↦ star (χ q)) (fun i ↦ star (u i)) a := by
  refine ⟨?_, hu.pos, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · classical
    have h3 := hu.orthonormal
    rw [orthonormal_iff_ite] at h3 ⊢
    intro i i'
    rw [inner_star_star, h3]
    simp only [eq_comm]
  · rw [densityOperator_star hs, star_star, hu.apply_eq, star_smul]
    simp
  · rw [densityOperator_star hs, hu.apply_eq_zero _ fun i ↦ ?_, star_zero]
    have h1 := hx i
    rw [← star_star x, inner_star_star] at h1
    rw [← inner_conj_symm, h1, map_zero]

end Transfer

/-! ### The theorem -/

section Symmetric

variable {X Y Z η : Type*} (e : Z ≃ Y × X) {ψ : η → ℓ²(Z, ℂ)} {p : η → ℝ}

theorem rangeFamily_kernelOp_inr (y : Y) (κ : η) :
    rangeFamily (fun κ ↦ kernelOp e (ψ κ)) p (.inr y, κ) = inlL2 (marginalFamily e ψ p (y, κ)) := by
  rw [rangeFamily, kernelOp_ketL2, marginalFamily, map_smul]

theorem rangeFamily_kernelOp_inl (x : X) (κ : η) :
    rangeFamily (fun κ ↦ kernelOp e (ψ κ)) p (.inl x, κ) = 0 := by
  rw [rangeFamily, kernelOp_ketL2_inl, smul_zero]

theorem rangeFamily_adjoint_kernelOp_inl (x : X) (κ : η) :
    rangeFamily (fun κ ↦ ContinuousLinearMap.adjoint (kernelOp e (ψ κ))) p (.inl x, κ) =
      inrL2 (star (marginalFamily (e.trans (Equiv.prodComm Y X)) ψ p (x, κ))) := by
  rw [rangeFamily, adjoint_kernelOp_ketL2, marginalFamily, star_smul, map_smul]
  simp

theorem rangeFamily_adjoint_kernelOp_inr (y : Y) (κ : η) :
    rangeFamily (fun κ ↦ ContinuousLinearMap.adjoint (kernelOp e (ψ κ))) p (.inr y, κ) = 0 := by
  rw [rangeFamily, adjoint_kernelOp_ketL2_inr, smul_zero]

omit e in
theorem hasSum_of_inr {F : (X ⊕ Y) × η → ℝ} (h0 : ∀ x κ, F (.inl x, κ) = 0) {t : ℝ}
    (h : HasSum (fun q : Y × η ↦ F (.inr q.1, q.2)) t) : HasSum F t := by
  have hj : Function.Injective fun q : Y × η ↦ ((Sum.inr q.1 : X ⊕ Y), q.2) := fun q q' h ↦ by
    simpa [Prod.ext_iff] using h
  refine (hj.hasSum_iff ?_).1 h
  rintro ⟨x | y, κ⟩ h
  · exact h0 x κ
  · exact (h ⟨(y, κ), rfl⟩).elim

omit e in
theorem hasSum_of_inl {F : (X ⊕ Y) × η → ℝ} (h0 : ∀ y κ, F (.inr y, κ) = 0) {t : ℝ}
    (h : HasSum (fun q : X × η ↦ F (.inl q.1, q.2)) t) : HasSum F t := by
  have hj : Function.Injective fun q : X × η ↦ ((Sum.inl q.1 : X ⊕ Y), q.2) := fun q q' h ↦ by
    simpa [Prod.ext_iff] using h
  refine (hj.hasSum_iff ?_).1 h
  rintro ⟨x | y, κ⟩ h
  · exact (h ⟨(x, κ), rfl⟩).elim
  · exact h0 y κ

variable (hp : ∀ κ, 0 ≤ p κ) (hψ : ∀ κ, ‖ψ κ‖ = 1) (hp1 : HasSum p 1)

include hp hψ hp1

theorem hasSum_rangeFamily_kernelOp :
    HasSum (fun q ↦ ‖rangeFamily (fun κ ↦ kernelOp e (ψ κ)) p q‖ ^ 2) 1 := by
  refine hasSum_of_inr (fun x κ ↦ ?_)
    ((hasSum_norm_sq_marginalFamily e hp hψ hp1).congr_fun fun q ↦ ?_)
  · rw [rangeFamily_kernelOp_inl, norm_zero, zero_pow two_ne_zero]
  · rw [rangeFamily_kernelOp_inr, LinearIsometry.norm_map]

theorem hasSum_rangeFamily_adjoint_kernelOp : HasSum (fun q ↦
    ‖rangeFamily (fun κ ↦ ContinuousLinearMap.adjoint (kernelOp e (ψ κ))) p q‖ ^ 2) 1 := by
  refine hasSum_of_inl (fun x κ ↦ ?_) ((hasSum_norm_sq_marginalFamily
    (e.trans (Equiv.prodComm Y X)) hp hψ hp1).congr_fun fun q ↦ ?_)
  · rw [rangeFamily_adjoint_kernelOp_inr, norm_zero, zero_pow two_ne_zero]
  · rw [rangeFamily_adjoint_kernelOp_inl, LinearIsometry.norm_map, norm_star]

omit hp hψ hp1

variable {uX : X → ℝ} {uY : Y → ℝ}
  {SX : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {SY : ℓ²(Y, ℂ) →L[ℂ] ℓ²(Y, ℂ)} {C : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}
  {β : ℝ} {lam : η → ℝ} {z : ℝ} {K : Type*} {d : K → ℕ} {M : K → Type*}
  {𝒢 : Set (ℓ²(X ⊕ Y, ℂ) →L[ℂ] ℓ²(X ⊕ Y, ℂ))} {𝓡 : Set (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))}
  {J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] ℓ²(X ⊕ Y, ℂ)}

variable (ψ p J) in
/-- **The probability of the sector `k`** in the state of the part `X`. -/
def symmetryWeight (k : K) : ℝ := sectorWeight J (rangeFamily (fun κ ↦ kernelOp e (ψ κ)) p) k

/-- **The mutual information of a symmetric Gibbs state.** -/
theorem IsThermalFamily.marginalEntropy_add_le_of_symmetry
    (h : IsThermalFamily (fun z ↦ uX (e z).2 + uY (e z).1)
      (ampliation e SX + ampliation (e.trans (Equiv.prodComm Y X)) SY + C) β ψ lam p z)
    (hX : ∀ x, 0 ≤ uX x) (hY : ∀ y, 0 ≤ uY y)
    (hT : IsSelfAdjoint (ampliation e SX + ampliation (e.trans (Equiv.prodComm Y X)) SY + C))
    (hβ : 0 < β) (h𝒢 : ∀ g ∈ 𝒢, star g ∈ 𝒢) (hJ : IsSymmetrySectors 𝒢 J)
    (hC : ∀ κ, ∀ g ∈ 𝒢, Commute g (kernelOp e (ψ κ)))
    (hR : ∀ κ, ∀ U ∈ 𝓡, ampliation e U (ψ κ) = ψ κ)
    (hspan : ∀ Φ, (∀ g ∈ 𝒢, Commute g (kernelOp e Φ)) → (∀ U ∈ 𝓡, ampliation e U Φ = Φ) →
      HasSum (fun κ ↦ ‖⟪ψ κ, Φ⟫_ℂ‖ ^ 2) (‖Φ‖ ^ 2)) :
    marginalEntropy e ψ p + marginalEntropy (e.trans (Equiv.prodComm Y X)) ψ p ≤
      ∑' κ, ENNReal.ofReal (Real.negMulLog (p κ)) + ENNReal.ofReal (2 * β * ‖C‖) +
        ∑' k, (ENNReal.ofReal (Real.negMulLog (symmetryWeight e ψ p J k)) +
          2 * ENNReal.ofReal (symmetryWeight e ψ p J k * Real.log (d k))) := by
  classical
  have hp0 := fun k ↦ (h.weight_pos k).le
  have hψ1 := h.orthonormal.1
  have hJ' := hJ.toIsSectorSum
  set T : η → _ := fun κ ↦ kernelOp e (ψ κ) with hTdef
  set T' : η → _ := fun κ ↦ ContinuousLinearMap.adjoint (T κ) with hT'def
  have hX1 := hasSum_rangeFamily_kernelOp e hp0 hψ1 h.hasSum
  have hY1 := hasSum_rangeFamily_adjoint_kernelOp e hp0 hψ1 h.hasSum
  have hC' : ∀ κ, ∀ g ∈ 𝒢, Commute g (T' κ) := fun κ ↦ commute_star_of_commute h𝒢 (hC κ)
  have hρX : IsSectorial J (densityOperator (rangeFamily T p)) := (hJ.isSectorial_iff _).2
    fun g hg ↦ commute_densityOperator_rangeFamily hX1.summable (fun κ ↦ hC κ g hg)
      fun κ ↦ hC' κ g hg
  have hρY : IsSectorial J (densityOperator (rangeFamily T' p)) := (hJ.isSectorial_iff _).2
    fun g hg ↦ commute_densityOperator_rangeFamily hY1.summable (fun κ ↦ hC' κ g hg)
      fun κ ↦ by
        change Commute g (ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint (T κ)))
        rw [ContinuousLinearMap.adjoint_adjoint]
        exact hC κ g hg
  choose ι x a hx using fun k ↦
    exists_isEigenfamily (hJ'.hasSum_sectorWeight hX1 k).summable
  choose ι' y b hy using fun k ↦
    exists_isEigenfamily (hJ'.hasSum_sectorWeight hY1 k).summable
  have ha := fun k ↦ (hx k).hasSum_eigenvalues (hJ'.hasSum_sectorWeight hX1 k)
  have hb := fun k ↦ (hy k).hasSum_eigenvalues (hJ'.hasSum_sectorWeight hY1 k)
  have hw : ∀ k, sectorWeight J (rangeFamily T' p) k = symmetryWeight e ψ p J k := fun k ↦
    sectorWeight_rangeFamily_adjoint hJ' hp0 (fun κ ↦ (hJ.isSectorial_iff _).2 (hC κ)) hX1 hY1 k
  -- the eigenvectors of the first part
  have hu := (hJ'.isEigenfamily hX1.summable hρX hx).of_isometry (inlL2 (X := X) (Y := Y))
    (χ' := marginalFamily e ψ p) (j := fun q : Y × η ↦ ((Sum.inr q.1 : X ⊕ Y), q.2))
    (fun q q' h ↦ by simpa [Prod.ext_iff] using h)
    (fun q ↦ rangeFamily_kernelOp_inr e q.1 q.2) (by
      rintro ⟨x | y, κ⟩ h
      · exact rangeFamily_kernelOp_inl e x κ
      · exact (h ⟨(y, κ), rfl⟩).elim) hX1.summable
  -- the eigenvectors of the second part
  have hv := (hJ'.isEigenfamily hY1.summable hρY hy).of_isometry (inrL2 (X := X) (Y := Y))
    (χ' := fun q ↦ star (marginalFamily (e.trans (Equiv.prodComm Y X)) ψ p q))
    (j := fun q : X × η ↦ ((Sum.inl q.1 : X ⊕ Y), q.2))
    (fun q q' h ↦ by simpa [Prod.ext_iff] using h)
    (fun q ↦ rangeFamily_adjoint_kernelOp_inl e q.1 q.2) (by
      rintro ⟨x | y, κ⟩ h
      · exact (h ⟨(x, κ), rfl⟩).elim
      · exact rangeFamily_adjoint_kernelOp_inr e y κ) hY1.summable
  have hYm := (hasSum_norm_sq_marginalFamily (e.trans (Equiv.prodComm Y X)) hp0 hψ1
    h.hasSum).summable
  have hv' := hv.2.star (by simpa only [norm_star] using hYm)
  simp only [star_star] at hv'
  have hXm := (hasSum_norm_sq_marginalFamily e hp0 hψ1 h.hasSum).summable
  refine h.marginalEntropy_add_le_of_pairs e hX hY hT hβ hJ'.pos hu.2 hv' ha
    (fun k ↦ hw k ▸ hb k) fun k s t ↦ ?_
  -- the trial vectors belong to the subspace
  set vv : Fin (d k) → ℓ²(Y, ℂ) := fun α ↦ star (ContinuousLinearMap.adjoint
    (inrL2 (X := X) (Y := Y)).toContinuousLinearMap (J ⟨k, α⟩ (y k t))) with hvv
  set uu : Fin (d k) → ℓ²(X, ℂ) := fun α ↦ ContinuousLinearMap.adjoint
    (inlL2 (X := X) (Y := Y)).toContinuousLinearMap (J ⟨k, α⟩ (x k s)) with huu
  have hnorm : ‖pairVector e vv uu‖ = 1 := by
    have h1 := inner_pairVector e vv uu vv uu
    have h2 : Orthonormal ℂ uu := hu.2.orthonormal.comp (fun α : Fin (d k) ↦
      (⟨k, α, s⟩ : Σ k, Fin (d k) × ι k)) fun α β h1 ↦ by simpa using h1
    have h3 : Orthonormal ℂ vv := hv'.orthonormal.comp (fun α : Fin (d k) ↦
      (⟨k, α, t⟩ : Σ k, Fin (d k) × ι' k)) fun α β h1 ↦ by simpa using h1
    have h4 : (d k : ℂ) ≠ 0 := by exact_mod_cast (hJ'.pos k).ne'
    simp only [orthonormal_iff_ite.1 h2, orthonormal_iff_ite.1 h3, inv_sqrt_mul_inv_sqrt, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1
    rw [one_div, inv_mul_cancel₀ h4, inner_self_eq_norm_sq_to_K] at h1
    have h5 : ‖pairVector e vv uu‖ ^ 2 = 1 := RCLike.ofReal_injective (K := ℂ) (by
      rw [RCLike.ofReal_pow, RCLike.ofReal_one]
      exact h1)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h5
  have h1 := hspan (pairVector e vv uu) ?_ ?_
  · rwa [hnorm, one_pow] at h1
  · refine (hJ.isSectorial_iff _).1 fun k' ↦ ?_
    have h2 : ∀ f, kernelOp e (pairVector e vv uu) f = ((√(d k : ℝ) : ℝ) : ℂ)⁻¹ •
        ∑ α, ⟪J ⟨k, α⟩ (y k t), f⟫_ℂ • J ⟨k, α⟩ (x k s) := fun f ↦ by
      rw [pairVector, kernelOp_smul, kernelOp_sum, smul_apply, sum_apply]
      refine congrArg _ (Finset.sum_congr rfl fun α _ ↦ ?_)
      rw [hvv, kernelOp_tensorL2]
      exact congrArg₂ (fun a b ↦ ⟪a, f⟫_ℂ • b) (hv.1 ⟨k, α, t⟩) (hu.1 ⟨k, α, s⟩)
    by_cases hk : k' = k
    · subst hk
      refine ⟨((√(d k' : ℝ) : ℝ) : ℂ)⁻¹ • InnerProductSpace.rankOne ℂ (x k' s) (y k' t),
        fun β f ↦ ?_⟩
      rw [h2, Finset.sum_eq_single β]
      · rw [LinearIsometry.inner_map_map, smul_apply, InnerProductSpace.rankOne_apply,
          map_smul, map_smul]
      · exact fun α _ hα ↦ by
          rw [hJ'.inner_eq_zero _ _ fun h' ↦ hα (by simpa using h'), zero_smul]
      · exact fun h' ↦ (h' (Finset.mem_univ _)).elim
    · refine ⟨0, fun β f ↦ ?_⟩
      rw [h2, Finset.sum_eq_zero fun α _ ↦ by
        rw [hJ'.inner_eq_zero _ _ fun h' ↦ hk (congrArg Sigma.fst h').symm, zero_smul], smul_zero]
      simp
  · intro U hU
    have h2 : ∀ q, U (marginalFamily e ψ p q) = marginalFamily e ψ p q := fun q ↦ by
      rw [marginalFamily, map_smul, ← sliceL2_ampliation, hR _ U hU]
    have h3 : ∀ f, U (densityOperator (marginalFamily e ψ p) f) =
        densityOperator (marginalFamily e ψ p) f := fun f ↦ by
      have h4 := (hasSum_densityOperator hXm).mapL (ContinuousLinearMap.apply ℂ _ f)
      refine (h4.mapL U).unique (h4.congr_fun fun q ↦ ?_)
      rw [ContinuousLinearMap.apply_apply]
      rw [InnerProductSpace.rankOne_apply, map_smul, h2]
    have h4 : ∀ α, U (uu α) = uu α := fun α ↦ by
      have h5 := hu.2.apply_eq ⟨k, α, s⟩
      have h6 := hu.2.pos ⟨k, α, s⟩
      have h7 : uu α = (((a k s / d k : ℝ) : ℂ))⁻¹ •
          densityOperator (marginalFamily e ψ p) (uu α) := by
        have h8 : densityOperator (marginalFamily e ψ p) (uu α) =
          ((a k s / d k : ℝ) : ℂ) • uu α := h5
        rw [h8, smul_smul, inv_mul_cancel₀ (by exact_mod_cast h6.ne'), one_smul]
      rw [h7, map_smul, h3]
    rw [pairVector, map_smul, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun α _ ↦ ?_)
    refine ext_sliceL2 e fun y ↦ ?_
    rw [sliceL2_ampliation, sliceL2_tensorL2, map_smul, h4]

end Symmetric

end LGT

end

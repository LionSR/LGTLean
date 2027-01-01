/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SquareRootDistance
import LGTLean.Reduction.ThermalExchange

/-!
# The mean of a commutator with a conserved operator

Let `ρ` be the Gibbs state of `H = u + T` on a closed subspace (`LGT.IsThermalFamily`), and let `S`
be a bounded operator, not necessarily unitary or self-adjoint, that commutes with `T` and does not
change `u`. If `S` and its adjoint preserve the subspace, then `ρ(S O) = ρ(O S)` for every bounded
operator `O` (`LGT.IsThermalFamily.hasSum_commutator`). For the generators `S` of a continuous
symmetry these are the relations between the correlations of a multiplet.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace IsThermalFamily

variable {Z η : Type*} {u : Z → ℝ} {T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {β : ℝ} {ψ : η → ℓ²(Z, ℂ)}
  {lam p : η → ℝ} {z : ℝ} {S : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}

/-- **The matrix elements of a conserved operator** between eigenvectors of different energies
vanish. -/
theorem inner_conserved_eq_zero (h : IsThermalFamily u T β ψ lam p z) (hT : IsSelfAdjoint T)
    (hST : Commute S T) (hSu : ∀ x y, S (ketL2 y) x ≠ 0 → u x = u y) {k j : η}
    (hkj : lam k ≠ lam j) : ⟪ψ k, S (ψ j)⟫_ℂ = 0 := by
  have heig : ∀ x, u x * S (ψ j) x + T (S (ψ j)) x = lam j * S (ψ j) x := fun x ↦ by
    set χ := (lam j : ℂ) • ψ j - T (ψ j) with hχ
    have h1 : ∀ y, χ y = u y * ψ j y := fun y ↦ by
      have h2 := h.eigen j y
      change (lam j : ℂ) * ψ j y - T (ψ j) y = _
      linear_combination -h2
    have h3 : S χ x = u x * S (ψ j) x := by
      refine (hasSum_apply_ketL2 S χ x).unique (((hasSum_apply_ketL2 S (ψ j) x).mul_left
        (u x : ℂ)).congr_fun
        fun y ↦ ?_)
      rw [h1]
      by_cases h4 : S (ketL2 y) x = 0
      · rw [h4, mul_zero, mul_zero, mul_zero]
      · rw [hSu x y h4]
        ring
    have h4 : S χ x = lam j * S (ψ j) x - T (S (ψ j)) x := by
      rw [hχ, map_sub, map_smul]
      have h5 : S (T (ψ j)) = T (S (ψ j)) := DFunLike.congr_fun hST.eq (ψ j)
      rw [h5]
      rfl
    linear_combination -h3 + h4
  have h1 : ⟪(lam k : ℂ) • ψ k - T (ψ k), S (ψ j)⟫_ℂ =
      ⟪ψ k, (lam j : ℂ) • S (ψ j) - T (S (ψ j))⟫_ℂ := by
    refine (lp.hasSum_inner (𝕜 := ℂ) _ _).unique
      ((lp.hasSum_inner (𝕜 := ℂ) (ψ k) ((lam j : ℂ) • S (ψ j) - T (S (ψ j)))).congr_fun
        fun x ↦ ?_)
    have h2 : ((lam k : ℂ) • ψ k - T (ψ k)) x = u x * ψ k x := by
      change (lam k : ℂ) * ψ k x - T (ψ k) x = _
      linear_combination -h.eigen k x
    have h3 : ((lam j : ℂ) • S (ψ j) - T (S (ψ j))) x = u x * S (ψ j) x := by
      change (lam j : ℂ) * S (ψ j) x - T (S (ψ j)) x = _
      linear_combination -heig x
    rw [h2, h3, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  have h2 : ⟪T (ψ k), S (ψ j)⟫_ℂ = ⟪ψ k, T (S (ψ j))⟫_ℂ := hT.isSymmetric _ _
  rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h2, Complex.conj_ofReal,
    sub_left_inj] at h1
  by_contra h0
  exact hkj (by exact_mod_cast mul_right_cancel₀ h0 h1)

/-- **The mean of a bounded operator converges.** -/
theorem summable_mean (h : IsThermalFamily u T β ψ lam p z) (O : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) :
    Summable fun k ↦ (p k : ℂ) * ⟪ψ k, O (ψ k)⟫_ℂ :=
  Summable.of_norm_bounded (h.hasSum.summable.mul_right ‖O‖) fun k ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h.weight_pos k).le]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (h.weight_pos k).le
    have h1 := O.le_opNorm (ψ k)
    rw [h.orthonormal.1, mul_one] at h1
    rwa [h.orthonormal.1, one_mul]

/-- The double sum over the eigenvectors in the mean of a product converges absolutely. -/
theorem summable_product (h : IsThermalFamily u T β ψ lam p z) (S O : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) :
    Summable fun kj : η × η ↦
      (p kj.1 : ℂ) * (⟪ψ kj.1, S (ψ kj.2)⟫_ℂ * ⟪ψ kj.2, O (ψ kj.1)⟫_ℂ) := by
  have hsq : ∀ (X : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) k, Summable (fun j ↦ ‖⟪ψ j, X (ψ k)⟫_ℂ‖ ^ 2) ∧
      ∑' j, ‖⟪ψ j, X (ψ k)⟫_ℂ‖ ^ 2 ≤ ‖X‖ ^ 2 := fun X k ↦ by
    refine ⟨h.orthonormal.inner_products_summable _,
      (h.orthonormal.tsum_inner_products_le (x := X (ψ k))).trans ?_⟩
    have h1 := X.le_opNorm (ψ k)
    rw [h.orthonormal.1, mul_one] at h1
    gcongr
  set B : η × η → ℝ := fun kj ↦ p kj.1 *
    (‖⟪ψ kj.2, star S (ψ kj.1)⟫_ℂ‖ ^ 2 + ‖⟪ψ kj.2, O (ψ kj.1)⟫_ℂ‖ ^ 2) with hB
  have hB0 : ∀ kj, 0 ≤ B kj := fun kj ↦ mul_nonneg (h.weight_pos _).le (by positivity)
  have hrow : ∀ k, Summable fun j ↦ B (k, j) := fun k ↦
    ((hsq (star S) k).1.add (hsq O k).1).mul_left (p k)
  have hBs : Summable B := by
    refine (summable_prod_of_nonneg hB0).2 ⟨hrow,
      Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun j ↦ hB0 (k, j)) (fun k ↦ ?_)
        (h.hasSum.summable.mul_right (‖star S‖ ^ 2 + ‖O‖ ^ 2))⟩
    have h1 : ∑' j, B (k, j) = p k * (∑' j, ‖⟪ψ j, star S (ψ k)⟫_ℂ‖ ^ 2 +
        ∑' j, ‖⟪ψ j, O (ψ k)⟫_ℂ‖ ^ 2) := by
      rw [← ((hsq (star S) k).1).tsum_add (hsq O k).1, ← tsum_mul_left]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (add_le_add (hsq _ k).2 (hsq _ k).2) (h.weight_pos k).le
  refine Summable.of_norm_bounded hBs fun kj ↦ ?_
  have h4 : ‖⟪ψ kj.2, star S (ψ kj.1)⟫_ℂ‖ = ‖⟪ψ kj.1, S (ψ kj.2)⟫_ℂ‖ := by
    have h5 : ⟪ψ kj.2, star S (ψ kj.1)⟫_ℂ = ⟪S (ψ kj.2), ψ kj.1⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    rw [h5, ← inner_conj_symm, RCLike.norm_conj]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h.weight_pos _).le, hB]
  beta_reduce
  rw [h4]
  refine mul_le_mul_of_nonneg_left ?_ (h.weight_pos _).le
  nlinarith [sq_nonneg (‖⟪ψ kj.1, S (ψ kj.2)⟫_ℂ‖ - ‖⟪ψ kj.2, O (ψ kj.1)⟫_ℂ‖),
    sq_nonneg ‖⟪ψ kj.1, S (ψ kj.2)⟫_ℂ‖, sq_nonneg ‖⟪ψ kj.2, O (ψ kj.1)⟫_ℂ‖]

/-- **The mean of a commutator with a conserved operator is zero**: `ρ(S O) = ρ(O S)`. -/
theorem hasSum_commutator (h : IsThermalFamily u T β ψ lam p z) (hT : IsSelfAdjoint T)
    {𝓥 : Set ℓ²(Z, ℂ)} (hψ𝓥 : ∀ k, ψ k ∈ 𝓥)
    (hψ : ∀ x ∈ 𝓥, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    (hST : Commute S T) (hSu : ∀ x y, S (ketL2 y) x ≠ 0 → u x = u y)
    (hS𝓥 : ∀ x ∈ 𝓥, S x ∈ 𝓥) (hS𝓥' : ∀ x ∈ 𝓥, star S x ∈ 𝓥)
    (O : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) :
    HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, (S * O - O * S) (ψ k)⟫_ℂ) 0 := by
  -- the terms of the two double sums
  set F : η × η → ℂ := fun kj ↦ (p kj.1 : ℂ) * (⟪ψ kj.1, S (ψ kj.2)⟫_ℂ * ⟪ψ kj.2, O (ψ kj.1)⟫_ℂ)
    with hF
  have hexp : ∀ (y w : ℓ²(Z, ℂ)), y ∈ 𝓥 →
      HasSum (fun j ↦ ⟪w, ψ j⟫_ℂ * ⟪ψ j, y⟫_ℂ) ⟪w, y⟫_ℂ := fun y w hy ↦ by
    have h1 := (h.orthonormal.hasSum_smul_of_hasSum_sq (hψ y hy)).mapL (innerSL ℂ w)
    refine h1.congr_fun fun j ↦ ?_
    rw [innerSL_apply_apply, inner_smul_right, mul_comm]
  have hrow : ∀ k, HasSum (fun j ↦ F (k, j)) ((p k : ℂ) * ⟪ψ k, (S * O) (ψ k)⟫_ℂ) := fun k ↦ by
    have h2 := (Complex.hasSum_conj'.2
      (hexp (star S (ψ k)) (O (ψ k)) (hS𝓥' _ (hψ𝓥 k)))).mul_left (p k : ℂ)
    have h3 : (starRingEnd ℂ) ⟪O (ψ k), star S (ψ k)⟫_ℂ = ⟪ψ k, (S * O) (ψ k)⟫_ℂ := by
      rw [inner_conj_symm]
      exact ContinuousLinearMap.adjoint_inner_left _ _ _
    rw [h3] at h2
    refine h2.congr_fun fun j ↦ ?_
    have h4 : ⟪star S (ψ k), ψ j⟫_ℂ = ⟪ψ k, S (ψ j)⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    rw [map_mul, inner_conj_symm, inner_conj_symm, h4, mul_comm ⟪ψ j, O (ψ k)⟫_ℂ]
  have hcol : ∀ j, HasSum (fun k ↦ F (k, j)) ((p j : ℂ) * ⟪ψ j, (O * S) (ψ j)⟫_ℂ) := fun j ↦ by
    have h1 := (hexp (S (ψ j)) (star O (ψ j)) (hS𝓥 _ (hψ𝓥 j))).mul_left (p j : ℂ)
    have h3 : ⟪star O (ψ j), S (ψ j)⟫_ℂ = ⟪ψ j, (O * S) (ψ j)⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    rw [h3] at h1
    refine h1.congr_fun fun k ↦ ?_
    have h4 : ⟪star O (ψ j), ψ k⟫_ℂ = ⟪ψ j, O (ψ k)⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    rw [h4]
    by_cases hkj : lam k = lam j
    · have h5 : p k = p j := by rw [h.weight_eq, h.weight_eq, hkj]
      change (p k : ℂ) * (_ * _) = _
      rw [h5, mul_comm ⟪ψ k, S (ψ j)⟫_ℂ]
    · change (p k : ℂ) * (⟪ψ k, S (ψ j)⟫_ℂ * _) = _
      rw [h.inner_conserved_eq_zero hT hST hSu hkj, zero_mul, mul_zero, mul_zero, mul_zero]
  have hFs : Summable F := h.summable_product S O
  have h1 := hFs.hasSum.prod_fiberwise hrow
  have h2 := (((Equiv.prodComm η η).hasSum_iff).2 hFs.hasSum).prod_fiberwise hcol
  have h3 := h1.sub h2
  rw [sub_self] at h3
  refine h3.congr_fun fun k ↦ ?_
  rw [_root_.sub_apply, inner_sub_right, mul_sub]

end IsThermalFamily

end LGT

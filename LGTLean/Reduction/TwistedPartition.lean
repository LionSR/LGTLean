/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SquareRootDistance
import LGTLean.Reduction.ThermalMeanEnergy

/-!
# The partition function with an operator inserted

For an orthonormal family `ψ_k` of eigenvectors of `H = u + T` with the eigenvalues `λ_k` and a
bounded operator `Γ`,

`Tr (e^{-β H} Γ) = Σ_k e^{-β λ_k} ⟨ψ_k, Γ ψ_k⟩` (`LGT.twistedPartition`).

If `Σ_k e^{-β λ_k} < ∞` the sum converges (`LGT.IsThermalFamily.summable_twistedPartition`), and for
two complete families it is the same (`LGT.IsThermalFamily.twistedPartition_eq`). For a gauge theory
with a gauge transformation `Γ = Γ(g)` it is the weight of the Polyakov loops `g`.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

variable {Z η η' : Type*}

/-- **The partition function with an operator** `Γ` inserted, `Σ_k e^{-β λ_k} ⟨ψ_k, Γ ψ_k⟩`. -/
def twistedPartition (β : ℝ) (ψ : η → ℓ²(Z, ℂ)) (lam : η → ℝ) (Γ : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) : ℂ :=
  ∑' k, (Real.exp (-(β * lam k)) : ℂ) * ⟪ψ k, Γ (ψ k)⟫_ℂ

namespace IsThermalFamily

variable {u : Z → ℝ} {T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {β : ℝ} {ψ : η → ℓ²(Z, ℂ)} {lam p : η → ℝ}
  {z : ℝ} {ψ' : η' → ℓ²(Z, ℂ)} {lam' p' : η' → ℝ} {z' : ℝ}

theorem exp_eq (h : IsThermalFamily u T β ψ lam p z) (k : η) :
    Real.exp (-(β * lam k)) = z * p k := by
  rw [h.weight_eq, mul_div_cancel₀ _ h.pos.ne']

theorem summable_exp (h : IsThermalFamily u T β ψ lam p z) :
    Summable fun k ↦ Real.exp (-(β * lam k)) := by
  simp only [h.exp_eq]
  exact h.hasSum.summable.mul_left z

theorem norm_inner_apply_le (h : IsThermalFamily u T β ψ lam p z)
    (Γ : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) (k : η) : ‖⟪ψ k, Γ (ψ k)⟫_ℂ‖ ≤ ‖Γ‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  have h1 := Γ.le_opNorm (ψ k)
  rw [h.orthonormal.1, mul_one] at h1
  rwa [h.orthonormal.1, one_mul]

theorem summable_twistedPartition (h : IsThermalFamily u T β ψ lam p z)
    (Γ : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) :
    Summable fun k ↦ (Real.exp (-(β * lam k)) : ℂ) * ⟪ψ k, Γ (ψ k)⟫_ℂ :=
  Summable.of_norm_bounded (h.summable_exp.mul_right ‖Γ‖) fun k ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (h.norm_inner_apply_le Γ k) (Real.exp_pos _).le

/-- The partition function with an operator is at most the partition function times the norm. -/
theorem norm_twistedPartition_le (h : IsThermalFamily u T β ψ lam p z)
    (Γ : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) : ‖twistedPartition β ψ lam Γ‖ ≤ z * ‖Γ‖ := by
  have h1 : HasSum (fun k ↦ Real.exp (-(β * lam k)) * ‖Γ‖) (z * ‖Γ‖) := by
    have h2 := (h.hasSum.mul_left z).mul_right ‖Γ‖
    rw [mul_one] at h2
    exact h2.congr_fun fun k ↦ by rw [h.exp_eq]
  refine tsum_of_norm_bounded h1 fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (h.norm_inner_apply_le Γ k) (Real.exp_pos _).le

/-- The partition function. -/
theorem twistedPartition_one (h : IsThermalFamily u T β ψ lam p z) :
    twistedPartition β ψ lam 1 = z := by
  have h1 : HasSum (fun k ↦ Real.exp (-(β * lam k))) z := by
    have h2 := h.hasSum.mul_left z
    rw [mul_one] at h2
    exact h2.congr_fun fun k ↦ h.exp_eq k
  refine (HasSum.congr_fun (Complex.hasSum_ofReal.2 h1) fun k ↦ ?_).tsum_eq
  have h3 : ⟪ψ k, (1 : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) (ψ k)⟫_ℂ = 1 := by
    change ⟪ψ k, ψ k⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, h.orthonormal.1]
    simp
  rw [h3, mul_one]

/-- The double sum over two families of eigenvectors converges absolutely. -/
theorem summable_overlap (h : IsThermalFamily u T β ψ lam p z)
    (h' : IsThermalFamily u T β ψ' lam' p' z') (Γ : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) :
    Summable fun kj : η × η' ↦ (Real.exp (-(β * lam kj.1)) : ℂ) *
      (⟪ψ kj.1, ψ' kj.2⟫_ℂ * ⟪ψ' kj.2, Γ (ψ kj.1)⟫_ℂ) := by
  have hsq : ∀ x : ℓ²(Z, ℂ), Summable (fun j ↦ ‖⟪ψ' j, x⟫_ℂ‖ ^ 2) ∧
      ∑' j, ‖⟪ψ' j, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x ↦
    ⟨h'.orthonormal.inner_products_summable _, h'.orthonormal.tsum_inner_products_le (x := x)⟩
  set B : η × η' → ℝ := fun kj ↦ Real.exp (-(β * lam kj.1)) *
    (‖⟪ψ' kj.2, ψ kj.1⟫_ℂ‖ ^ 2 + ‖⟪ψ' kj.2, Γ (ψ kj.1)⟫_ℂ‖ ^ 2) with hB
  have hB0 : ∀ kj, 0 ≤ B kj := fun kj ↦ mul_nonneg (Real.exp_pos _).le (by positivity)
  have hrow : ∀ k, Summable fun j ↦ B (k, j) := fun k ↦
    ((hsq (ψ k)).1.add (hsq (Γ (ψ k))).1).mul_left (Real.exp (-(β * lam k)))
  have hBs : Summable B := by
    refine (summable_prod_of_nonneg hB0).2 ⟨hrow,
      Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun j ↦ hB0 (k, j)) (fun k ↦ ?_)
        (h.summable_exp.mul_right (1 + ‖Γ‖ ^ 2))⟩
    have h1 : ∑' j, B (k, j) = Real.exp (-(β * lam k)) * (∑' j, ‖⟪ψ' j, ψ k⟫_ℂ‖ ^ 2 +
        ∑' j, ‖⟪ψ' j, Γ (ψ k)⟫_ℂ‖ ^ 2) := by
      rw [← ((hsq (ψ k)).1).tsum_add (hsq (Γ (ψ k))).1, ← tsum_mul_left]
    rw [h1]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.exp_pos _).le
    · refine (hsq (ψ k)).2.trans_eq ?_
      rw [h.orthonormal.1, one_pow]
    · refine (hsq (Γ (ψ k))).2.trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      have h2 := Γ.le_opNorm (ψ k)
      rwa [h.orthonormal.1, mul_one] at h2
  refine Summable.of_norm_bounded hBs fun kj ↦ ?_
  have h4 : ‖⟪ψ kj.1, ψ' kj.2⟫_ℂ‖ = ‖⟪ψ' kj.2, ψ kj.1⟫_ℂ‖ := by
    rw [← inner_conj_symm, RCLike.norm_conj]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, h4, hB]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  nlinarith [sq_nonneg (‖⟪ψ' kj.2, ψ kj.1⟫_ℂ‖ - ‖⟪ψ' kj.2, Γ (ψ kj.1)⟫_ℂ‖),
    sq_nonneg ‖⟪ψ' kj.2, ψ kj.1⟫_ℂ‖, sq_nonneg ‖⟪ψ' kj.2, Γ (ψ kj.1)⟫_ℂ‖]

/-- **The partition function with an operator does not depend on the eigenvectors**: two complete
families of eigenvectors of `u + T` give the same value. -/
theorem twistedPartition_eq (h : IsThermalFamily u T β ψ lam p z)
    (h' : IsThermalFamily u T β ψ' lam' p' z') (hT : IsSelfAdjoint T)
    (hψ : ∀ x, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    (hψ' : ∀ x, HasSum (fun k ↦ ‖⟪ψ' k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) (Γ : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) :
    twistedPartition β ψ lam Γ = twistedPartition β ψ' lam' Γ := by
  -- eigenvectors of different energies are orthogonal
  have horth : ∀ {k j}, lam k ≠ lam' j → ⟪ψ k, ψ' j⟫_ℂ = 0 := fun {k j} hkj ↦ by
    have h1 : ⟪(lam k : ℂ) • ψ k - T (ψ k), ψ' j⟫_ℂ =
        ⟪ψ k, (lam' j : ℂ) • ψ' j - T (ψ' j)⟫_ℂ := by
      refine (lp.hasSum_inner (𝕜 := ℂ) _ _).unique
        ((lp.hasSum_inner (𝕜 := ℂ) (ψ k) ((lam' j : ℂ) • ψ' j - T (ψ' j))).congr_fun fun x ↦ ?_)
      have h2 : ((lam k : ℂ) • ψ k - T (ψ k)) x = u x * ψ k x := by
        change (lam k : ℂ) * ψ k x - T (ψ k) x = _
        linear_combination -h.eigen k x
      have h3 : ((lam' j : ℂ) • ψ' j - T (ψ' j)) x = u x * ψ' j x := by
        change (lam' j : ℂ) * ψ' j x - T (ψ' j) x = _
        linear_combination -h'.eigen j x
      rw [h2, h3, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      ring
    have h2 : ⟪T (ψ k), ψ' j⟫_ℂ = ⟪ψ k, T (ψ' j)⟫_ℂ := hT.isSymmetric _ _
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h2,
      Complex.conj_ofReal, sub_left_inj] at h1
    by_contra h0
    exact hkj (by exact_mod_cast mul_right_cancel₀ h0 h1)
  set F : η × η' → ℂ := fun kj ↦ (Real.exp (-(β * lam kj.1)) : ℂ) *
    (⟪ψ kj.1, ψ' kj.2⟫_ℂ * ⟪ψ' kj.2, Γ (ψ kj.1)⟫_ℂ) with hF
  have hrow : ∀ k, HasSum (fun j ↦ F (k, j))
      ((Real.exp (-(β * lam k)) : ℂ) * ⟪ψ k, Γ (ψ k)⟫_ℂ) := fun k ↦ by
    have h1 := (h'.orthonormal.hasSum_smul_of_hasSum_sq (hψ' (Γ (ψ k)))).mapL (innerSL ℂ (ψ k))
    refine (h1.mul_left _).congr_fun fun j ↦ ?_
    rw [innerSL_apply_apply, inner_smul_right, mul_comm ⟪ψ' j, Γ (ψ k)⟫_ℂ]
  have hcol : ∀ j, HasSum (fun k ↦ F (k, j))
      ((Real.exp (-(β * lam' j)) : ℂ) * ⟪ψ' j, Γ (ψ' j)⟫_ℂ) := fun j ↦ by
    have h1 := (h.orthonormal.hasSum_smul_of_hasSum_sq (hψ (ψ' j))).mapL
      (innerSL ℂ (star Γ (ψ' j)))
    have h2 : ∀ x, ⟪star Γ (ψ' j), x⟫_ℂ = ⟪ψ' j, Γ x⟫_ℂ := fun x ↦
      ContinuousLinearMap.adjoint_inner_left _ _ _
    rw [innerSL_apply_apply, h2] at h1
    refine (h1.mul_left _).congr_fun fun k ↦ ?_
    rw [innerSL_apply_apply, inner_smul_right, h2]
    by_cases hkj : lam k = lam' j
    · rw [← hkj]
    · change _ * (⟪ψ k, ψ' j⟫_ℂ * _) = _
      rw [horth hkj, zero_mul, mul_zero, mul_zero]
  have hFs : Summable F := h.summable_overlap h' Γ
  have h1 := hFs.hasSum.prod_fiberwise hrow
  have h2 := (((Equiv.prodComm η' η).hasSum_iff).2 hFs.hasSum).prod_fiberwise hcol
  exact h1.tsum_eq.trans h2.tsum_eq.symm

end IsThermalFamily

end LGT

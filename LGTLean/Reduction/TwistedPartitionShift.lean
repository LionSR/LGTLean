/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.TwistedPartition

/-!
# The partition function in a sector with a shifted energy

Let `H = u + T` and `H' = u' + T` with diagonal `u`, `u'`, and let `u = u' + r` on the states of a
sector, with a diagonal projection `P` that commutes with `T`. If a bounded operator `Γ` acts in the
sector, `P Γ = Γ P = Γ`, then

`Tr (e^{-β H} Γ) = e^{-β r} Tr (e^{-β H'} Γ)`

(`LGT.IsThermalFamily.twistedPartition_eq_of_shift`). For a gauge theory the sector is that of
static charges, and `u - u'` a linear function of the abelian electric flux.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace IsThermalFamily

variable {Z η η' : Type*} {u u' : Z → ℝ} {T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {β : ℝ}
  {ψ : η → ℓ²(Z, ℂ)} {lam p : η → ℝ} {z : ℝ} {ψ' : η' → ℓ²(Z, ℂ)} {lam' p' : η' → ℝ} {z' : ℝ}

/-- The double sum over two families of vectors with two bounded operators converges absolutely. -/
theorem summable_overlap_mul (h : IsThermalFamily u T β ψ lam p z) (hψ' : Orthonormal ℂ ψ')
    (A Γ : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) :
    Summable fun kj : η × η' ↦ (Real.exp (-(β * lam kj.1)) : ℂ) *
      (⟪A (ψ kj.1), ψ' kj.2⟫_ℂ * ⟪ψ' kj.2, Γ (ψ kj.1)⟫_ℂ) := by
  have hsq : ∀ x : ℓ²(Z, ℂ), Summable (fun j ↦ ‖⟪ψ' j, x⟫_ℂ‖ ^ 2) ∧
      ∑' j, ‖⟪ψ' j, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x ↦
    ⟨hψ'.inner_products_summable _, hψ'.tsum_inner_products_le (x := x)⟩
  have hop : ∀ (B : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) k, ∑' j, ‖⟪ψ' j, B (ψ k)⟫_ℂ‖ ^ 2 ≤ ‖B‖ ^ 2 :=
    fun B k ↦ (hsq _).2.trans (pow_le_pow_left₀ (norm_nonneg _) (by
      have h2 := B.le_opNorm (ψ k)
      rwa [h.orthonormal.1, mul_one] at h2) 2)
  set B : η × η' → ℝ := fun kj ↦ Real.exp (-(β * lam kj.1)) *
    (‖⟪ψ' kj.2, A (ψ kj.1)⟫_ℂ‖ ^ 2 + ‖⟪ψ' kj.2, Γ (ψ kj.1)⟫_ℂ‖ ^ 2) with hB
  have hB0 : ∀ kj, 0 ≤ B kj := fun kj ↦ mul_nonneg (Real.exp_pos _).le (by positivity)
  have hBs : Summable B := by
    refine (summable_prod_of_nonneg hB0).2 ⟨fun k ↦
      ((hsq (A (ψ k))).1.add (hsq (Γ (ψ k))).1).mul_left (Real.exp (-(β * lam k))),
      Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun j ↦ hB0 (k, j)) (fun k ↦ ?_)
        (h.summable_exp.mul_right (‖A‖ ^ 2 + ‖Γ‖ ^ 2))⟩
    have h1 : ∑' j, B (k, j) = Real.exp (-(β * lam k)) * (∑' j, ‖⟪ψ' j, A (ψ k)⟫_ℂ‖ ^ 2 +
        ∑' j, ‖⟪ψ' j, Γ (ψ k)⟫_ℂ‖ ^ 2) := by
      rw [← ((hsq (A (ψ k))).1).tsum_add (hsq (Γ (ψ k))).1, ← tsum_mul_left]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (add_le_add (hop A k) (hop Γ k)) (Real.exp_pos _).le
  refine Summable.of_norm_bounded hBs fun kj ↦ ?_
  have h4 : ‖⟪A (ψ kj.1), ψ' kj.2⟫_ℂ‖ = ‖⟪ψ' kj.2, A (ψ kj.1)⟫_ℂ‖ := by
    rw [← inner_conj_symm, RCLike.norm_conj]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, h4, hB]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  nlinarith [sq_nonneg (‖⟪ψ' kj.2, A (ψ kj.1)⟫_ℂ‖ - ‖⟪ψ' kj.2, Γ (ψ kj.1)⟫_ℂ‖),
    sq_nonneg ‖⟪ψ' kj.2, A (ψ kj.1)⟫_ℂ‖, sq_nonneg ‖⟪ψ' kj.2, Γ (ψ kj.1)⟫_ℂ‖]

/-- **The partition function in a sector with a shifted energy**: let `u = u' + r` on the sector of a
diagonal projection `P` that commutes with `T`, and let `Γ` act in the sector. Then
`Tr (e^{-β (u + T)} Γ) = e^{-β r} Tr (e^{-β (u' + T)} Γ)`. -/
theorem twistedPartition_eq_of_shift (h : IsThermalFamily u T β ψ lam p z)
    (h' : IsThermalFamily u' T β ψ' lam' p' z') (hT : IsSelfAdjoint T)
    (hψ : ∀ x, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    (hψ' : ∀ x, HasSum (fun k ↦ ‖⟪ψ' k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) {P : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}
    (hP : IsSelfAdjoint P) (hPT : ∀ f, P (T f) = T (P f)) {χ : Z → ℂ}
    (hPχ : ∀ f x, P f x = χ x * f x) {r : ℝ} (hr : ∀ x, χ x ≠ 0 → u x = u' x + r)
    {Γ : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} (hΓP : ∀ f, Γ (P f) = Γ f) (hPΓ : ∀ f, P (Γ f) = Γ f) :
    twistedPartition β ψ lam Γ =
      (Real.exp (-(β * r)) : ℂ) * twistedPartition β ψ' lam' Γ := by
  have hPi : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := hP.isSymmetric
  -- the eigenvectors of the second operator in the sector are eigenvectors of the first one
  have heig : ∀ j x, u x * (P (ψ' j)) x + T (P (ψ' j)) x =
      ((lam' j + r : ℝ) : ℂ) * (P (ψ' j)) x := fun j x ↦ by
    rw [← hPT, hPχ, hPχ]
    by_cases hx : χ x = 0
    · simp [hx]
    · have h1 := h'.eigen j x
      rw [hr x hx]
      push_cast
      linear_combination χ x * h1
  -- eigenvectors of different energies are orthogonal
  have horth : ∀ {k j}, lam k ≠ lam' j + r → ⟪P (ψ k), ψ' j⟫_ℂ = 0 := fun {k j} hkj ↦ by
    rw [hPi]
    have h1 : ⟪(lam k : ℂ) • ψ k - T (ψ k), P (ψ' j)⟫_ℂ =
        ⟪ψ k, ((lam' j + r : ℝ) : ℂ) • P (ψ' j) - T (P (ψ' j))⟫_ℂ := by
      refine (lp.hasSum_inner (𝕜 := ℂ) _ _).unique
        ((lp.hasSum_inner (𝕜 := ℂ) (ψ k)
          (((lam' j + r : ℝ) : ℂ) • P (ψ' j) - T (P (ψ' j)))).congr_fun fun x ↦ ?_)
      have h2 : ((lam k : ℂ) • ψ k - T (ψ k)) x = u x * ψ k x := by
        change (lam k : ℂ) * ψ k x - T (ψ k) x = _
        linear_combination -h.eigen k x
      have h3 : (((lam' j + r : ℝ) : ℂ) • P (ψ' j) - T (P (ψ' j))) x = u x * P (ψ' j) x := by
        change ((lam' j + r : ℝ) : ℂ) * P (ψ' j) x - T (P (ψ' j)) x = _
        linear_combination -heig j x
      rw [h2, h3, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      ring
    have h2 : ⟪T (ψ k), P (ψ' j)⟫_ℂ = ⟪ψ k, T (P (ψ' j))⟫_ℂ := hT.isSymmetric _ _
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h2,
      Complex.conj_ofReal, sub_left_inj] at h1
    by_contra h0
    exact hkj (by exact_mod_cast mul_right_cancel₀ h0 h1)
  set F : η × η' → ℂ := fun kj ↦ (Real.exp (-(β * lam kj.1)) : ℂ) *
    (⟪P (ψ kj.1), ψ' kj.2⟫_ℂ * ⟪ψ' kj.2, Γ (ψ kj.1)⟫_ℂ) with hF
  have hrow : ∀ k, HasSum (fun j ↦ F (k, j))
      ((Real.exp (-(β * lam k)) : ℂ) * ⟪ψ k, Γ (ψ k)⟫_ℂ) := fun k ↦ by
    have h1 := (h'.orthonormal.hasSum_smul_of_hasSum_sq (hψ' (Γ (ψ k)))).mapL
      (innerSL ℂ (P (ψ k)))
    rw [innerSL_apply_apply, hPi, hPΓ] at h1
    refine (h1.mul_left _).congr_fun fun j ↦ ?_
    rw [innerSL_apply_apply, inner_smul_right, mul_comm ⟪ψ' j, Γ (ψ k)⟫_ℂ]
  have hcol : ∀ j, HasSum (fun k ↦ F (k, j)) ((Real.exp (-(β * r)) : ℂ) *
      ((Real.exp (-(β * lam' j)) : ℂ) * ⟪ψ' j, Γ (ψ' j)⟫_ℂ)) := fun j ↦ by
    have h1 := (h.orthonormal.hasSum_smul_of_hasSum_sq (hψ (P (ψ' j)))).mapL
      (innerSL ℂ (star Γ (ψ' j)))
    have h2 : ∀ x, ⟪star Γ (ψ' j), x⟫_ℂ = ⟪ψ' j, Γ x⟫_ℂ := fun x ↦
      ContinuousLinearMap.adjoint_inner_left _ _ _
    rw [innerSL_apply_apply, h2, hΓP] at h1
    have he : (Real.exp (-(β * r)) : ℂ) * (Real.exp (-(β * lam' j)) : ℂ) =
        (Real.exp (-(β * (lam' j + r))) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    rw [← mul_assoc, he]
    refine (h1.mul_left _).congr_fun fun k ↦ ?_
    rw [innerSL_apply_apply, inner_smul_right, h2, ← hPi]
    by_cases hkj : lam k = lam' j + r
    · rw [← hkj]
    · change _ * (⟪P (ψ k), ψ' j⟫_ℂ * _) = _
      rw [horth hkj, zero_mul, mul_zero, mul_zero]
  have hFs : Summable F := h.summable_overlap_mul h'.orthonormal P Γ
  have h1 := hFs.hasSum.prod_fiberwise hrow
  have h2 := (((Equiv.prodComm η' η).hasSum_iff).2 hFs.hasSum).prod_fiberwise hcol
  rw [twistedPartition, h1.tsum_eq, ← h2.tsum_eq, tsum_mul_left, twistedPartition]

end IsThermalFamily

end LGT

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ThermalMeanEnergy
import LGTLean.Reduction.ThermalNetworkCutoff

/-!
# Mean values that vanish by a symmetry

Let `ρ` be the Gibbs state of `H = u + T` on a closed subspace (`LGT.IsThermalFamily`), and let `C`
be a unitary operator that preserves the subspace, commutes with `T` and does not change `u`. If `C`
changes the sign of a bounded function `g` of the configurations, the mean of `g` in `ρ` is zero
(`LGT.IsThermalFamily.mean_eq_zero_of_exchange`). Only the images of the subspace under `C`, and not
those under its adjoint, have to be in the subspace.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail
open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace LGT

namespace IsThermalFamily

variable {Z η : Type*} {u : Z → ℝ} {T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {β : ℝ} {ψ : η → ℓ²(Z, ℂ)}
  {lam p : η → ℝ} {z : ℝ} {C : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}

/-- The components of the image of a vector, as a sum over the configurations. -/
theorem _root_.LGT.hasSum_apply (C : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) (φ : ℓ²(Z, ℂ)) (x : Z) :
    HasSum (fun y ↦ φ y * C (ketL2 y) x) (C φ x) := by
  classical
  have h1 := ((hasSum_smul_ketL2 φ).mapL C).mapL (innerSL ℂ (ketL2 x))
  rw [innerSL_apply_apply, inner_ketL2] at h1
  refine h1.congr_fun fun y ↦ ?_
  rw [innerSL_apply_apply, map_smul, inner_smul_right, inner_ketL2]

/-- The image of a thermal family under a symmetry is a thermal family. -/
theorem map_symmetry (h : IsThermalFamily u T β ψ lam p z) (hC : ∀ φ χ, ⟪C φ, C χ⟫_ℂ = ⟪φ, χ⟫_ℂ)
    (hCT : Commute C T) (hCu : ∀ x y, C (ketL2 y) x ≠ 0 → u x = u y) :
    IsThermalFamily u T β (fun k ↦ C (ψ k)) lam p z where
  orthonormal := by
    refine ⟨fun k ↦ ?_, fun k l hkl ↦ (hC _ _).trans (h.orthonormal.2 hkl)⟩
    rw [@norm_eq_sqrt_re_inner ℂ, hC, ← @norm_eq_sqrt_re_inner ℂ, h.orthonormal.1 k]
  eigen k x := by
    set χ := (lam k : ℂ) • ψ k - T (ψ k) with hχ
    have h1 : ∀ y, χ y = u y * ψ k y := fun y ↦ by
      have h2 := h.eigen k y
      change (lam k : ℂ) * ψ k y - T (ψ k) y = _
      linear_combination -h2
    have h3 : C χ x = u x * C (ψ k) x := by
      refine (hasSum_apply C χ x).unique (((hasSum_apply C (ψ k) x).mul_left (u x : ℂ)).congr_fun
        fun y ↦ ?_)
      rw [h1]
      by_cases h4 : C (ketL2 y) x = 0
      · rw [h4, mul_zero, mul_zero, mul_zero]
      · rw [hCu x y h4]
        ring
    have h4 : C χ x = lam k * C (ψ k) x - T (C (ψ k)) x := by
      rw [hχ, map_sub, map_smul]
      have h5 : C (T (ψ k)) = T (C (ψ k)) := DFunLike.congr_fun hCT.eq (ψ k)
      rw [h5]
      rfl
    linear_combination -h3 + h4
  pos := h.pos
  weight_eq := h.weight_eq
  hasSum := h.hasSum

/-- **The image of the Gibbs state under a symmetry is complete** in the subspace. -/
theorem hasSum_map_symmetry (h : IsThermalFamily u T β ψ lam p z) (hT : IsSelfAdjoint T)
    (h' : IsThermalFamily u T β (fun k ↦ C (ψ k)) lam p z)
    (h1 : ∀ j, HasSum (fun k ↦ ‖⟪ψ k, C (ψ j)⟫_ℂ‖ ^ 2) 1) (k : η) :
    HasSum (fun j ↦ ‖⟪C (ψ j), ψ k⟫_ℂ‖ ^ 2) 1 := by
  set A : η → η → ℝ≥0∞ := fun k j ↦ ENNReal.ofReal (‖⟪ψ k, C (ψ j)⟫_ℂ‖ ^ 2) with hA
  have h2 : ∀ j, ∑' k, A k j = 1 := fun j ↦ by
    rw [hA, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (h1 j).summable, (h1 j).tsum_eq,
      ENNReal.ofReal_one]
  have hsum : ∀ k, Summable fun j ↦ ‖⟪C (ψ j), ψ k⟫_ℂ‖ ^ 2 := fun k ↦
    h'.orthonormal.inner_products_summable (ψ k)
  have hle : ∀ k, ∑' j, ‖⟪C (ψ j), ψ k⟫_ℂ‖ ^ 2 ≤ 1 := fun k ↦ by
    have := h'.orthonormal.tsum_inner_products_le (x := ψ k)
    rwa [h.orthonormal.1, one_pow] at this
  have hrow : ∀ k, ∑' j, A k j = ENNReal.ofReal (∑' j, ‖⟪C (ψ j), ψ k⟫_ℂ‖ ^ 2) := fun k ↦ by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hsum k)]
    refine tsum_congr fun j ↦ ?_
    rw [hA, ← inner_conj_symm, RCLike.norm_conj]
  have hp : ∀ k j, ENNReal.ofReal (p k) * A k j = ENNReal.ofReal (p j) * A k j := fun k j ↦ by
    by_cases hkj : lam k = lam j
    · rw [h.weight_eq, h.weight_eq, hkj]
    · rw [hA]
      dsimp only
      rw [h.inner_eq_zero_of_ne h' hT hkj]
      simp
  have hone : ∑' k, ENNReal.ofReal (p k) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (h.weight_pos k).le) h.hasSum.summable,
      h.hasSum.tsum_eq, ENNReal.ofReal_one]
  have htot : ∑' k, ENNReal.ofReal (p k) * ∑' j, A k j = 1 := by
    calc _ = ∑' k, ∑' j, ENNReal.ofReal (p j) * A k j := by
          refine tsum_congr fun k ↦ ?_
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun j ↦ hp k j
      _ = ∑' j, ENNReal.ofReal (p j) * ∑' k, A k j := by
          rw [tsum_comm]
          exact tsum_congr fun j ↦ ENNReal.tsum_mul_left
      _ = 1 := by simp only [h2, mul_one, hone]
  have hreal : ∑' k, p k * (1 - ∑' j, ‖⟪C (ψ j), ψ k⟫_ℂ‖ ^ 2) = 0 ∧
      Summable fun k ↦ p k * (1 - ∑' j, ‖⟪C (ψ j), ψ k⟫_ℂ‖ ^ 2) := by
    have h0 : ∀ k, 0 ≤ ∑' j, ‖⟪C (ψ j), ψ k⟫_ℂ‖ ^ 2 := fun k ↦ tsum_nonneg fun _ ↦ sq_nonneg _
    have h3 : Summable fun k ↦ p k * ∑' j, ‖⟪C (ψ j), ψ k⟫_ℂ‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (h.weight_pos k).le (h0 k))
        (fun k ↦ mul_le_of_le_one_right (h.weight_pos k).le (hle k)) h.hasSum.summable
    have h4 : ∑' k, p k * ∑' j, ‖⟪C (ψ j), ψ k⟫_ℂ‖ ^ 2 = 1 := by
      have h5 : ENNReal.ofReal (∑' k, p k * ∑' j, ‖⟪C (ψ j), ψ k⟫_ℂ‖ ^ 2) = 1 := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (h.weight_pos k).le (h0 k)) h3,
          ← htot]
        refine tsum_congr fun k ↦ ?_
        rw [hrow, ENNReal.ofReal_mul (h.weight_pos k).le]
      exact ENNReal.ofReal_eq_one.1 h5
    have h5 := h.hasSum.sub (h4 ▸ h3.hasSum)
    rw [sub_self] at h5
    have h6 := h5.congr_fun (g := fun k ↦ p k * (1 - ∑' j, ‖⟪C (ψ j), ψ k⟫_ℂ‖ ^ 2))
      fun k ↦ by ring
    exact ⟨h6.tsum_eq, h6.summable⟩
  have hzero := (hasSum_zero_iff_of_nonneg (fun k ↦ mul_nonneg (h.weight_pos k).le
    (sub_nonneg.2 (hle k)))).1 (hreal.1 ▸ hreal.2.hasSum)
  have h3 := congrFun hzero k
  have h4 : ∑' j, ‖⟪C (ψ j), ψ k⟫_ℂ‖ ^ 2 = 1 := by
    have := (mul_eq_zero.1 h3).resolve_left (h.weight_pos k).ne'
    linarith
  exact h4 ▸ (hsum k).hasSum

/-! ### The mean of a bounded function -/

section Mean

variable {g : Z → ℝ} (hg : ∀ x, |g x| ≤ 1)

include hg

theorem summable_mul_norm_sq (φ : ℓ²(Z, ℂ)) : Summable fun x ↦ g x * ‖φ x‖ ^ 2 :=
  Summable.of_norm_bounded (FluxTail.hasSum_norm_sq φ).summable fun x ↦ by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (sq_nonneg _) (hg x)

theorem inner_mulOp (φ : ℓ²(Z, ℂ)) :
    ⟪φ, mulOp g 1 hg φ⟫_ℂ = ((∑' x, g x * ‖φ x‖ ^ 2 : ℝ) : ℂ) := by
  refine (lp.hasSum_inner (𝕜 := ℂ) φ (mulOp g 1 hg φ)).unique ?_
  refine (Complex.hasSum_ofReal.2 (summable_mul_norm_sq hg φ).hasSum).congr_fun fun x ↦ ?_
  rw [RCLike.inner_apply, mulOp_apply, mul_assoc, Complex.mul_conj']
  push_cast
  rfl

theorem abs_tsum_mul_norm_sq_le {φ : ℓ²(Z, ℂ)} (hφ : ‖φ‖ = 1) : |∑' x, g x * ‖φ x‖ ^ 2| ≤ 1 := by
  have h2 := FluxTail.hasSum_norm_sq φ
  rw [hφ, one_pow] at h2
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded h2 fun x ↦ ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_left (sq_nonneg _) (hg x)

theorem potentialEnergy_one_add {φ : ℓ²(Z, ℂ)} (hφ : ‖φ‖ = 1) :
    potentialEnergy (fun x ↦ 1 + g x) φ = ENNReal.ofReal (1 + ∑' x, g x * ‖φ x‖ ^ 2) := by
  have h2 := (FluxTail.hasSum_norm_sq φ).add (summable_mul_norm_sq hg φ).hasSum
  rw [hφ, one_pow] at h2
  have h3 := h2.congr_fun (g := fun x ↦ (1 + g x) * ‖φ x‖ ^ 2) fun x ↦ by ring
  rw [potentialEnergy, ← ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg
    (by linarith [(abs_le.1 (hg x)).1]) (sq_nonneg _)) h3.summable, h3.tsum_eq]

/-- The symmetry changes the sign of the mean. -/
theorem tsum_mul_norm_sq_map (hC : ∀ φ χ, ⟪C φ, C χ⟫_ℂ = ⟪φ, χ⟫_ℂ)
    (hCg : ∀ x y, C (ketL2 y) x ≠ 0 → g x = -g y) (φ : ℓ²(Z, ℂ)) :
    ∑' x, g x * ‖C φ x‖ ^ 2 = -∑' x, g x * ‖φ x‖ ^ 2 := by
  have h2 : mulOp g 1 hg (C φ) = -C (mulOp g 1 hg φ) := lp.ext (funext fun x ↦ by
    rw [mulOp_apply, lp.coeFn_neg, Pi.neg_apply]
    refine ((hasSum_apply C φ x).mul_left (g x : ℂ)).unique
      ((hasSum_apply C (mulOp g 1 hg φ) x).neg.congr_fun fun y ↦ ?_)
    rw [mulOp_apply]
    by_cases h4 : C (ketL2 y) x = 0
    · rw [h4, mul_zero, mul_zero, mul_zero, neg_zero]
    · rw [hCg x y h4]
      push_cast
      ring)
  have h3 := inner_mulOp hg (C φ)
  rw [h2, inner_neg_right, hC, inner_mulOp hg] at h3
  exact_mod_cast h3.symm

end Mean

/-- **The mean of a function of the configuration** in the state `∑_k p_k |ψ_k⟩⟨ψ_k|`. -/
def _root_.LGT.configMean (p : η → ℝ) (ψ : η → ℓ²(Z, ℂ)) (g : Z → ℝ) : ℝ :=
  ∑' k, p k * ∑' x, g x * ‖ψ k x‖ ^ 2

/-- The mean of a bounded function is the expectation value of the multiplication operator. -/
theorem hasSum_configMean (h : IsThermalFamily u T β ψ lam p z) {g : Z → ℝ}
    (hg : ∀ x, |g x| ≤ 1) :
    HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, mulOp g 1 hg (ψ k)⟫_ℂ) (configMean p ψ g : ℂ) := by
  have hS : Summable fun k ↦ p k * ∑' x, g x * ‖ψ k x‖ ^ 2 :=
    Summable.of_norm_bounded h.hasSum.summable fun k ↦ by
      rw [norm_mul, Real.norm_of_nonneg (h.weight_pos k).le, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (h.weight_pos k).le
        (abs_tsum_mul_norm_sq_le hg (h.orthonormal.1 k))
  refine (Complex.hasSum_ofReal.2 hS.hasSum).congr_fun fun k ↦ ?_
  rw [inner_mulOp hg]
  push_cast
  rfl

/-- **A mean value that vanishes by a symmetry.** -/
theorem mean_eq_zero_of_exchange (h : IsThermalFamily u T β ψ lam p z) (hT : IsSelfAdjoint T)
    {𝓥 : Set ℓ²(Z, ℂ)} (hψ𝓥 : ∀ k, ψ k ∈ 𝓥)
    (hψ : ∀ x ∈ 𝓥, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    (hC : ∀ φ χ, ⟪C φ, C χ⟫_ℂ = ⟪φ, χ⟫_ℂ) (hC𝓥 : ∀ x ∈ 𝓥, C x ∈ 𝓥) (hCT : Commute C T)
    (hCu : ∀ x y, C (ketL2 y) x ≠ 0 → u x = u y) {g : Z → ℝ} (hg : ∀ x, |g x| ≤ 1)
    (hCg : ∀ x y, C (ketL2 y) x ≠ 0 → g x = -g y) :
    HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, mulOp g 1 hg (ψ k)⟫_ℂ) 0 := by
  have h' := h.map_symmetry hC hCT hCu
  have h1 : ∀ j, HasSum (fun k ↦ ‖⟪ψ k, C (ψ j)⟫_ℂ‖ ^ 2) 1 := fun j ↦ by
    have h2 := hψ _ (hC𝓥 _ (hψ𝓥 j))
    rwa [h'.orthonormal.1, one_pow] at h2
  have key := h.mean_eq_of_complete h' hT h1 (h.hasSum_map_symmetry hT h' h1) (w := fun x ↦ 1 + g x)
    fun x ↦ by linarith [(abs_le.1 (hg x)).1]
  set m : ℓ²(Z, ℂ) → ℝ := fun φ ↦ ∑' x, g x * ‖φ x‖ ^ 2 with hm
  have hinner : ∀ φ : ℓ²(Z, ℂ), ⟪φ, mulOp g 1 hg φ⟫_ℂ = (m φ : ℂ) := inner_mulOp hg
  have hodd : ∀ φ : ℓ²(Z, ℂ), m (C φ) = -m φ := tsum_mul_norm_sq_map hg hC hCg
  have hle : ∀ φ : ℓ²(Z, ℂ), ‖φ‖ = 1 → |m φ| ≤ 1 := fun φ ↦ abs_tsum_mul_norm_sq_le hg
  have hpot : ∀ φ : ℓ²(Z, ℂ), ‖φ‖ = 1 →
      potentialEnergy (fun x ↦ 1 + g x) φ = ENNReal.ofReal (1 + m φ) := fun φ ↦
    potentialEnergy_one_add hg
  clear_value m
  have hψ1 := h.orthonormal.1
  have hm1 := fun k ↦ abs_le.1 (hle (ψ k) (hψ1 k))
  have hS : Summable fun k ↦ p k * m (ψ k) :=
    Summable.of_norm_bounded h.hasSum.summable fun k ↦ by
      rw [norm_mul, Real.norm_of_nonneg (h.weight_pos k).le, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (h.weight_pos k).le (hle _ (hψ1 k))
  have hreal : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      ∑' k, ENNReal.ofReal (p k) * ENNReal.ofReal (1 + s * m (ψ k)) =
        ENNReal.ofReal (1 + s * ∑' k, p k * m (ψ k)) := fun s hs ↦ by
    have h2 := (h.hasSum.add (hS.hasSum.mul_left s)).congr_fun
      (g := fun k ↦ p k * (1 + s * m (ψ k))) fun k ↦ by ring
    rw [← h2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ ?_) h2.summable]
    · exact tsum_congr fun k ↦ (ENNReal.ofReal_mul (h.weight_pos k).le).symm
    · refine mul_nonneg (h.weight_pos k).le ?_
      rcases hs with rfl | rfl <;> linarith [(hm1 k).1, (hm1 k).2]
  have habs : |∑' k, p k * m (ψ k)| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded h.hasSum fun k ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (h.weight_pos k).le, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (h.weight_pos k).le (hle _ (hψ1 k))
  have hfin : ∑' k, p k * m (ψ k) = 0 := by
    have h2 := hreal 1 (.inl rfl)
    have h3 := hreal (-1) (.inr rfl)
    have h4 : ∑' k, ENNReal.ofReal (p k) * ENNReal.ofReal (1 + -1 * m (ψ k)) =
        ∑' k, ENNReal.ofReal (p k) * ENNReal.ofReal (1 + 1 * m (ψ k)) := by
      refine Eq.trans (tsum_congr fun k ↦ ?_) (key.trans (tsum_congr fun k ↦ ?_))
      · rw [hpot _ (h'.orthonormal.1 k), hodd, neg_one_mul]
      · rw [hpot _ (hψ1 k), one_mul]
    rw [h2, h3, ENNReal.ofReal_eq_ofReal_iff (by linarith [(abs_le.1 habs).2])
      (by linarith [(abs_le.1 habs).1])] at h4
    linarith
  have h2 := Complex.hasSum_ofReal.2 (hfin ▸ hS.hasSum)
  rw [Complex.ofReal_zero] at h2
  refine h2.congr_fun fun k ↦ ?_
  rw [hinner]
  push_cast
  rfl

end IsThermalFamily

end LGT

end

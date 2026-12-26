/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpinChains
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Reversed signs and the derivative in the coupling

The Ising model on a finite graph with the weight `Π_e (1 + t_e σ_{src e} σ_{dst e})`, where
`t_e = tanh K` for the links in a set `A` and `t_e = w_e` for the others, `Z(K)` the partition
function, and `Z_J(K)` that with the couplings `J_e t_e`, `J_e = ±1`.

If between `K₁` and `K₂` the sum `Σ_{e ∈ A} (⟨σ σ⟩_e - J_e ⟨σ σ⟩_{J, e})` is at least `Γ`, then
`Z_J(K₂) e^{(K₂ - K₁) Γ} ≤ Z(K₂)` (`LGT.Ising.signed_mul_exp_le`).

*Proof.* The sum is the derivative of `log (Z/Z_J)`, and `Z_J ≤ Z` at `K₁`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {S : E → Finset V}

/-- The couplings `tanh K` in `A` and `w` outside. -/
def partCoupling (A : Finset E) (w : E → ℝ) (K : ℝ) (e : E) : ℝ :=
  if e ∈ A then Real.tanh K else w e

variable {A : Finset E} {w : E → ℝ}

theorem partCoupling_nonneg (hw : ∀ e, 0 ≤ w e) {K : ℝ} (hK : 0 ≤ K) (e : E) :
    0 ≤ partCoupling A w K e := by
  unfold partCoupling
  split_ifs
  · rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 hK) (Real.cosh_pos K).le
  · exact hw e

theorem partCoupling_lt_one (hw1 : ∀ e, w e < 1) (K : ℝ) (e : E) : partCoupling A w K e < 1 := by
  unfold partCoupling
  split_ifs
  exacts [Real.tanh_lt_one K, hw1 e]

theorem hasDerivAt_tanh' (K : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh K ^ 2) K := by
  have h1 : Real.tanh = fun K ↦ Real.sinh K / Real.cosh K :=
    funext fun K ↦ Real.tanh_eq_sinh_div_cosh K
  have hc := (Real.cosh_pos K).ne'
  have h2 := (Real.hasDerivAt_sinh K).div (Real.hasDerivAt_cosh K) hc
  rw [h1]
  refine h2.congr_deriv ?_
  dsimp only
  field_simp

/-- The derivative of the logarithm of the partition function. -/
theorem hasDerivAt_log_signed (hw : ∀ e, 0 ≤ w e) (hw1 : ∀ e, w e < 1) (J : E → ℤˣ) {K : ℝ}
    (hK : 0 ≤ K) : HasDerivAt (fun K ↦ Real.log (∑ σ, coupledWeight S
      (fun e ↦ sgnR (J e) * partCoupling A w K e) σ))
        (∑ e ∈ A, (sgnR (J e) * signedMean S (partCoupling A w K) J (spin (S e)) -
          Real.tanh K)) K := by
  have ht0 := partCoupling_nonneg (A := A) hw hK
  have ht1 := partCoupling_lt_one (A := A) hw1 K
  set W : (V → ℤˣ) → ℝ := coupledWeight S fun e ↦ sgnR (J e) * partCoupling A w K e with hW
  have hWpos : ∀ σ, 0 < W σ := signedWeight_pos J ht0 ht1
  have hZ : 0 < ∑ σ, W σ := sum_pos (fun σ _ ↦ hWpos σ) univ_nonempty
  have h1 : ∀ σ : V → ℤˣ, HasDerivAt (fun K ↦ coupledWeight S
      (fun e ↦ sgnR (J e) * partCoupling A w K e) σ)
        (W σ * ∑ e ∈ A, (sgnR (J e) * spin (S e) σ - Real.tanh K)) K := fun σ ↦ by
    have h2 : ∀ e ∈ (univ : Finset E), HasDerivAt
        (fun K ↦ 1 + sgnR (J e) * partCoupling A w K e * spin (S e) σ)
          (if e ∈ A then sgnR (J e) * (1 - Real.tanh K ^ 2) * spin (S e) σ else 0) K := fun e _ ↦ by
      by_cases he : e ∈ A
      · simp only [partCoupling, ite_eq_left he]
        exact (((hasDerivAt_tanh' K).const_mul (sgnR (J e))).mul_const _).const_add 1
      · simp only [partCoupling, ite_eq_right he]
        exact hasDerivAt_const _ _
    refine (HasDerivAt.fun_finsetProd h2).congr_deriv ?_
    rw [mul_sum, ← sum_filter_add_sum_filter_not univ fun e ↦ e ∈ A]
    have h3 : (univ.filter fun e ↦ e ∈ A) = A := by ext; simp
    rw [h3, sum_eq_zero (s := univ.filter fun e ↦ e ∉ A) fun e he ↦ by
      rw [ite_eq_right (mem_filter.1 he).2, smul_zero], add_zero]
    refine sum_congr rfl fun e he ↦ ?_
    rw [ite_eq_left he, smul_eq_mul, hW, coupledWeight, ← mul_prod_erase univ _ (mem_univ e)]
    have h4 : partCoupling A w K e = Real.tanh K := ite_eq_left he
    have h5 : (sgnR (J e) * spin (S e) σ) * (sgnR (J e) * spin (S e) σ) = 1 := by
      rcases sgnR_eq (J e) with h | h <;> rcases spin_eq (S e) σ with h' | h' <;> rw [h, h'] <;>
        norm_num
    rw [h4]
    linear_combination (-(∏ x ∈ univ.erase e, (1 + sgnR (J x) * partCoupling A w K x *
      spin (S x) σ)) * Real.tanh K) * h5
  have h2 := (HasDerivAt.fun_sum (u := (univ : Finset (V → ℤˣ))) fun σ _ ↦ h1 σ).log hZ.ne'
  refine h2.congr_deriv ?_
  have h3 : ∑ σ, W σ * ∑ e ∈ A, (sgnR (J e) * spin (S e) σ - Real.tanh K) =
      ∑ e ∈ A, (sgnR (J e) * ∑ σ, spin (S e) σ * W σ - Real.tanh K * ∑ σ, W σ) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun σ _ ↦ by ring
  rw [h3, sum_div]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [signedMean_eq, ← hW, sub_div, mul_div_assoc, mul_div_assoc, div_self hZ.ne', mul_one]

/-- **Reversed signs cost the integral of the energy difference.** -/
theorem signed_mul_exp_le (hw : ∀ e, 0 ≤ w e) (hw1 : ∀ e, w e < 1) (J : E → ℤˣ) {K₁ K₂ Γ : ℝ}
    (hK₁ : 0 ≤ K₁) (hK : K₁ ≤ K₂)
    (hΓ : ∀ K ∈ Set.Icc K₁ K₂, Γ ≤ ∑ e ∈ A, (coupledMean S (partCoupling A w K) (spin (S e)) -
      sgnR (J e) * signedMean S (partCoupling A w K) J (spin (S e)))) :
    (∑ σ, coupledWeight S (fun e ↦ sgnR (J e) * partCoupling A w K₂ e) σ) *
      Real.exp ((K₂ - K₁) * Γ) ≤ ∑ σ, coupledWeight S (partCoupling A w K₂) σ := by
  set Z : (E → ℤˣ) → ℝ → ℝ := fun J K ↦ ∑ σ, coupledWeight S
    (fun e ↦ sgnR (J e) * partCoupling A w K e) σ with hZ
  have hone : ∀ K, (fun e ↦ sgnR 1 * partCoupling A w K e) = partCoupling A w K := fun K ↦ by
    funext e
    simp [sgnR]
  have hpos : ∀ J K, 0 ≤ K → 0 < Z J K := fun J K hK ↦ sum_pos
    (fun σ _ ↦ signedWeight_pos J (partCoupling_nonneg hw hK) (partCoupling_lt_one hw1 K) σ)
      univ_nonempty
  set g : ℝ → ℝ := fun K ↦ Real.log (Z (fun _ ↦ 1) K) - Real.log (Z J K) - Γ * K with hg
  have hd : ∀ K, 0 ≤ K → HasDerivAt g (∑ e ∈ A, (coupledMean S (partCoupling A w K) (spin (S e)) -
      sgnR (J e) * signedMean S (partCoupling A w K) J (spin (S e))) - Γ) K := fun K hK ↦ by
    have h1 := ((hasDerivAt_log_signed (S := S) (A := A) hw hw1 (fun _ ↦ 1) hK).sub
      (hasDerivAt_log_signed (S := S) (A := A) hw hw1 J hK)).sub
        ((hasDerivAt_id K).const_mul Γ)
    refine h1.congr_deriv ?_
    rw [mul_one, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun e _ ↦ ?_
    have h2 : signedMean S (partCoupling A w K) (fun _ ↦ 1) (spin (S e)) =
        coupledMean S (partCoupling A w K) (spin (S e)) := by
      rw [signedMean, hone]
    rw [h2]
    simp [sgnR]
  have hmono : MonotoneOn g (Set.Icc K₁ K₂) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun K h ↦ (hd K (hK₁.trans h.1)).continuousAt.continuousWithinAt)
      (fun K h ↦ (hd K (hK₁.trans (interior_subset h).1)).differentiableAt.differentiableWithinAt)
      fun K h ↦ by
        rw [(hd K (hK₁.trans (interior_subset h).1)).deriv, sub_nonneg]
        exact hΓ K (interior_subset h)
  have h1 := hmono (Set.left_mem_Icc.2 hK) (Set.right_mem_Icc.2 hK) hK
  have hK₂ : 0 ≤ K₂ := hK₁.trans hK
  have h2 : Real.log (Z J K₁) ≤ Real.log (Z (fun _ ↦ 1) K₁) := by
    refine Real.log_le_log (hpos J K₁ hK₁) ?_
    simp only [hZ, hone]
    exact sum_signed_coupledWeight_le (partCoupling_nonneg hw hK₁) J
  simp only [hg] at h1
  have h3 : Real.log (Z J K₂) + (K₂ - K₁) * Γ ≤ Real.log (Z (fun _ ↦ 1) K₂) := by linarith
  have h4 := Real.exp_le_exp.2 h3
  rw [Real.exp_add, Real.exp_log (hpos J K₂ hK₂), Real.exp_log (hpos _ K₂ hK₂)] at h4
  simp only [hZ, hone] at h4
  exact h4

end LGT.Ising

end

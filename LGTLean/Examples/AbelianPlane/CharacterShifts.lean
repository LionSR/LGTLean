/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianLocalOperators
import LGTLean.Net.RegionOperator

/-!
# Characters and translations on the links, in the dual Potts model

For a finite abelian group `G` let `(T f)(g) = Π_e χ_e(g_e) f(g u)`, for characters `χ_e` and a
configuration `u` that are trivial outside of a set of links.

* `LGT.AbelianPotts.region_le_span_characterShift`: on any set of sites, finite or not,
  **these operators span the operators on finitely many sites** (`LGT.AbelianPotts.characterShift`).
* `LGT.AbelianPotts.linkShift_dualMap`: on the `L × L` torus, if `χ_e` is the ratio of `t` at the
  two ends of the dual link, `T` maps the image of `φ` under the duality map to that of
  `(s t) ↦ φ(s) p(s)`, where `p(s)` is the product of the characters `s` at `u`. So
  `⟨D φ, T D φ⟩ / ⟨D φ, D φ⟩` is the mean of `p(s) φ(s t) φ(s)`
  (`LGT.AbelianPotts.dot_linkShift_self`).
* `LGT.AbelianPotts.dot_linkShift_eq_zero`: if there is no such `t` the mean is zero; and between
  different flux sectors all matrix elements of `T` are zero, if `χ` is trivial on the seam.
-/

open Finset ManyBody
open scoped InnerProductSpace lp

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianPotts

open AbelianDuality GroupElement TwistedPotts

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-! ### Any set of sites -/

section Sites

variable {𝔼 : Type*} [DecidableEq 𝔼]

/-- **The product of characters on `S`, after a translation by `u`.** -/
def characterShift (S : Finset 𝔼) (χ : 𝔼 → Dual G) (u : 𝔼 → G) : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  diagShift (fun x ↦ ∏ e ∈ S, chr (χ e) (x e)) u

theorem norm_prod_chr_le (S : Finset 𝔼) (χ : 𝔼 → Dual G) (x : 𝔼 → G) :
    ‖∏ e ∈ S, chr (χ e) (x e)‖ ≤ 1 := by
  rw [norm_prod]
  exact (prod_eq_one fun e _ ↦ norm_chr _ _).le

/-- The indicator function of the values on `S` as a combination of characters. -/
theorem sum_prod_chr (S : Finset 𝔼) (h : {e // e ∈ S} → G) (x : 𝔼 → G) :
    ∑ χ : {e // e ∈ S} → Dual G, ∏ e : {e // e ∈ S}, chr (χ e) (x e * (h e)⁻¹) =
      if valuesOn S x = h then (Fintype.card G : ℂ) ^ S.card else 0 := by
  rw [← Fintype.prod_sum fun (e : {e // e ∈ S}) (χ : Dual G) ↦ chr χ (x e * (h e)⁻¹)]
  classical
  rw [Fintype.prod_congr _ _ fun e : {e // e ∈ S} ↦ sum_dual_chr (x e * (h e)⁻¹)]
  split_ifs with h1
  · have h2 : ∀ e : {e // e ∈ S}, x e * (h e)⁻¹ = 1 := fun e ↦ by
      rw [← h1]
      exact mul_inv_cancel _
    simp only [h2, ite_true, prod_const, card_univ, Fintype.card_coe]
  · obtain ⟨e, he⟩ := Function.ne_iff.1 h1
    exact prod_eq_zero (mem_univ e) (ite_eq_right fun h2 ↦ he (mul_inv_eq_one.1 h2))

/-- **The products of characters and translations span the local operators.** -/
theorem region_le_span_characterShift (S : Finset 𝔼) {X : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G}
    (hX : X ∈ (configNet 𝔼 G).region S) : X ∈ Submodule.span ℂ
      {T | ∃ (χ : 𝔼 → Dual G) (u : 𝔼 → G), (∀ e ∉ S, χ e = 1) ∧ (∀ e ∉ S, u e = 1) ∧
        T = characterShift S χ u} := by
  have hq : (Fintype.card G : ℂ) ^ S.card ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  rw [eq_regionOperator hX, regionOperator]
  refine sum_mem fun h _ ↦ sum_mem fun h' _ ↦ Submodule.smul_mem _ _ ?_
  have h1 : unitRegion S h h' = ∑ χ : {e // e ∈ S} → Dual G,
      (((Fintype.card G : ℂ) ^ S.card)⁻¹ * ∏ e, chr (χ e) (h e)⁻¹) •
        characterShift S (withValues S χ 1) (withValues S (h⁻¹ * h') 1) := by
    refine ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun x ↦ ?_)
    rw [unitRegion, diagShift_apply fun k ↦ by split_ifs <;> simp]
    simp only [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, _root_.smul_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, characterShift,
      diagShift_apply (norm_prod_chr_le S _)]
    have h2 : ∀ χ : {e // e ∈ S} → Dual G, ∏ e ∈ S, chr (withValues S χ 1 e) (x e) =
        ∏ e : {e // e ∈ S}, chr (χ e) (x e) := fun χ ↦ by
      rw [← prod_coe_sort S fun e ↦ chr (withValues S χ 1 e) (x e)]
      refine prod_congr rfl fun e _ ↦ ?_
      have h3 : withValues S χ 1 e = χ e := congrFun (valuesOn_withValues χ 1) e
      rw [h3]
    have h4 := sum_prod_chr S h x
    simp only [chr_mul, prod_mul_distrib] at h4
    have h5 : (if valuesOn S x = h then (1 : ℂ) else 0) = ((Fintype.card G : ℂ) ^ S.card)⁻¹ *
        ∑ χ : {e // e ∈ S} → Dual G, (∏ e : {e // e ∈ S}, chr (χ e) (x e)) *
          ∏ e : {e // e ∈ S}, chr (χ e) (h e)⁻¹ := by
      rw [h4]
      split_ifs
      · rw [inv_mul_cancel₀ hq]
      · rw [mul_zero]
    rw [h5, mul_sum, sum_mul]
    refine sum_congr rfl fun χ _ ↦ ?_
    rw [h2]
    ring
  rw [h1]
  refine sum_mem fun χ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, fun e he ↦ ?_,
    fun e he ↦ ?_, rfl⟩)
  · exact withValues_of_notMem _ _ he
  · exact withValues_of_notMem _ _ he

end Sites

/-! ### The torus -/

variable {L : ℕ} [NeZero L]

/-- The product of characters on the links of the torus, after a translation by `u`. -/
def linkShift (χ : TorusLink L L → Dual G) (u : TorusLink L L → G) (f : (TorusLink L L → G) → ℂ)
    (g : TorusLink L L → G) : ℂ := (∏ e, chr (χ e) (g e)) * f (g * u)

theorem linkChar_mul_right (γ : Dual G × Dual G) (s t : ZMod L × ZMod L → Dual G)
    (e : TorusLink L L) : linkChar γ (s * t) e = ratio t e * linkChar γ s e := by
  rw [linkChar, linkChar, ratio_mul_mul, mul_comm (ratio s e), mul_assoc]

/-- **The operator in the dual model.** -/
theorem linkShift_dualMap {χ : TorusLink L L → Dual G} {t : ZMod L × ZMod L → Dual G}
    (ht : ∀ e, ratio t e = χ e) (u : TorusLink L L → G) (γ : Dual G × Dual G)
    (φ : (ZMod L × ZMod L → Dual G) → ℂ) : linkShift χ u (dualMap γ φ) =
      dualMap γ fun s ↦ φ (s * t⁻¹) * phase γ (s * t⁻¹) u := by
  funext g
  rw [linkShift, dualMap_apply, dualMap_apply, mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight t) _ _ fun s ↦ ?_
  have h1 : phase γ (s * t) g = (∏ e, chr (χ e) (g e)) * phase γ s g := by
    rw [phase_eq, phase_eq, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ ↦ ?_
    rw [← mul_chr, ← ht e]
    exact congrArg (fun k ↦ chr k (g e)) (linkChar_mul_right γ s t e)
  rw [Equiv.coe_mulRight, mul_inv_cancel_right, h1, phase_mul]
  ring

theorem phase_const_mul (γ : Dual G × Dual G) (k : Dual G) (s : ZMod L × ZMod L → Dual G)
    (u : TorusLink L L → G) : phase γ (fun v ↦ k * s v) u = phase γ s u := by
  rw [phase_eq, phase_eq]
  exact prod_congr rfl fun e _ ↦ by rw [ratio_mul]

/-- **The mean of the operator in the dual model.** -/
theorem dot_linkShift_self {χ : TorusLink L L → Dual G} {t : ZMod L × ZMod L → Dual G}
    (ht : ∀ e, ratio t e = χ e) (u : TorusLink L L → G) (γ : Dual G × Dual G)
    {φ : (ZMod L × ZMod L → Dual G) → ℝ} (hφ : (fun s ↦ (φ s : ℂ)) ∈ invariant (Dual G) L L) :
    dot (dualMap γ fun s ↦ (φ s : ℂ)) (linkShift χ u (dualMap γ fun s ↦ (φ s : ℂ))) =
      (Fintype.card G : ℂ) ^ (Fintype.card (TorusLink L L) + 1) *
        ∑ s, phase γ s u * ((φ (s * t) * φ s : ℝ) : ℂ) := by
  have h1 : (fun s ↦ (φ (s * t⁻¹) : ℂ) * phase γ (s * t⁻¹) u) ∈ invariant (Dual G) L L :=
    fun k s ↦ by
      have h2 : (fun v ↦ k * s v) * t⁻¹ = fun v ↦ k * (s * t⁻¹) v :=
        funext fun v ↦ mul_assoc _ _ _
      change ((φ ((fun v ↦ k * s v) * t⁻¹) : ℝ) : ℂ) * phase γ ((fun v ↦ k * s v) * t⁻¹) u = _
      rw [h2, phase_const_mul]
      exact congrArg (· * _) (hφ k (s * t⁻¹))
  rw [linkShift_dualMap ht, dot_dualMap γ _ h1]
  congr 1
  rw [dot]
  refine (Fintype.sum_equiv (Equiv.mulRight t) _ _ fun s ↦ ?_).symm
  rw [Equiv.coe_mulRight, mul_inv_cancel_right, Complex.conj_ofReal]
  push_cast
  ring

open scoped Classical in
/-- The matrix elements between two phases. -/
theorem dot_phase_linkShift (χ : TorusLink L L → Dual G) (u : TorusLink L L → G)
    (γ γ' : Dual G × Dual G) (s s' : ZMod L × ZMod L → Dual G) :
    dot (phase γ s) (linkShift χ u (phase γ' s')) = if ∀ e, χ e * linkChar γ' s' e = linkChar γ s e
      then phase γ' s' u * (Fintype.card G : ℂ) ^ Fintype.card (TorusLink L L) else 0 := by
  have h1 : ∀ g : TorusLink L L → G, (starRingEnd ℂ) (phase γ s g) *
      linkShift χ u (phase γ' s') g = phase γ' s' u *
        ∏ e, chr (χ e * linkChar γ' s' e * (linkChar γ s e)⁻¹) (g e) := fun g ↦ by
    have h2 : ∀ (γ : Dual G × Dual G) s, phase γ s g = ∏ e, chr (linkChar γ s e) (g e) :=
      fun γ s ↦ phase_eq γ s g
    rw [linkShift, phase_mul, h2 γ s, h2 γ' s', map_prod]
    simp only [mul_chr, inv_chr, conj_chr, prod_mul_distrib]
    ring
  simp only [dot, h1]
  rw [← mul_sum, ← Fintype.prod_sum fun (e : TorusLink L L) (g : G) ↦
    chr (χ e * linkChar γ' s' e * (linkChar γ s e)⁻¹) g]
  simp only [sum_chr, prod_ite_zero, prod_const, card_univ, mul_inv_eq_one, mul_ite, mul_zero]
  exact if_congr ⟨fun h e ↦ h e (mem_univ e), fun h e _ ↦ h e⟩ rfl rfl

/-- **Vanishing matrix elements**: if `χ` is trivial outside of links away from the seam, and
either the flux sectors are different, or `χ` is not a ratio. -/
theorem dot_linkShift_eq_zero {R : Finset (TorusLink L L)} (hR : ∀ e ∈ R, IsBulkLink e)
    {χ : TorusLink L L → Dual G} (hχ : ∀ e ∉ R, χ e = 1) (u : TorusLink L L → G)
    {γ γ' : Dual G × Dual G}
    (h : γ ≠ γ' ∨ ¬∃ t : ZMod L × ZMod L → Dual G, ∀ e, ratio t e = χ e)
    (φ φ' : (ZMod L × ZMod L → Dual G) → ℂ) :
    dot (dualMap γ φ) (linkShift χ u (dualMap γ' φ')) = 0 := by
  classical
  have h1 : dot (dualMap γ φ) (linkShift χ u (dualMap γ' φ')) = ∑ s, ∑ s',
      (starRingEnd ℂ) (φ s) * φ' s' * dot (phase γ s) (linkShift χ u (phase γ' s')) := by
    simp only [dot, linkShift, dualMap_apply, map_sum, map_mul, mul_sum, sum_mul]
    rw [sum_comm, sum_congr rfl fun s _ ↦ sum_comm, sum_comm]
    refine sum_congr rfl fun s _ ↦ sum_congr rfl fun s' _ ↦ sum_congr rfl fun g _ ↦ ?_
    ring
  rw [h1]
  refine sum_eq_zero fun s _ ↦ sum_eq_zero fun s' _ ↦ ?_
  rw [dot_phase_linkShift, ite_eq_right fun h2 ↦ ?_, mul_zero]
  have h3 : γ = γ' := eq_of_linkChar_eq hR (s := s) (s' := s') fun e he ↦ by
    rw [← h2 e, hχ e he, one_mul]
  refine h.elim (fun h4 ↦ h4 h3) fun h4 ↦ h4 ⟨s * s'⁻¹, fun e ↦ ?_⟩
  have h5 := h2 e
  subst h3
  have h6 : linkChar γ s e = ratio (s * s'⁻¹) e * linkChar γ s' e := by
    rw [← linkChar_mul_right]
    congr 1
    rw [mul_comm s, mul_inv_cancel_left]
  rw [h6] at h5
  exact (mul_right_cancel h5).symm

end LGT.AbelianPotts

end

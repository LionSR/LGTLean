/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.PolymerExpansion
import LGTLean.Reduction.ProductVacuum.Symmetry

/-!
# The truncated polymer expansion is invariant under the symmetries

Let `W = ⊗_e w_e` be a product of one-site matrices that fix the vacuum, preserve the energies of
the sites and the exchange factor of the excitations, for fermions the parities, and commute with
every term of the perturbation. Then `W` fixes the dressing `T(c)`, every coefficient `T⁽ⁿ⁾`, and
the function of every polymer, because it does not change the set of excited sites and the cover of
a polymer depends on this set only. So **the truncation of the dressed vacuum to clusters of order
at most `M` is invariant as well**
(`LGT.ProductVacuum.IsWeakPerturbationIn.mulVec_truncatedVacuum`), and no projection onto the
invariant vectors is needed.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody Matrix
open scoped ENNReal

noncomputable section

namespace LGT

namespace ProductVacuum

open ExchangeFactor

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {ι : Type*} [Fintype ι]
  {S : ι → Finset E} {σ : ExchangeFactor o} {ε : ∀ e, X e → ℝ}
  {A : ι → Matrix (Config X) (Config X) ℂ} {Δ v : ℝ} {k d : ℕ}
  {Q : Type*} [AddCommGroup Q] {χ : Config X → Q}
  {w : ∀ e, Matrix (X e) (X e) ℂ} {c : ι → ℂ} {ρ : ℝ} {M : ℕ}

/-- A product matrix that fixes the vacuum does not change the set of excited sites. -/
theorem FixesVacuum.excited_eq (hw : FixesVacuum o w) {x y : Config X}
    (hxy : Matrix.piKronecker w x y ≠ 0) : excited o x = excited o y := by
  rw [Matrix.piKronecker_apply] at hxy
  ext e
  have h1 := Finset.prod_ne_zero_iff.1 hxy e (Finset.mem_univ e)
  rw [mem_excited, mem_excited, not_iff_not]
  constructor
  · intro h
    rw [h, hw.apply_left] at h1
    exact (ite_ne_right_iff.1 h1).1
  · intro h
    rw [h, hw.apply_right] at h1
    exact (ite_ne_right_iff.1 h1).1

/-- The parts of an invariant function are invariant. -/
theorem FixesVacuum.mulVec_part (hw : FixesVacuum o w) {T : Config X → ℂ}
    (hT : Matrix.piKronecker w *ᵥ T = T) (I : Finset E) :
    Matrix.piKronecker w *ᵥ part o I T = part o I T := by
  funext x
  have h1 : (Matrix.piKronecker w *ᵥ part o I T) x =
      if excited o x = I then (Matrix.piKronecker w *ᵥ T) x else 0 := by
    simp only [Matrix.mulVec, dotProduct]
    split_ifs with hx
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases h0 : Matrix.piKronecker w x y = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [part, ite_eq_left (hw.excited_eq h0 ▸ hx)]
    · refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases h0 : Matrix.piKronecker w x y = 0
      · rw [h0, zero_mul]
      · rw [part, ite_eq_right (hw.excited_eq h0 ▸ hx), mul_zero]
  rw [h1, hT]
  rfl

variable (hw : FixesVacuum o w) (hσ : σ.IsPreservedBy w)
  (hε : ∀ e a b, w e a b ≠ 0 → ε e a = ε e b) (hA : ∀ i, Commute (Matrix.piKronecker w) (A i))

include hw hσ hε hA

theorem mulVec_clusterIterateWith (c : ι → ℂ) (n : ℕ) :
    Matrix.piKronecker w *ᵥ clusterIterateWith σ ε A n c = clusterIterateWith σ ε A n c := by
  induction n with
  | zero => exact Matrix.mulVec_zero _
  | succ n ih =>
    rw [clusterIterateWith_succ]
    exact mulVec_clusterStep hw hσ hε (Commute.sum_right _ _ _ fun i _ ↦ (hA i).smul_right (c i)) ih

namespace IsWeakPerturbationIn

/-- **The dressing is invariant.** -/
theorem mulVec_dressing {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : IsWeakPerturbationIn σ p ε S A Δ v k d) (hch : IsCentralCharge σ A χ) (hc : ‖c‖ < 1) :
    Matrix.piKronecker w *ᵥ dressingWith σ ε A c =
      dressingWith σ ε A c := by
  have h1 := h.tendsto_clusterIterateWith hch hc
  have h2 : Continuous fun T : Config X → ℂ ↦ Matrix.piKronecker w *ᵥ T :=
    continuous_const.matrix_mulVec continuous_id
  refine tendsto_nhds_unique ((h2.tendsto _).comp h1) (h1.congr fun n ↦ ?_)
  exact (mulVec_clusterIterateWith hw hσ hε hA c n).symm

/-- **The coefficients of the dressing are invariant.** -/
theorem mulVec_dressingCoeff {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : IsWeakPerturbationIn σ p ε S A Δ v k d) (hch : IsCentralCharge σ A χ)
    (hc : ‖c‖ ≤ 1) (n : ℕ) :
    Matrix.piKronecker w *ᵥ dressingCoeff σ ε A c n =
      dressingCoeff σ ε A c n := by
  let L : (Config X → ℂ) →L[ℂ] (Config X → ℂ) := LinearMap.toContinuousLinearMap
    ((Matrix.piKronecker w).mulVecLin - LinearMap.id)
  have hL : ∀ T, L T = Matrix.piKronecker w *ᵥ T - T := fun T ↦ rfl
  rw [← sub_eq_zero, ← hL]
  funext x
  have h1 := h.norm_apply_dressingCoeff_le hch hc
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Config X ↦ ℂ) x).comp L) (r := 1 / 2)
    (M := 0) (by norm_num) (by norm_num) (fun z hz ↦ by
      rw [ContinuousLinearMap.comp_apply, hL, h.mulVec_dressing hw hσ hε hA hch (norm_smul_lt_one hc
        (by rw [hz]; norm_num)), sub_self, map_zero, norm_zero]) n
  rw [zero_div] at h1
  exact norm_le_zero_iff.1 h1

variable [DecidableEq ι]

/-- **The truncated dressed vacuum is invariant.** -/
theorem mulVec_truncatedVacuum
    (h : IsWeakPerturbationIn σ 2 ε S A Δ v k d) (hch : IsCentralCharge σ A χ)
    (hc : ‖c‖ ≤ 1) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) :
    Matrix.piKronecker w *ᵥ truncatedVacuum S σ ε A c ρ M =
      truncatedVacuum S σ ε A c ρ M := by
  classical
  set W := Matrix.piKronecker w with hW
  have hord : ∀ n, W *ᵥ orderPart σ ε A c ρ M n =
      orderPart σ ε A c ρ M n := fun n ↦ by
    have h1 := h.mulVec_dressingCoeff hw hσ hε hA hch hc
    rw [orderPart]
    split_ifs
    · rw [Matrix.mulVec_smul, h1]
    · rw [Matrix.mulVec_sub, h.mulVec_dressing hw hσ hε hA hch (norm_smul_lt_one hc (by
        rwa [Complex.norm_real, Real.norm_of_nonneg hρ0])), Matrix.mulVec_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mulVec_smul, h1]
  have hpol : ∀ γ, Commute (ofMatrix W)
      (CreationAlgebra.val σ (polymerElem σ ε A c ρ M γ)) :=
    fun γ ↦ by
      rw [polymerElem, CreationAlgebra.val_of (isCentralFun_polymerFun h hch hc hρ0 hρ _)]
      exact commute_ofMatrix_piKronecker_creation hw hσ (hw.mulVec_part (hord γ.2) γ.1)
  have hprod : ∀ F : Finset (Finset E × ℕ), W *ᵥ CreationAlgebra.vec σ
      (∏ γ ∈ F, polymerElem σ ε A c ρ M γ) = CreationAlgebra.vec σ
        (∏ γ ∈ F, polymerElem σ ε A c ρ M γ) := fun F ↦ by
    have h1 : Commute (ofMatrix W)
        (CreationAlgebra.val σ
          (∏ γ ∈ F, polymerElem σ ε A c ρ M γ)) := by
      induction F using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, map_one]
        exact Commute.one_right _
      | insert γ F hγ ih =>
        rw [Finset.prod_insert hγ, map_mul]
        exact (hpol γ).mul_right ih
    have h2 := congrArg (fun B : L1 (Config X) →L[ℂ] L1 (Config X) ↦ B (ket o)) h1.eq
    simp only [mul_apply_eq_comp, hW, ofMatrix_piKronecker_vacuum hw] at h2
    funext x
    have h3 := congrArg (fun f : L1 (Config X) ↦ f x) h2
    simp only [ofMatrix_apply] at h3
    exact h3
  rw [truncatedVacuum, CreationAlgebra.vec_sum, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun F _ ↦ hprod F

end IsWeakPerturbationIn

end ProductVacuum

end LGT

end

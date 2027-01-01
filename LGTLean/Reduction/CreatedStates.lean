/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandFrame
import LGTLean.Reduction.FalseVacuumTerms
import LGTLean.Reduction.SinglePattern

/-!
# States created by local operators above one pattern

Three estimates for the state `A Ω` that a local operator `A` creates from the ground state `Ω`
above one pattern `p`.

* After the transformation, `Ω` is close to `1_p`: an eigenvector of `H₀ + ∑_X V_X + W` with a small
  eigenvalue is a multiple of `1_p` up to the size of `W`
  (`LGT.PatternGap.norm_sub_vacuum_le`).
* A local operator on `X` maps `1_p` to a state whose weight `e^F` is at most `e^{c |X|}`, if
  `F ≤ c |X|` on the configurations that agree with `p` outside `X`
  (`LGT.PatternGap.norm_weightOp_vacuum_le`).
* If the frame `Z` of a band is close to the projection `Q` with the weights, then the matrix
  elements `⟨Z φ, ξ⟩` decay with the value of `F` on the support of `φ`
  (`LGT.PatternGap.norm_inner_frame_sub_le`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

/-- **The frame of a band against a state with a weight.** Let `F` have the value `r` on the support
of `φ = Q φ`, let `‖e^{-F} (Z - Q) e^F‖ ≤ ω`, `‖e^F ξ‖ ≤ c` and `‖e^F ξ'‖ ≤ c'`. Then
`|⟨Z φ, ξ + ξ'⟩ - ⟨φ, ξ⟩| ≤ e^{-r} (ω (c + c') + c') ‖φ‖`. -/
theorem norm_inner_frame_sub_le {X : Type*} {F : X → ℝ} {M r ω c c' : ℝ} (hF : ∀ x, |F x| ≤ M)
    {Z Q : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {φ ξ ξ' : ℓ²(X, ℂ)} (hφ : ∀ x, φ x ≠ 0 → F x = r)
    (hQφ : Q φ = φ) (hZ : ‖expConj (fun x ↦ -F x) M (abs_neg_le hF) (Z - Q)‖ ≤ ω)
    (hξ : ‖weightOp F M hF ξ‖ ≤ c) (hξ' : ‖weightOp F M hF ξ'‖ ≤ c') :
    ‖⟪Z φ, ξ + ξ'⟫_ℂ - ⟪φ, ξ⟫_ℂ‖ ≤ Real.exp (-r) * (ω * (c + c') + c') * ‖φ‖ := by
  set D := weightOp F M hF with hD
  set D' := weightOp (fun x ↦ -F x) M (abs_neg_le hF) with hD'
  have hs : ∀ a b : ℓ²(X, ℂ), ⟪D a, b⟫_ℂ = ⟪a, D b⟫_ℂ := fun a b ↦
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (isSelfAdjoint_mulOp _ _ _ : IsSelfAdjoint D)) a b
  have h1 : ∀ a, D (D' a) = a := DFunLike.congr_fun (weightOp_mul_neg hF (abs_neg_le hF))
  -- the vectors with the weight taken out
  have h2 : D' φ = (Real.exp (-r) : ℂ) • φ := lp.ext (funext fun x ↦ by
    change (Real.exp (-F x) : ℂ) * φ x = (Real.exp (-r) : ℂ) * φ x
    by_cases h : φ x = 0
    · rw [h, mul_zero, mul_zero]
    · rw [hφ x h])
  have h3 : D' ((Z - Q) φ) =
      (Real.exp (-r) : ℂ) • expConj (fun x ↦ -F x) M (abs_neg_le hF) (Z - Q) φ := by
    have h4 : weightOp (fun x ↦ - -F x) M (abs_neg_le (abs_neg_le hF)) φ =
        (Real.exp r : ℂ) • φ := lp.ext (funext fun x ↦ by
      change (Real.exp (- -F x) : ℂ) * φ x = (Real.exp r : ℂ) * φ x
      by_cases h : φ x = 0
      · rw [h, mul_zero, mul_zero]
      · rw [neg_neg, hφ x h])
    change _ = (Real.exp (-r) : ℂ) • D' ((Z - Q) (weightOp _ M _ φ))
    rw [h4, map_smul, map_smul, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, Complex.ofReal_one, one_smul]
  have h5 : ⟪Z φ, ξ + ξ'⟫_ℂ - ⟪φ, ξ⟫_ℂ = ⟪D' ((Z - Q) φ), D ξ + D ξ'⟫_ℂ + ⟪D' φ, D ξ'⟫_ℂ := by
    have h6 : (Z - Q) φ = Z φ - φ := by rw [_root_.sub_apply, hQφ]
    rw [← map_add, ← hs, ← hs, h1, h1, h6, inner_sub_left, inner_add_right φ]
    ring
  have hω : 0 ≤ ω := (norm_nonneg _).trans hZ
  have he : ‖(Real.exp (-r) : ℂ)‖ = Real.exp (-r) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h7 : ‖D' ((Z - Q) φ)‖ ≤ Real.exp (-r) * (ω * ‖φ‖) := by
    rw [h3, norm_smul, he]
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hZ (norm_nonneg _))) (Real.exp_pos _).le
  have h8 : ‖D' φ‖ = Real.exp (-r) * ‖φ‖ := by rw [h2, norm_smul, he]
  have hc : 0 ≤ c := (norm_nonneg _).trans hξ
  have hc' : 0 ≤ c' := (norm_nonneg _).trans hξ'
  rw [h5]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_inner_le_norm _ _).trans
    (mul_le_mul h7 ((norm_add_le _ _).trans (add_le_add hξ hξ')) (norm_nonneg _) (by positivity)))
      ((norm_inner_le_norm _ _).trans (mul_le_mul h8.le hξ' (norm_nonneg _)
        (by positivity)))).trans (le_of_eq ?_))
  ring

section Vacuum

variable {𝔼 κ B : Type*} [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
  {p : 𝔼 → κ} {J : ℝ}

/-- **A local operator on the pattern, with a weight.** If `A` has no matrix elements between
configurations that differ outside `X`, has the bound `α` relative to the energy, and `F ≤ t` on the
configurations that agree with `p` outside `X`, then `‖e^F A 1_p‖ ≤ e^t α J`. -/
theorem norm_weightOp_vacuum_le (hJ : 0 ≤ J) (hp : ∀ b, h b p = 0) {X : Finset 𝔼}
    {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {α t : ℝ}
    (hloc : ∀ x y, (∃ e ∉ X, x e ≠ y e) → A (ketL2 y) x = 0) (hA : HasEnergyColumn h I J X A α)
    {F : (𝔼 → κ) → ℝ} {M : ℝ} (hF : ∀ x, |F x| ≤ M)
    (ht : ∀ x, (∀ e ∉ X, x e = p e) → F x ≤ t) :
    ‖weightOp F M hF (A (ketL2 p))‖ ≤ Real.exp t * (α * J) := by
  classical
  have h0 : energyLabel h I X p = 0 := funext fun b ↦ by
    rw [energyLabel, hp b, ite_self]
    rfl
  -- the norm without the weight
  have h1 : ‖A (ketL2 p)‖ ≤ α * J := by
    have h2 := HasColumn.norm_mul_labelCut_le hA 0
    simp only [labelEnergy_zero, max_eq_right hJ] at h2
    have h3 : labelCut (energyLabel h I X) 0 (ketL2 p) = ketL2 p := by
      rw [labelCut_ketL2, ite_eq_left h0]
    have h4 : A (ketL2 p) = (A * labelCut (energyLabel h I X) 0) (ketL2 p) := by
      change _ = A (labelCut _ 0 (ketL2 p))
      rw [h3]
    rw [h4]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LocalCutoff.norm_ketL2_eq_one, mul_one]
    exact h2
  have h5 : ‖weightOp F M hF (A (ketL2 p))‖ ≤ Real.exp t * ‖A (ketL2 p)‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, ← tsum_norm_sq, ← tsum_norm_sq, ← tsum_mul_left]
    refine (summable_norm_sq _).tsum_le_tsum (fun x ↦ ?_) ((summable_norm_sq _).mul_left _)
    rw [weightOp_apply, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    by_cases hx : ∀ e ∉ X, x e = p e
    · gcongr
      exact ht x hx
    · push Not at hx
      rw [hloc x p hx]
      simp
  exact h5.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)

variable [Fintype 𝔼] {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {W : ConfigL2 𝔼 κ →L[ℂ]
  ConfigL2 𝔼 κ} {c A η : ℝ}

/-- **The ground state after the transformation is close to the pattern.** Let the `V_X` vanish on
the patterns, with the bound `A ≤ 1/4` relative to the energy, let `‖W‖ ≤ η`, and let the energies
vanish together in `p` only. If `(H₀ + ∑_X V_X + W) χ = E χ` with `|E| ≤ η` and `‖χ‖ = 1`, then
`‖χ - χ(p) 1_p‖ ≤ 4 η / J`. -/
theorem norm_sub_vacuum_le (hV : IsBoundedFamily h I J 𝒞 V v) (hVs : ∀ X, IsSelfAdjoint (V X))
    (hVP : ∀ X, V X * patternCut h I X = 0) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hJ : 0 < J)
    (hI : ∀ b, (I b).Nonempty) (hc : 0 ≤ c) (hv : HasWeight c v A) (hA : A ≤ 1 / 4)
    (hW : ‖W‖ ≤ η) (hp : ∀ b, h b p = 0) (hpu : ∀ x, (∀ b, h b x = 0) → x = p) {E : ℝ}
    (hE : |E| ≤ η) {χ : ConfigL2 𝔼 κ} (hχ : ‖χ‖ = 1)
    (heig : ∀ x, ((∑ b, h b x : ℝ) : ℂ) * χ x + (∑ X, V X) χ x + W χ x = E * χ x) :
    ‖χ - χ p • ketL2 p‖ ≤ 4 * η / J := by
  classical
  have hpos : ∀ b x, 0 ≤ h b x := fun b x ↦ by
    rcases hh b x with h0 | h0
    exacts [h0.ge, hJ.le.trans h0]
  set u := χ - χ p • ketL2 p with hu
  have hup : u p = 0 := by
    change χ p - χ p * ketL2 p p = 0
    rw [ketL2_apply, ite_eq_left rfl, mul_one, sub_self]
  have hux : ∀ x, x ≠ p → u x = χ x := fun x hx ↦ by
    change χ x - χ p * ketL2 p x = χ x
    rw [ketL2_apply, ite_eq_right hx, mul_zero, sub_zero]
  have hdp : ∑ b, h b p = 0 := Finset.sum_eq_zero fun b _ ↦ hp b
  have hdx : ∀ x, x ≠ p → J ≤ ∑ b, h b x := fun x hx ↦ by
    obtain ⟨b, hb⟩ : ∃ b, h b x ≠ 0 := by
      by_contra! h0
      exact hx (hpu x h0)
    exact ((hh b x).resolve_left hb).trans
      (Finset.single_le_sum (fun b _ ↦ hpos b x) (Finset.mem_univ b))
  -- the interaction vanishes on the pattern
  have hVp : (∑ X, V X) (ketL2 p) = 0 := by
    rw [_root_.sum_apply]
    refine Finset.sum_eq_zero fun X _ ↦ apply_ketL2_eq_zero_of_pattern (hVP X) (funext fun b ↦ ?_)
    rw [energyLabel, hp b, ite_self]
    rfl
  have hVu : (∑ X, V X) χ = (∑ X, V X) u := by
    rw [hu, map_sub, map_smul, hVp, smul_zero, sub_zero]
  set z := (E : ℂ) • χ - W χ - (∑ X, V X) u with hz
  have hz' : ∀ x, z x = ((∑ b, h b x : ℝ) : ℂ) * u x := fun x ↦ by
    change (E : ℂ) * χ x - W χ x - (∑ X, V X) u x = _
    rw [← heig x, ← hVu]
    by_cases hx : x = p
    · rw [hx, hup, hdp]; simp
    · rw [hux x hx]; ring
  have hsum : HasSum (fun x ↦ (∑ b, h b x) * ‖u x‖ ^ 2) (⟪u, z⟫_ℂ).re := by
    refine (Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) u z)).congr_fun fun x ↦ ?_
    rw [hz', RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have h1 := hV.abs_inner_sum_le hVs hVP hh hJ hI hc hv hsum.summable
  rw [hsum.tsum_eq] at h1
  have h2 : J * ‖u‖ ^ 2 ≤ (⟪u, z⟫_ℂ).re := by
    rw [← hsum.tsum_eq, ← tsum_norm_sq, ← tsum_mul_left]
    refine ((summable_norm_sq u).mul_left J).tsum_le_tsum (fun x ↦ ?_) hsum.summable
    by_cases hx : x = p
    · rw [hx, hup]; simp
    · exact mul_le_mul_of_nonneg_right (hdx x hx) (sq_nonneg _)
  have h3 : (⟪u, z⟫_ℂ).re + (⟪u, (∑ X, V X) u⟫_ℂ).re ≤ ‖u‖ * (2 * η) := by
    have h4 : ⟪u, z⟫_ℂ + ⟪u, (∑ X, V X) u⟫_ℂ = ⟪u, (E : ℂ) • χ - W χ⟫_ℂ := by
      rw [← inner_add_right, hz, sub_add_cancel]
    rw [← Complex.add_re, h4]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
    refine (norm_sub_le _ _).trans ?_
    have h5 : ‖(E : ℂ) • χ‖ ≤ η := by
      rw [norm_smul, hχ, mul_one, Complex.norm_real]
      exact hE
    have h6 : ‖W χ‖ ≤ η := (W.le_opNorm χ).trans (by rw [hχ, mul_one]; exact hW)
    linarith
  have h4 := (abs_le.1 h1).1
  have hu0 : 0 ≤ J * ‖u‖ ^ 2 := by positivity
  have h5 : A * (⟪u, z⟫_ℂ).re ≤ 1 / 4 * (⟪u, z⟫_ℂ).re :=
    mul_le_mul_of_nonneg_right hA (hu0.trans h2)
  have h6 : 3 / 4 * (J * ‖u‖ ^ 2) ≤ ‖u‖ * (2 * η) := by linarith
  have hη : 0 ≤ η := (abs_nonneg _).trans hE
  rw [le_div_iff₀ hJ]
  rcases (norm_nonneg u).eq_or_lt with h7 | h7
  · rw [← h7]; linarith
  · have h8 : 3 / 4 * (J * ‖u‖) ≤ 2 * η := by
      refine le_of_mul_le_mul_left ?_ h7
      linarith
    linarith

end Vacuum

end PatternGap

end LGT

end

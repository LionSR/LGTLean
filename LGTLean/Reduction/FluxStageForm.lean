/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FluxTwoSteps
import LGTLean.Reduction.PatternVacua

/-!
# The energies of the effective operator above a degenerate low space

Let `H = H₀ + ∑_X T_X` be as in `LGTLean/Reduction/FluxTwoSteps.lean`, with terms of size `a`, and
let `F` be the effective terms of the orders two to four. For a loss `4 δ` of the exponential weight
there is a unitary operator `U` such that for `r = a / δ ≤ 1 / 400` and every state `ψ` of finite
energy, with `χ = U ψ` and `D = ⟨χ, H₀ χ⟩`,

`|⟨ψ, H ψ⟩ - D - ∑_X ⟨χ, P_X F_X P_X χ⟩| ≤ 100 a D + 3 · 10⁹ r⁴ a J |𝔼| ‖ψ‖²`

(`LGT.PatternGap.exists_effective_form`). So `H` is bounded below by
`(1 - 100 a) H₀ + ∑_X P_X F_X P_X` up to an error of the fifth order for every site, and on the
images under `U*` of the states without energy `H` is `∑_X P_X F_X P_X` up to such an error. The
constants do not depend on the number of sites.

The creators that remain after the two steps have the third order `u`. Between a state and its part
without energy they contribute `2 u J ‖ψ‖ ‖(1 - P) χ‖ ≤ u (D / η + η J ‖ψ‖²)`
(`LGT.PatternGap.abs_inner_creatorPair_le`), which with `η` of the second order is a small part of
the energy and a term of the fifth order.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {τ k ℓ : Finset 𝔼 → ℝ} {c a u δ η : ℝ}

omit [Fintype 𝔼] in
/-- The part of a state with energy inside `X`. -/
theorem mul_sq_norm_sub_patternCut_le (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (X : Finset 𝔼)
    {χ : ConfigL2 𝔼 κ} (hχ : Summable fun x ↦ labelEnergy (energyLabel h I X x) * ‖χ x‖ ^ 2) :
    J * ‖χ - patternCut h I X χ‖ ^ 2 ≤
      ∑' x, labelEnergy (energyLabel h I X x) * ‖χ x‖ ^ 2 := by
  classical
  rw [← tsum_norm_sq, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun x ↦ ?_) ((FluxTail.hasSum_norm_sq _).summable.mul_left J) hχ
  rw [lp.coeFn_sub, Pi.sub_apply, patternCut, labelCut_apply]
  rcases labelEnergy_zero_or_le (I := I) (X := X) hh x with h0 | h0
  · rw [ite_eq_left h0, sub_self, norm_zero]
    simpa using mul_nonneg (labelEnergy_nonneg (energyLabel h I X x)) (sq_nonneg ‖χ x‖)
  · by_cases h1 : energyLabel h I X x = 0
    · rw [ite_eq_left h1, sub_self, norm_zero]
      simpa using mul_nonneg (labelEnergy_nonneg (energyLabel h I X x)) (sq_nonneg ‖χ x‖)
    · rw [ite_eq_right h1, sub_zero]
      exact mul_le_mul_of_nonneg_right h0 (sq_nonneg _)

omit [Fintype 𝔼] in
/-- **The quadratic form of a creator and its adjoint.** -/
theorem abs_inner_creatorPair_le (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hJ : 0 < J) (hη : 0 < η)
    {X : Finset 𝔼} {o : ℝ} (ho : 0 ≤ o)
    (hk : HasColumn (energyLabel h I X) 1 (creatorPart h I X (T X)) fun _ ↦ o * J)
    {χ : ConfigL2 𝔼 κ} (hχ : Summable fun x ↦ labelEnergy (energyLabel h I X x) * ‖χ x‖ ^ 2) :
    |(⟪χ, creatorPair h I T X χ⟫_ℂ).re| ≤
      o * (∑' x, labelEnergy (energyLabel h I X x) * ‖χ x‖ ^ 2) / η + η * (o * J * ‖χ‖ ^ 2) := by
  set K := creatorPart h I X (T X) with hK
  have hn : ‖K‖ ≤ o * J := hk.norm_le (l := 0) creatorPart_mul_patternCut
  have h1 : (⟪χ, creatorPair h I T X χ⟫_ℂ).re = 2 * (⟪χ, K χ⟫_ℂ).re := by
    change (⟪χ, K χ + star K χ⟫_ℂ).re = _
    rw [inner_add_right, Complex.add_re,
      show ⟪χ, star K χ⟫_ℂ = ⟪K χ, χ⟫_ℂ from ContinuousLinearMap.adjoint_inner_right K χ χ,
      ← inner_conj_symm (K χ) χ, Complex.conj_re]
    ring
  have h2 : ⟪χ, K χ⟫_ℂ = ⟪χ - patternCut h I X χ, K χ⟫_ℂ := by
    have h3 : ⟪patternCut h I X χ, K χ⟫_ℂ = 0 := by
      have h4 : ⟪patternCut h I X χ, K χ⟫_ℂ = ⟪χ, star (patternCut h I X) (K χ)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right (patternCut h I X) χ (K χ)).symm
      rw [h4, star_patternCut, show patternCut h I X (K χ) = (patternCut h I X * K) χ from rfl,
        patternCut_mul_creatorPart]
      exact inner_zero_right _
    rw [inner_sub_left, h3, sub_zero]
  set p := ‖χ - patternCut h I X χ‖ with hp
  have hp0 : 0 ≤ p := norm_nonneg _
  have h3 : |(⟪χ, K χ⟫_ℂ).re| ≤ p * (o * J * ‖χ‖) := by
    rw [h2]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    exact mul_le_mul_of_nonneg_left ((K.le_opNorm χ).trans
      (mul_le_mul_of_nonneg_right hn (norm_nonneg _))) hp0
  have h4 := mul_sq_norm_sub_patternCut_le hh X hχ
  have h5 : 2 * (p * ‖χ‖) ≤ p ^ 2 / η + η * ‖χ‖ ^ 2 := by
    have h6 : 0 ≤ (p - η * ‖χ‖) ^ 2 / η := by positivity
    have h7 : (p - η * ‖χ‖) ^ 2 / η = p ^ 2 / η + η * ‖χ‖ ^ 2 - 2 * (p * ‖χ‖) := by
      field_simp
      ring
    linarith
  rw [h1, abs_mul, abs_two]
  calc 2 * |(⟪χ, K χ⟫_ℂ).re| ≤ 2 * (p * (o * J * ‖χ‖)) := by linarith
    _ = o * J * (2 * (p * ‖χ‖)) := by ring
    _ ≤ o * J * (p ^ 2 / η + η * ‖χ‖ ^ 2) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = o * (J * p ^ 2) / η + η * (o * J * ‖χ‖ ^ 2) := by ring
    _ ≤ _ := by gcongr

omit [Fintype B] in
/-- The sum of the bounds over the sets that are not empty. -/
theorem sum_le_card_mul (hk0 : ∀ X, 0 ≤ k X) (hc : 0 ≤ c) (hk : HasWeight c k u) :
    ∑ X with X.Nonempty, k X ≤ Fintype.card 𝔼 * u := by
  calc ∑ X with X.Nonempty, k X ≤ ∑ X : Finset 𝔼, ∑ e : 𝔼, if e ∈ X then k X else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun X _ ↦ ?_
        split_ifs with hX
        · obtain ⟨e, he⟩ := hX
          refine le_trans (le_of_eq (ite_eq_left he).symm)
            (Finset.single_le_sum (f := fun e ↦ if e ∈ X then k X else 0) (fun e _ ↦ ?_)
              (Finset.mem_univ e))
          split_ifs
          exacts [hk0 X, le_rfl]
        · refine Finset.sum_nonneg fun e _ ↦ ?_
          split_ifs
          exacts [hk0 X, le_rfl]
    _ = ∑ e : 𝔼, ∑ X with e ∈ X, k X := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ ↦ (Finset.sum_filter _ _).symm
    _ ≤ ∑ _e : 𝔼, u := Finset.sum_le_sum fun e _ ↦ le_trans (Finset.sum_le_sum fun X _ ↦
        le_mul_of_one_le_left (hk0 X) (Real.one_le_exp (by positivity))) (hk e)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/-- **The quadratic form of a stage** is that of its terms between the states without energy, up to
a small part of the energy and a constant for every site. -/
theorem IsFluxStage.abs_inner_sub_le {τ : Finset 𝔼 → ℝ} (hs : IsFluxStage h I J 𝒞 c a u T τ k)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hJ : 0 < J) (hI : ∀ b, (I b).Nonempty) (hc : 0 ≤ c)
    (hT₀ : T ∅ = 0) (hη : 0 < η) {χ : ConfigL2 𝔼 κ}
    (hχ : Summable fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) :
    |(⟪χ, (∑ X, T X) χ⟫_ℂ).re - (⟪χ, (∑ X, patternPart h I X (T X)) χ⟫_ℂ).re| ≤
      (a + u / η) * ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2 +
        η * u * J * Fintype.card 𝔼 * ‖χ‖ ^ 2 := by
  have hpos : ∀ b x, 0 ≤ h b x := fun b x ↦ by
    rcases hh b x with h0 | h0
    exacts [h0.ge, hJ.le.trans h0]
  set D := ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2 with hD
  have hsplit : ∑ X, T X = ∑ X, patternPart h I X (T X) +
      (∑ X, excitedPart h I X (T X) + ∑ X, creatorPair h I T X) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    conv_lhs => rw [← parts_add (h := h) (I := I) (X := X) (hs.isSelfAdjoint X)]
    rw [creatorPair]
    abel
  rw [hsplit, _root_.add_apply, _root_.add_apply, inner_add_right, inner_add_right, Complex.add_re,
    Complex.add_re, add_sub_cancel_left]
  -- the excited part
  have h1 : |(⟪χ, (∑ X, excitedPart h I X (T X)) χ⟫_ℂ).re| ≤ a * D := by
    rw [_root_.sum_apply, inner_sum, Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun X _ ↦ ?_).trans
      (sum_mul_labelEnergy_le hpos hI hc hs.bounded.nonneg hs.weight hχ))
    exact PatternGap.abs_inner_le hh (isSelfAdjoint_excitedPart (hs.isSelfAdjoint X))
      (hasEnergyColumn_excitedPart hJ.le (hs.bounded.nonneg X) (hs.bounded.column X))
      (hs.bounded.nonneg X) excitedPart_mul_patternCut (summable_labelEnergy hpos hχ X)
  -- the creators
  have h2 : |(⟪χ, (∑ X, creatorPair h I T X) χ⟫_ℂ).re| ≤
      u / η * D + η * u * J * Fintype.card 𝔼 * ‖χ‖ ^ 2 := by
    have h3 : ∑ X, creatorPair h I T X = ∑ X with X.Nonempty, creatorPair h I T X := by
      refine (Finset.sum_filter_of_ne fun X _ hX ↦ ?_).symm
      by_contra h4
      rw [Finset.not_nonempty_iff_eq_empty] at h4
      subst h4
      exact hX (by rw [creatorPair, hT₀]; simp [creatorPart])
    rw [h3, _root_.sum_apply, inner_sum, Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun X _ ↦
      abs_inner_creatorPair_le hh hJ hη (hs.creator_nonneg X) (hs.creator_column X)
        (summable_labelEnergy hpos hχ X)).trans ?_)
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [← Finset.sum_div, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right (le_trans ?_
        (sum_mul_labelEnergy_le hpos hI hc hs.creator_nonneg hs.creator_weight hχ)) hη.le
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun X _ _ ↦
        mul_nonneg (hs.creator_nonneg X)
          (tsum_nonneg fun x ↦ mul_nonneg (labelEnergy_nonneg _) (sq_nonneg _))
    · have h4 := sum_le_card_mul hs.creator_nonneg hc hs.creator_weight
      calc _ = η * J * ‖χ‖ ^ 2 * ∑ X with X.Nonempty, k X := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun X _ ↦ by ring
        _ ≤ η * J * ‖χ‖ ^ 2 * (Fintype.card 𝔼 * u) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
  calc _ ≤ a * D + (u / η * D + η * u * J * Fintype.card 𝔼 * ‖χ‖ ^ 2) :=
        (abs_add_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

omit [Fintype B] in
/-- The quadratic form of a family of bounded operators. -/
theorem abs_inner_sum_le_card {L : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hL₀ : L ∅ = 0) (hℓ0 : ∀ X, 0 ≤ ℓ X) (hL : ∀ X, ‖L X‖ ≤ ℓ X * J) (hJ : 0 < J) (hc : 0 ≤ c)
    (hℓ : HasWeight c ℓ u) (χ : ConfigL2 𝔼 κ) :
    |(⟪χ, (∑ X, L X) χ⟫_ℂ).re| ≤ u * J * Fintype.card 𝔼 * ‖χ‖ ^ 2 := by
  have h3 : ∑ X, L X = ∑ X with X.Nonempty, L X := by
    refine (Finset.sum_filter_of_ne fun X _ hX ↦ ?_).symm
    by_contra h4
    rw [Finset.not_nonempty_iff_eq_empty] at h4
    exact hX (h4 ▸ hL₀)
  rw [h3]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have h4 : ‖∑ X with X.Nonempty, L X‖ ≤ Fintype.card 𝔼 * u * J := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun X _ ↦ hL X).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_le_card_mul hℓ0 hc hℓ) hJ.le
  calc _ ≤ ‖χ‖ * (Fintype.card 𝔼 * u * J * ‖χ‖) := mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.le_opNorm _ χ).trans
          (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

/-- **The energies of the effective operator above a degenerate low space**, with an error of the
fifth order for every site. The terms `T` have the size `a`, no elements between the states without
energy, and the conditions do not depend on the number of sites. The unitary operator `U` and its
adjoint preserve the domain of `H₀` and every closed subspace that the local operators preserve. -/
theorem exists_effective_form (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hI : ∀ b, (I b).Nonempty)
    (hT : IsBoundedFamily h I J 𝒞 T τ)
    (hTs : ∀ X, IsSelfAdjoint (T X)) (hTP : ∀ X, patternPart h I X (T X) = 0) (hT₀ : T ∅ = 0)
    (hτw : HasWeight c τ a) (ha0 : 0 < a) (hδ : 0 < δ) (ha : a ≤ δ / 400) (hc : 4 * δ ≤ c) :
    ∃ U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ),
      (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
        (∀ X, ∀ A ∈ 𝒞 X, ∀ ψ ∈ F, A ψ ∈ F) → (∀ ψ ∈ F, U ψ ∈ F) ∧ ∀ ψ ∈ F, star U ψ ∈ F) ∧
      (∀ χ ξ : ConfigL2 𝔼 κ, (∀ x, ξ x = ((∑ b, h b x : ℝ) : ℂ) * χ x) →
        ∃ φ : ConfigL2 𝔼 κ, ∀ x, φ x = ((∑ b, h b x : ℝ) : ℂ) * (star U χ) x) ∧
      ∀ ψ φ : ConfigL2 𝔼 κ, (∀ x, φ x = ((∑ b, h b x : ℝ) : ℂ) * ψ x) →
        (Summable fun x ↦ (∑ b, h b x) * ‖U ψ x‖ ^ 2) ∧
        |(⟪ψ, φ + (∑ X, T X) ψ⟫_ℂ).re - ∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2 -
          (⟪U ψ, (∑ X, patternPart h I X (effectiveTerms I hJ hh T X)) (U ψ)⟫_ℂ).re| ≤
          100 * a * ∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2 +
            3 * 10 ^ 9 * (a / δ) ^ 4 * a * J * Fintype.card 𝔼 * ‖ψ‖ ^ 2 := by
  obtain ⟨U, T', L, τ', k, ℓ, hs, hT'₀, hL, hℓ0, hLn, hℓw, hU, hF, -⟩ :=
    exists_effective_fourth h𝒞 hJ hh hT hTs hTP hT₀ hτw ha0.le hδ ha hc
  have hc0 : 0 ≤ c - 4 * δ := by linarith
  have hr0 : 0 < a / δ := by positivity
  have hL₀ : L ∅ = 0 := by
    have h1 := hL ∅
    rw [hT'₀, effectiveTerms_empty] at h1
    simpa [patternPart] using h1.symm
  have hU2 : ∀ ψ, star U (U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU.mem_unitary).1
  have hUin : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := fun ψ φ ↦ by
    rw [← show ⟪star U (U ψ), φ⟫_ℂ = ⟪U ψ, U φ⟫_ℂ from
      ContinuousLinearMap.adjoint_inner_left U φ (U ψ), hU2]
  have hUnorm : ∀ ψ, ‖U ψ‖ = ‖ψ‖ := fun ψ ↦ by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, hUin]
  refine ⟨U, hU.mem_unitary, fun F hFc hF₀ ↦ ⟨hF F hFc hF₀,
    star_apply_mem_of_forall h𝒞.star_mem hF hFc hF₀⟩, hU.exists_star, fun ψ φ hφ ↦ ?_⟩
  set χ := U ψ with hχ
  let v : ConfigL2 𝔼 κ := U (φ + (∑ X, T X) ψ) - (∑ X, T' X) χ
  have hv : ∀ x, v x = ((∑ b, h b x : ℝ) : ℂ) * χ x := fun x ↦ by
    have h1 := hU.isConjugate ψ φ hφ x
    rw [← map_add] at h1
    change U (φ + (∑ X, T X) ψ) x - (∑ X, T' X) χ x = _
    rw [h1]
    exact add_sub_cancel_right _ _
  have hsum : Summable fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2 := by
    refine ((Complex.hasSum_re (lp.summable_inner χ v).hasSum).summable).congr fun x ↦ ?_
    rw [hv x, RCLike.inner_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  refine ⟨hsum, ?_⟩
  have hD := tsum_diag_eq_inner hv
  set D := ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2 with hDdef
  have hD0 : 0 ≤ D := tsum_nonneg fun x ↦ mul_nonneg (Finset.sum_nonneg fun b _ ↦ by
    rcases hh b x with h0 | h0
    exacts [h0.ge, hJ.le.trans h0]) (sq_nonneg _)
  have h1 : (⟪ψ, φ + (∑ X, T X) ψ⟫_ℂ).re = D + (⟪χ, (∑ X, T' X) χ⟫_ℂ).re := by
    rw [← hUin, ← hχ, hD, ← Complex.add_re, ← inner_add_right]
    congr 2
    exact (sub_add_cancel _ _).symm
  have h2 : (⟪χ, (∑ X, patternPart h I X (T' X)) χ⟫_ℂ).re =
      (⟪χ, (∑ X, patternPart h I X (effectiveTerms I hJ hh T X)) χ⟫_ℂ).re +
        (⟪χ, (∑ X, L X) χ⟫_ℂ).re := by
    rw [Finset.sum_congr rfl fun X _ ↦ hL X, Finset.sum_add_distrib, _root_.add_apply,
      inner_add_right, Complex.add_re]
  have h3 := hs.abs_inner_sub_le hh hJ hI hc0 hT'₀
    (show (0 : ℝ) < 1000 * (a / δ) ^ 2 by positivity) hsum
  have h4 := abs_inner_sum_le_card hL₀ hℓ0 hLn hJ hc0 hℓw χ
  rw [← hDdef] at h3
  rw [h2] at h3
  rw [h1, ← hUnorm ψ, ← hχ]
  have h5 : 9 * 10 ^ 4 * (a / δ) ^ 2 * a / (1000 * (a / δ) ^ 2) = 90 * a := by
    field_simp
    norm_num
  rw [h5] at h3
  have h6 : 0 ≤ (a / δ) ^ 4 * a * J * Fintype.card 𝔼 * ‖χ‖ ^ 2 := by positivity
  have h7 : 0 ≤ a * D := by positivity
  rw [abs_le] at h3 h4 ⊢
  constructor <;> nlinarith

end PatternGap

end LGT

end

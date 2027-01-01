/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EffectiveSecondOrder

/-!
# Four steps above a degenerate low space

Two local Schrieffer–Wolff steps bring `H₀ + ∑_X T_X` to a form with the effective terms of
`LGTLean/Reduction/FluxTwoSteps.lean` between the states without energy, but the terms that create
energy still have the third order `a³ J`. For a second change of scale, to energies of the fourth
order, they have to be smaller. Two more steps of the same kind make them `O(a⁵ J)`. They change the
terms between the states without energy by the square of the creators, `O(a⁵ J)` with room to spare
(`LGT.PatternGap.exists_effective_stage`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {τ k : Finset 𝔼 → ℝ} {c a u δ : ℝ}

/-- **One step and the low space**: the terms between the states without energy change by the square
of the creators. -/
theorem IsFluxStage.exists_next_low (hs : IsFluxStage h I J 𝒞 c a u T τ k)
    (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hδ : 0 < δ)
    (hc : 2 * δ ≤ c) (hu0 : 0 ≤ u) (hua : u ≤ a) (hu : u ≤ δ / 400) :
    ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
      (T' L : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (τ' k' ℓ : Finset 𝔼 → ℝ),
      IsFluxStage h I J 𝒞 (c - 2 * δ) (a + 2 * u + 150 * (u / δ) * a) (150 * (u / δ) * a)
        T' τ' k' ∧
      (∀ X, patternPart h I X (T' X) = patternPart h I X (T X) + L X) ∧
      (∀ X, 0 ≤ ℓ X) ∧ (∀ X, ‖L X‖ ≤ ℓ X * J) ∧
      HasWeight (c - 2 * δ) ℓ (24 * (u * u / δ) + 16000 * (u / δ) ^ 2 * a) ∧
      IsEquivalent (fun x ↦ ∑ b, h b x) U (∑ X, T X) (∑ X, T' X) ∧
      (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
        (∀ X, ∀ A ∈ 𝒞 X, ∀ ψ ∈ F, A ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
      (∀ 𝓕 : (Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) → Prop,
        IsStepStable h I hJ hh 𝓕 → 𝓕 T → 𝓕 T') ∧ IsNearlyLocal 𝒞 (4 * u) U := by
  obtain ⟨U, Q, q, α, hQ, hQw, hA, hAw, hs', hU, hF, -, hN, -, -, hser⟩ :=
    hs.exists_next h𝒞 hJ hh hδ hc hu0 hua hu
  -- the commutator of the generator with the creators
  have hS := fluxGenerator_mem h𝒞 hJ hh hs.bounded.mem
  have ho0 : ∀ X, 0 ≤ 2 * k X := fun X ↦ mul_nonneg zero_le_two (hs.creator_nonneg X)
  have hKb : IsBoundedFamily h I J 𝒞 (creatorPair h I T) fun X ↦ 2 * k X :=
    ⟨creatorPair_mem h𝒞 hs.bounded.mem, ho0, fun X ↦ by
      have h1 := hasColumn_star (creatorPart_mul_patternCut (h := h) (I := I) (X := X) (T := T X))
        (mul_nonneg (hs.creator_nonneg X) hJ.le) (g := 1) zero_le_one (hs.creator_column X)
      refine (HasColumn.add (hs.creator_column X) h1 fun _ ↦ zero_le_one).mono fun l ↦ ?_
      rw [Pi.one_apply, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left (le_max_right (labelEnergy l) J)
        (hs.creator_nonneg X)]⟩
  have h2 := hKb.comm h𝒞.toIsLocalSpace hJ hS ho0
    fun X ↦ hasRaise_fluxGenerator h𝒞 hJ hh hs.bounded.mem (hs.creator_column X)
  have h3 := (hasWeight_commSize (by linarith) hδ ho0 hKb.nonneg
    (hs.creator_weight.const_mul zero_le_two) (hs.creator_weight.const_mul zero_le_two)
    (by positivity) (by positivity)).const_mul (r := 6) (by norm_num)
  have hC : HasSize h I J 𝒞 (c - 2 * δ)
      (commFamily (fluxGenerator I hJ hh T) (creatorPair h I T)) (48 * (u * u / δ)) :=
    HasSize.mono ⟨_, h2, h3⟩ (by linarith) (le_of_eq (by ring))
  obtain ⟨w, hw, hww⟩ := (hC.smul (2⁻¹ : ℂ)).add ⟨q, hQ, hQw⟩
  refine ⟨U, _, fun X ↦ patternPart h I X ((2⁻¹ : ℂ) •
    commFamily (fluxGenerator I hJ hh T) (creatorPair h I T) X + Q X), _, α, w, hs', fun X ↦ ?_,
    hw.nonneg, fun X ↦ norm_patternPart_le hJ.le (hw.column X), hww.mono hw.nonneg le_rfl ?_, hU,
    hF, fun 𝓕 h𝓕 hT𝓕 ↦ h𝓕.next hT𝓕 hser, hN⟩
  · rw [patternPart_add, patternPart_diagonalPair (hs.isSelfAdjoint X), fluxTerms, add_assoc,
      patternPart_add, patternPart_commFamily_diagonalPair h𝒞 hJ hh hs.bounded.mem
        hs.isSelfAdjoint, zero_add]
  · rw [norm_inv, Complex.norm_ofNat]
    linarith

/-- **Four steps**: the terms between the states without energy are the effective terms up to the
fifth order, and the terms that create energy have the fifth order. The new terms have every
property of the families that the operations of a step preserve, such as the invariance under a
symmetry, and the unitary operator is nearly local. -/
theorem exists_effective_stage (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hT : IsBoundedFamily h I J 𝒞 T τ)
    (hTs : ∀ X, IsSelfAdjoint (T X)) (hTP : ∀ X, patternPart h I X (T X) = 0) (hT₀ : T ∅ = 0)
    (hτw : HasWeight c τ a) (ha0 : 0 ≤ a) (hδ : 0 < δ) (ha : a ≤ δ / 10 ^ 4) (hc : 8 * δ ≤ c) :
    ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
      (T' L : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (τ' k ℓ : Finset 𝔼 → ℝ),
      IsFluxStage h I J 𝒞 (c - 8 * δ) (8 * a) (10 ^ 11 * (a / δ) ^ 4 * a) T' τ' k ∧
      (∀ X, patternPart h I X (T' X) =
        patternPart h I X (effectiveTerms I hJ hh T X) + L X) ∧
      (∀ X, 0 ≤ ℓ X) ∧ (∀ X, ‖L X‖ ≤ ℓ X * J) ∧
      HasWeight (c - 8 * δ) ℓ (3 * 10 ^ 9 * (a / δ) ^ 4 * a) ∧
      IsEquivalent (fun x ↦ ∑ b, h b x) U (∑ X, T X) (∑ X, T' X) ∧
      (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
        (∀ X, ∀ A ∈ 𝒞 X, ∀ ψ ∈ F, A ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
      (∀ 𝓕 : (Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) → Prop,
        IsStepStable h I hJ hh 𝓕 → 𝓕 T → 𝓕 T') ∧ IsNearlyLocal 𝒞 (7 * a) U := by
  obtain ⟨U₂, T₂, L₂, τ₂, k₂, ℓ₂, hs₂, -, hL₂, hℓ₂0, hL₂n, hℓ₂w, hU₂, hF₂, hS₂, hN₂⟩ :=
    exists_effective_fourth h𝒞 hJ hh hT hTs hTP hT₀ hτw ha0 hδ (by linarith) (by linarith)
  set r := a / δ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / 10 ^ 4 := by rw [hr, div_le_iff₀ hδ]; linarith
  have har : a = r * δ := by rw [hr]; field_simp
  have hr2 : r ^ 2 ≤ (1 / 10 ^ 4) ^ 2 := pow_le_pow_left₀ hr0 hr1 2
  have hr3 : r ^ 3 ≤ (1 / 10 ^ 4) ^ 3 := pow_le_pow_left₀ hr0 hr1 3
  have hr4 : r ^ 4 ≤ (1 / 10 ^ 4) ^ 4 := pow_le_pow_left₀ hr0 hr1 4
  -- the third step
  have hu₂ : 9 * 10 ^ 4 * r ^ 2 * a ≤ a / 1000 := by nlinarith
  have hu₂0 : 0 ≤ 9 * 10 ^ 4 * r ^ 2 * a := by positivity
  obtain ⟨U₃, T₃, L₃, τ₃, k₃, ℓ₃, hs₃, hL₃, hℓ₃0, hL₃n, hℓ₃w, hU₃, hF₃, hS₃, hN₃⟩ :=
    hs₂.exists_next_low h𝒞 hJ hh hδ (by linarith) hu₂0 (by linarith) (by linarith)
  have e₃ : 150 * (9 * 10 ^ 4 * r ^ 2 * a / δ) * (6 * a) = 81 * 10 ^ 6 * r ^ 3 * a := by
    rw [har]; field_simp; ring
  rw [e₃] at hs₃
  have hu₃ : 81 * 10 ^ 6 * r ^ 3 * a ≤ a / 1000 := by nlinarith
  have hs₃' := hs₃.mono (c' := c - 6 * δ) (a' := 7 * a) (by linarith) (by linarith) le_rfl
  -- the fourth step
  obtain ⟨U₄, T₄, L₄, τ₄, k₄, ℓ₄, hs₄, hL₄, hℓ₄0, hL₄n, hℓ₄w, hU₄, hF₄, hS₄, hN₄⟩ :=
    hs₃'.exists_next_low h𝒞 hJ hh hδ (by linarith) (by positivity) (by linarith) (by linarith)
  have e₄ : 150 * (81 * 10 ^ 6 * r ^ 3 * a / δ) * (7 * a) = 85050 * 10 ^ 6 * r ^ 4 * a := by
    rw [har]; field_simp; ring
  rw [e₄] at hs₄
  have hr4a : 0 ≤ r ^ 4 * a := by positivity
  have hu₄ : 85050 * 10 ^ 6 * r ^ 4 * a ≤ a / 1000 := by nlinarith
  refine ⟨U₄ * U₃ * U₂, T₄, fun X ↦ L₂ X + L₃ X + L₄ X, τ₄, k₄, fun X ↦ ℓ₂ X + ℓ₃ X + ℓ₄ X,
    hs₄.mono (by linarith) (by linarith) (by linarith), fun X ↦ ?_,
    fun X ↦ add_nonneg (add_nonneg (hℓ₂0 X) (hℓ₃0 X)) (hℓ₄0 X), fun X ↦ ?_, ?_, ?_,
    fun F hFc hF𝒞 ψ hψ ↦ hF₄ F hFc hF𝒞 _ (hF₃ F hFc hF𝒞 _ (hF₂ F hFc hF𝒞 ψ hψ)),
    fun 𝓕 h𝓕 hT𝓕 ↦ hS₄ 𝓕 h𝓕 (hS₃ 𝓕 h𝓕 (hS₂ 𝓕 h𝓕 hT𝓕)),
    ((hN₄.mul hN₃ (norm_le_one_of_mem_unitary hU₃.mem_unitary)
      (norm_le_one_of_mem_unitary hU₄.mem_unitary)).mul hN₂
        (norm_le_one_of_mem_unitary hU₂.mem_unitary)
          (norm_le_one_of_mem_unitary (hU₃.trans hU₄).mem_unitary)).mono (by linarith)⟩
  · rw [hL₄, hL₃, hL₂]
    abel
  · refine (norm_add₃_le).trans ?_
    rw [add_mul, add_mul]
    exact add_le_add (add_le_add (hL₂n X) (hL₃n X)) (hL₄n X)
  · have h2 := hℓ₂w.mono (c' := c - 8 * δ) hℓ₂0 (by linarith) le_rfl
    have h3 := hℓ₃w.mono (c' := c - 8 * δ) hℓ₃0 (by linarith) le_rfl
    have h4 := hℓ₄w.mono (c' := c - 8 * δ) hℓ₄0 (by linarith) le_rfl
    refine ((h2.add h3).add h4).mono (fun X ↦ add_nonneg (add_nonneg (hℓ₂0 X) (hℓ₃0 X))
      (hℓ₄0 X)) le_rfl ?_
    have f₃ : 24 * (9 * 10 ^ 4 * r ^ 2 * a * (9 * 10 ^ 4 * r ^ 2 * a) / δ) +
        16000 * (9 * 10 ^ 4 * r ^ 2 * a / δ) ^ 2 * (6 * a) =
          (1944 * 10 ^ 8 * r + 7776 * 10 ^ 11 * r ^ 2) * (r ^ 4 * a) := by
      rw [har]; field_simp; ring
    have f₄ : 24 * (81 * 10 ^ 6 * r ^ 3 * a * (81 * 10 ^ 6 * r ^ 3 * a) / δ) +
        16000 * (81 * 10 ^ 6 * r ^ 3 * a / δ) ^ 2 * (7 * a) =
          (157464 * 10 ^ 12 * r ^ 3 + 734832 * 10 ^ 15 * r ^ 4) * (r ^ 4 * a) := by
      rw [har]; field_simp; ring
    rw [f₃, f₄]
    have g₃ : 1944 * 10 ^ 8 * r + 7776 * 10 ^ 11 * r ^ 2 ≤ 10 ^ 8 := by nlinarith
    have g₄ : 157464 * 10 ^ 12 * r ^ 3 + 734832 * 10 ^ 15 * r ^ 4 ≤ 10 ^ 8 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right g₃ hr4a, mul_le_mul_of_nonneg_right g₄ hr4a]
  · simpa only [mul_assoc] using (hU₂.trans hU₃).trans hU₄

end PatternGap

end LGT

end

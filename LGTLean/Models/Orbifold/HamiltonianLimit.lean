/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.HamiltonianUpper

/-!
# The infinite-mass limit of the orbifold ground energy

For finitely many links with a continuous potential `S ≥ 0`, for instance the plaquette terms, the
infimum of the form of

  `-½ Δ + t² ∑_l (‖Y_l Y_lᴴ - 1‖² + κ |det Y_l - 1|²) + S`

minus the same infimum without `S` converges, as `t → ∞`, to the infimum of the Kogut–Susskind form
on `SU(N)^L`: half the squared gradient along the group plus `S`
(`LGT.Orbifold.tendsto_groundEnergy_sub`). The subtracted energy is the zero-point energy of the
scalars.

**Scope restriction (ground energy):** arXiv:2506.00755v4 states the limit for the Hamiltonian.
Here it is proved for the infima of the energy forms over compactly supported `C¹` functions,
without a rate. The Gauss law is imposed in `LGTLean.Models.Orbifold.GaugeInvariantEnergy`. For the
excited levels see `LGTLean.Models.Orbifold.Levels`; the dynamics are not treated. See
`docs/paper-gaps/bhm25_ground_energy.tex`.
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [Fintype L] [DecidableEq L]
  {μ : Measure (L → Matrix n n ℂ)} [μ.IsAddHaarMeasure]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν]
  {S : (L → Matrix n n ℂ) → ℝ}

/-- A trial function for the Kogut–Susskind form with energy close to the infimum. -/
theorem exists_ksForm_le (S : (L → Matrix n n ℂ) → ℝ) {ω : ℝ} (hω : 0 < ω) :
    ∃ φ : (L → Matrix n n ℂ) → ℝ, ContDiff ℝ 1 φ ∧ 0 < ksNorm ν φ ∧
      ksForm ν S φ ≤ (kogutSusskindEnergy ν S + ω) * ksNorm ν φ := by
  have hne : ({e | ∃ φ, ContDiff ℝ 1 φ ∧ 0 < ksNorm ν φ ∧ e = ksForm ν S φ / ksNorm ν φ} :
      Set ℝ).Nonempty :=
    ⟨_, fun _ : L → Matrix n n ℂ ↦ (1 : ℝ), contDiff_const, by simp [ksNorm], rfl⟩
  obtain ⟨e, ⟨φ, hφ, h, rfl⟩, he⟩ := Real.lt_sInf_add_pos hne hω
  exact ⟨φ, hφ, h, (div_le_iff₀ h).1 he.le⟩

theorem formOf_add {W : (L → Matrix n n ℂ) → ℝ} (hWc : Continuous W) (hSc : Continuous S)
    {ψ : (L → Matrix n n ℂ) → ℝ} (hψ : IsTest ψ) :
    formOf μ (fun Y ↦ W Y + S Y) ψ = formOf μ W ψ + ∫ Y, S Y * ψ Y ^ 2 ∂μ := by
  rw [formOf, formOf, ← integral_add (hψ.integrable_form hWc) (hψ.integrable_mul_sq hSc)]
  refine integral_congr_ae (Eventually.of_forall fun Y ↦ ?_)
  simp only
  ring

theorem mul_integral_massPotential_le {κ τ : ℝ} {f : (L → Matrix n n ℂ) → ℝ} (hf : IsTest f) :
    τ * ∫ Y, massPotential κ Y * f Y ^ 2 ∂μ ≤ formOf μ (fun Y ↦ τ * massPotential κ Y) f := by
  have hVc := continuous_massPotential (n := n) (L := L) κ
  rw [formOf, ← integral_const_mul]
  refine integral_mono ((hf.integrable_mul_sq hVc).const_mul τ)
    (hf.integrable_form (continuous_const.mul hVc)) fun Y ↦ ?_
  have := sqF_nonneg (grad f Y)
  simp only
  linarith

/-- **The upper bound of the ground energy.** -/
theorem eventually_groundEnergy_sub_le [Nonempty n] [ν.IsHaarMeasure] {κ : ℝ} (hκ : 0 < κ)
    (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) {ω₁ : ℝ} (hω₁ : 0 < ω₁) :
    ∀ᶠ t : ℝ in atTop, groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y + S Y) -
      groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y) ≤
        kogutSusskindEnergy ν S + 2 * ω₁ := by
  set K := kogutSusskindEnergy ν S with hK
  have hK0 : 0 ≤ K := kogutSusskindEnergy_nonneg ν hS
  obtain ⟨φ, hφ, hN₀, hφE⟩ := exists_ksForm_le ν S hω₁
  set N₀ := ksNorm ν φ with hN₀def
  -- the extension of the trial function
  obtain ⟨R, hR⟩ :=
    (isCompact_range (continuous_coeLinks (n := n) (L := L))).isBounded.exists_norm_le
  have hR0 : 0 < |R| + 1 := by positivity
  let b := bump (0 : L → Matrix n n ℂ) hR0
  have hb1 : ∀ u : L → specialUnitaryGroup n ℂ, ∀ᶠ Y in 𝓝 (coeLinks u), b Y = 1 := fun u ↦ by
    have h1 : coeLinks u ∈ Metric.ball (0 : L → Matrix n n ℂ) (|R| + 1) := by
      rw [mem_ball_zero_iff]
      have := hR _ (mem_range_self u)
      linarith [le_abs_self R]
    filter_upwards [Metric.isOpen_ball.mem_nhds h1] with Y hY
    exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hY)
  have hbT : IsTest fun Y ↦ b Y := isTest_bump 0 hR0
  set χ := extension (fun Y ↦ b Y) φ with hχdef
  have hχ : IsTest χ := isTest_extension hbT hφ
  have hχc := hχ.contDiff.continuous
  -- the two densities
  let G : (L → Matrix n n ℂ) → ℝ := fun Y ↦ 1 / 2 * sqF (grad χ Y) + S Y * χ Y ^ 2
  let H : (L → Matrix n n ℂ) → ℝ := fun Y ↦ χ Y ^ 2
  have hG : Continuous G := (continuous_const.mul (continuous_sqF_grad hχ.contDiff)).add
    (hSc.mul (hχc.pow 2))
  have hGs : HasCompactSupport G := (hasCompactSupport_sqF_grad hχ.hasCompactSupport).mul_left.add
    (hasCompactSupport_sq hχ.hasCompactSupport).mul_left
  have hHs : HasCompactSupport H := hasCompactSupport_sq hχ.hasCompactSupport
  have hGm : ∫ u : L → specialUnitaryGroup n ℂ, G (coeLinks u) ∂(Measure.pi fun _ ↦ ν) =
      ksForm ν S φ := by
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp only [G]
    rw [hχdef, sqF_grad_extension hφ (hb1 u), extension_coeLinks (hb1 u).self_of_nhds]
  have hHm : ∫ u : L → specialUnitaryGroup n ℂ, H (coeLinks u) ∂(Measure.pi fun _ ↦ ν) =
      N₀ := by
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp only [H]
    rw [hχdef, extension_coeLinks (hb1 u).self_of_nhds]
  -- the constants
  set ω := ω₁ * N₀ / (2 * (3 + 2 * (K + 2 * ω₁))) with hω
  have hω0 : 0 < ω := by positivity
  have hωid : 2 * ω * (3 + 2 * (K + 2 * ω₁)) = ω₁ * N₀ := by rw [hω]; field_simp
  have hNω : 0 < N₀ - 2 * ω := by
    by_contra hneg
    have h1 : N₀ ≤ 2 * ω := by linarith
    have h2 : N₀ * (3 + 2 * (K + 2 * ω₁)) ≤ ω₁ * N₀ := by
      rw [← hωid]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith
  obtain ⟨C₁, hC₁, hcG⟩ := exists_concentration ν (μ := μ) (G := G) hκ hG hGs hω0
  have hH : Continuous H := hχc.pow 2
  obtain ⟨C₂, hC₂, hcH⟩ := exists_concentration ν (μ := μ) (G := H) hκ hH hHs hω0
  obtain ⟨M, hM0, hM⟩ := exists_formOf_sq_mul_le (μ := μ) hχ
  obtain ⟨hne, C, hC0, hCE⟩ := exists_groundEnergy_le (n := n) (L := L) (μ := μ) hκ.le
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ((C₁ + C₂) * (C + 1) / ω)]
    with t ht1 ht2
  have ht0 : 0 < t := by linarith
  have hVc := continuous_massPotential (n := n) (L := L) κ
  have hV0 := massPotential_nonneg (n := n) (L := L) hκ.le
  let W : (L → Matrix n n ℂ) → ℝ := fun Y ↦ t ^ 2 * massPotential κ Y
  have hWc : Continuous W := continuous_const.mul hVc
  have hW0 : ∀ Y, 0 ≤ W Y := fun Y ↦ mul_nonneg (sq_nonneg t) (hV0 Y)
  have hWinv : ∀ (u : L → specialUnitaryGroup n ℂ) Y, W (act u Y) = W Y := fun u Y ↦ by
    simp only [W, massPotential_act]
  set E := groundEnergy μ W with hE
  have hE0 : 0 ≤ E := groundEnergy_nonneg hW0
  have hEt : E ≤ C * t := hCE t ht1
  -- a nearly optimal invariant function
  set s := ω / (M * (E + 2) + 1) with hs
  have hs0 : 0 < s := by positivity
  have hsM : s * (M * (E + 2)) ≤ ω := by
    rw [hs, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hM0 (by linarith : 0 ≤ E + 2)]
  set e := min 1 (s * ω) with he
  have he0 : 0 < e := lt_min one_pos (by positivity)
  obtain ⟨f, hf, hf0, hfinv, hfE⟩ := exists_invariant_test_le ν hne hW0 hWc hWinv he0
  set N := normSqF μ f with hN
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : e ≤ s * ω := min_le_right _ _
  -- the mean of the mass potential
  set X := ∫ Y, massPotential κ Y * f Y ^ 2 ∂μ with hX
  have hX1 : t ^ 2 * X ≤ (C + 1) * t * N := by
    refine (mul_integral_massPotential_le hf).trans (hfE.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ hf0.le
    nlinarith
  have hX0 : 0 ≤ X := integral_nonneg fun Y ↦ mul_nonneg (hV0 Y) (sq_nonneg _)
  have hX2 : (C₁ + C₂) * X ≤ ω * N := by
    have h1 : t * X ≤ (C + 1) * N := by
      have : t * (t * X) ≤ t * ((C + 1) * N) := by nlinarith
      exact le_of_mul_le_mul_left this ht0
    have h2 : (C₁ + C₂) * (C + 1) ≤ ω * t := by
      rw [div_le_iff₀ hω0] at ht2
      linarith
    have h3 : t * ((C₁ + C₂) * X) ≤ t * (ω * N) := by
      calc _ = (C₁ + C₂) * (t * X) := by ring
        _ ≤ (C₁ + C₂) * ((C + 1) * N) := by gcongr
        _ = (C₁ + C₂) * (C + 1) * N := by ring
        _ ≤ ω * t * N := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 ht0
  have hC₁X : C₁ * X ≤ ω * N := by nlinarith [mul_nonneg hC₂ hX0]
  have hC₂X : C₂ * X ≤ ω * N := by nlinarith [mul_nonneg hC₁ hX0]
  have hGf : ∫ Y, G Y * f Y ^ 2 ∂μ ≤ (ksForm ν S φ + 2 * ω) * N := by
    have h := (abs_le.1 (hcG f hf hfinv)).2
    rw [hGm] at h
    linarith
  have hHf : (N₀ - 2 * ω) * N ≤ normSqF μ (fun Y ↦ χ Y * f Y) := by
    have h := (abs_le.1 (hcH f hf hfinv)).1
    rw [hHm] at h
    have h2 : normSqF μ (fun Y ↦ χ Y * f Y) = ∫ Y, H Y * f Y ^ 2 ∂μ :=
      integral_congr_ae (Eventually.of_forall fun Y ↦ by simp only [H]; ring)
    rw [h2]
    linarith
  -- the energy of the product
  have hχf : IsTest fun Y ↦ χ Y * f Y := hf.mul_left hχ.contDiff
  have hprod := formOf_mul_le (μ := μ) hW0 hWc hf hχ hs0
  have hrest : (formOf μ W f - E * N + s ^ 2 * formOf μ W (fun Y ↦ χ Y ^ 2 * f Y)) / (2 * s) ≤
      ω * N := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : formOf μ W (fun Y ↦ χ Y ^ 2 * f Y) ≤ M * (E + 2) * N := by
      refine (hM W hW0 hWc f hf).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hM0
      have : (E + e) * N ≤ (E + 1) * N := by gcongr
      linarith
    have h2 : s ^ 2 * formOf μ W (fun Y ↦ χ Y ^ 2 * f Y) ≤ s * ω * N := by
      calc _ ≤ s ^ 2 * (M * (E + 2) * N) := by gcongr
        _ = s * (s * (M * (E + 2))) * N := by ring
        _ ≤ _ := by gcongr
    have h3 : formOf μ W f - E * N ≤ s * ω * N := by
      have : e * N ≤ s * ω * N := by gcongr
      linarith
    linarith
  have hfull : formOf μ (fun Y ↦ W Y + S Y) (fun Y ↦ χ Y * f Y) -
      E * normSqF μ (fun Y ↦ χ Y * f Y) ≤ (ksForm ν S φ + 3 * ω) * N := by
    rw [formOf_add hWc hSc hχf]
    have h1 : ∫ Y, G Y * f Y ^ 2 ∂μ = 1 / 2 * (∫ Y, sqF (grad χ Y) * f Y ^ 2 ∂μ) +
        ∫ Y, S Y * (χ Y * f Y) ^ 2 ∂μ := by
      rw [← integral_const_mul, ← integral_add ((hf.integrable_mul_sq
        (continuous_sqF_grad hχ.contDiff)).const_mul _) (hχf.integrable_mul_sq hSc)]
      refine integral_congr_ae (Eventually.of_forall fun Y ↦ ?_)
      simp only [G]
      ring
    linarith
  have hWS : ∀ Y, 0 ≤ W Y + S Y := fun Y ↦ add_nonneg (hW0 Y) (hS Y)
  have hmin := groundEnergy_mul_le (μ := μ) hWS hχf
  have hNχ : 0 < normSqF μ (fun Y ↦ χ Y * f Y) := lt_of_lt_of_le (by positivity) hHf
  refine le_of_mul_le_mul_right ?_ hNχ
  change (groundEnergy μ (fun Y ↦ W Y + S Y) - E) * _ ≤ _
  have h1 : (ksForm ν S φ + 3 * ω) * N ≤ (K + 2 * ω₁) * ((N₀ - 2 * ω) * N) := by
    have h2 : ksForm ν S φ + 3 * ω ≤ (K + 2 * ω₁) * (N₀ - 2 * ω) := by nlinarith
    calc _ ≤ (K + 2 * ω₁) * (N₀ - 2 * ω) * N := by gcongr
      _ = _ := by ring
  have h3 : (K + 2 * ω₁) * ((N₀ - 2 * ω) * N) ≤
      (K + 2 * ω₁) * normSqF μ (fun Y ↦ χ Y * f Y) := by gcongr
  linarith

/-- **The lower bound of the ground energy.** -/
theorem eventually_le_groundEnergy_sub [Nonempty n] [ν.IsHaarMeasure] {κ : ℝ} (hκ : 0 < κ)
    (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) {ω₁ : ℝ} (hω₁ : 0 < ω₁) :
    ∀ᶠ t : ℝ in atTop, kogutSusskindEnergy ν S - ω₁ ≤
      groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y + S Y) -
        groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y) := by
  set K := kogutSusskindEnergy ν S with hK
  have hK0 : 0 ≤ K := kogutSusskindEnergy_nonneg ν hS
  set ω := ω₁ / (2 * (K + 1)) with hω
  have hω0 : 0 < ω := by positivity
  have hωid : (K + 1) * ω = ω₁ / 2 := by rw [hω]; field_simp
  obtain ⟨δ, hδ, hlow⟩ := exists_lower_bound ν (μ := μ) hκ hS hSc hω0
  obtain ⟨hne, C, hC0, hCE⟩ := exists_groundEnergy_le (n := n) (L := L) (μ := μ) hκ.le
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (K / δ),
    eventually_ge_atTop (2 * K * C / (δ * ω₁))] with t ht1 ht2 ht3
  have ht0 : 0 < t := by linarith
  set ε := K / (t ^ 2 * δ) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hKt : K ≤ t * δ := by rwa [div_le_iff₀ hδ] at ht2
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by positivity)]
    nlinarith [mul_pos ht0 hδ]
  set E := groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y) with hE
  have hEε : ε * E ≤ ω₁ / 2 := by
    have h1 : ε * E ≤ ε * (C * t) := by gcongr; exact hCE t ht1
    have h2 : ε * (C * t) = K * C / (t * δ) := by rw [hε]; field_simp
    have h3 : K * C / (t * δ) ≤ ω₁ / 2 := by
      rw [div_le_iff₀ (by positivity)] at ht3
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have h4 := le_groundEnergy hne (hlow (t ^ 2) ε (sq_nonneg t) hε0 hε1
    (by rw [hε, mul_assoc, div_mul_cancel₀ _ (by positivity : t ^ 2 * δ ≠ 0)]))
  have h5 : K - K * ω ≤ K / (1 + ω) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hK0 (sq_nonneg ω)]
  change K - ω₁ ≤ _ - E
  linarith

/-- **The infinite-mass limit of the ground energy.** For finitely many links, every `N ≥ 1`, every
ratio `κ > 0` of the mass terms and every continuous potential `S ≥ 0`, the ground energy of the
orbifold form minus the ground energy of the scalars converges to the ground energy of the
Kogut–Susskind form on `SU(N)^L` with the potential `S`. -/
theorem tendsto_groundEnergy_sub [Nonempty n] [ν.IsHaarMeasure] {κ : ℝ} (hκ : 0 < κ)
    (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) :
    Tendsto (fun t : ℝ ↦ groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y + S Y) -
      groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y)) atTop
        (𝓝 (kogutSusskindEnergy ν S)) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [eventually_groundEnergy_sub_le ν (μ := μ) hκ hS hSc
    (show 0 < ε / 4 by positivity), eventually_le_groundEnergy_sub ν (μ := μ) hκ hS hSc
    (show 0 < ε / 2 by positivity)] with t h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end LGT.Orbifold

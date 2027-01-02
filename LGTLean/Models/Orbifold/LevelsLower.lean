/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.HamiltonianLimit
import LGTLean.Models.Orbifold.Localize
import LGTLean.Models.Orbifold.MinMax
import LGTLean.Models.Orbifold.ZeroPointEnergy

/-!
# The lower bound of the levels of the orbifold Hamiltonian

At large mass, a function `ψ` of the complex links whose energy exceeds the ground energy of the
scalars by a bounded amount is close to a function on the group times the ground state of the
scalars. Its image under `LGT.Orbifold.localize` has almost the norm of `ψ`, and at most its
energy above the ground energy of the scalars (`LGT.Orbifold.exists_transfer`). The image depends
linearly on `ψ`, so every level of the orbifold form, minus the ground energy of the scalars, is
asymptotically at least the level of the Kogut–Susskind form
(`LGT.Orbifold.eventually_ksLevel_le_of_isTrial`).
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
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν]
  {μ : Measure (L → Matrix n n ℂ)} [μ.IsAddHaarMeasure] {κ : ℝ}
  {S W ψ : (L → Matrix n n ℂ) → ℝ}

/-! ### The energy along the group -/

theorem integrable_groupGrad_div (hψ : IsTest ψ) :
    Integrable (fun Y ↦ sqF (groupGrad ψ Y) / (1 + maxDefect Y)) μ := by
  have hcd : Continuous fun Y : L → Matrix n n ℂ ↦ sqF (groupGrad ψ Y) / (1 + maxDefect Y) :=
    (continuous_sqF.comp (continuous_groupGrad hψ.contDiff)).div
      (continuous_const.add continuous_maxDefect) fun Y ↦ by
        have := maxDefect_nonneg Y
        positivity
  refine hcd.integrable_of_hasCompactSupport ((hψ.hasCompactSupport.fderiv ℝ).mono
    fun Y hY h' ↦ hY ?_)
  have h1 : groupGrad ψ Y = 0 := by
    funext l
    simp [groupGrad, grad_eq_zero h', lieProj]
  change sqF (groupGrad ψ Y) / (1 + maxDefect Y) = 0
  rw [h1]; simp [sqF]

/-- **The ground energy and the energy along the group add up.** -/
theorem groundEnergy_add_groupGrad_le [Nonempty n] [ν.IsHaarMeasure] (hW : ∀ Y, 0 ≤ W Y)
    (hWc : Continuous W) (hinv : ∀ (u : L → specialUnitaryGroup n ℂ) Y, W (act u Y) = W Y)
    (hψ : IsTest ψ) : groundEnergy μ W * normSqF μ ψ +
      1 / 2 * ∫ Y, sqF (groupGrad ψ Y) / (1 + maxDefect Y) ∂μ ≤ formOf μ W ψ := by
  have hψc := hψ.contDiff.continuous
  set E := groundEnergy μ W with hE
  have hE0 : 0 ≤ E := groundEnergy_nonneg hW
  set G := ∫ Y, sqF (groupGrad ψ Y) / (1 + maxDefect Y) ∂μ with hG
  have hiG := integrable_groupGrad_div (μ := μ) hψ
  have hiF := hψ.integrable_form (μ := μ) hWc
  let g : (L → Matrix n n ℂ) → ℝ := fun Y ↦ 1 / 2 * transverse ψ Y + W Y * ψ Y ^ 2
  have hgeq : ∀ Y, g Y = (1 / 2 * sqF (grad ψ Y) + W Y * ψ Y ^ 2) -
      1 / 2 * (sqF (groupGrad ψ Y) / (1 + maxDefect Y)) := fun Y ↦ by
    simp only [g, transverse]; ring
  have hgc : Continuous g := (continuous_const.mul (continuous_transverse hψ.contDiff)).add
    (hWc.mul (hψc.pow 2))
  have hgs : HasCompactSupport g := by
    refine HasCompactSupport.intro (K := tsupport ψ) hψ.hasCompactSupport fun Y hY ↦ ?_
    have h1 : ψ Y = 0 := image_eq_zero_of_notMem_tsupport hY
    have h2 : fderiv ℝ ψ Y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hY (tsupport_fderiv_subset ℝ h)
    have h3 : groupGrad ψ Y = 0 := by
      funext l
      simp [groupGrad, grad_eq_zero h2, lieProj]
    simp [hgeq, h1, h3, grad_eq_zero h2, sqF]
  have havg := integral_average ν (μ := μ) hgc hgs
  have hgi : ∫ Y, g Y ∂μ = formOf μ W ψ - 1 / 2 * G := by
    simp only [hgeq]
    rw [integral_sub hiF (hiG.const_mul _), integral_const_mul]; rfl
  obtain ⟨I, hI0, hI⟩ := exists_normSqF_radialPart ν (μ := μ) hψ
  have key : ∀ η : ℝ, 0 < η → E * (normSqF μ ψ - 2 * η * I) ≤ formOf μ W ψ - 1 / 2 * G := by
    intro η hη
    have hr := isTest_radialPart ν hη hψ
    refine (mul_le_mul_of_nonneg_left (hI η hη) hE0).trans
      ((groundEnergy_mul_le hW hr).trans ?_)
    rw [← hgi, ← havg.2, formOf]
    refine integral_mono (hr.integrable_form hWc) havg.1 fun Y ↦ ?_
    have h2 := sqF_grad_radialPart_le ν hη hψ Y
    have h3 := (radialPart_sq_bounds ν hη ψ Y).1
    have hi1 := integrable_act ν (continuous_transverse hψ.contDiff) Y
    have hi2 := integrable_act ν (g := fun Y ↦ ψ Y ^ 2) (hψc.pow 2) Y
    have h4 : average ν g Y = 1 / 2 * average ν (transverse ψ) Y +
        W Y * average ν (fun Y ↦ ψ Y ^ 2) Y := by
      rw [average, average, average, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hi1.const_mul _) (hi2.const_mul _)]
      exact integral_congr_ae (Eventually.of_forall fun u ↦ by simp only [g, hinv])
    have h5 := mul_le_mul_of_nonneg_left h3 (hW Y)
    simp only
    rw [h4]
    linarith
  have hlim : Tendsto (fun η : ℝ ↦ E * (normSqF μ ψ - 2 * η * I)) (𝓝[>] 0)
      (𝓝 (E * (normSqF μ ψ - 2 * 0 * I))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h := le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun η hη ↦ key η hη)
  simp only [mul_zero, zero_mul, sub_zero] at h
  linarith

/-! ### Small balls and tubes -/

/-- Outside the tube the mass potential is at least a constant times the square of the radius. -/
theorem exists_le_massPotential [Nonempty n] (hκ : 0 < κ) : ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧
    ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ Y : L → Matrix n n ℂ, Y ∉ tube r →
      c * r ^ 2 ≤ massPotential κ Y := by
  obtain ⟨C₁, hC₁, hnear⟩ := exists_near (n := n) hκ
  set c := (4 * (C₁ + 1))⁻¹ with hc
  have hc0 : 0 < c := by positivity
  set a := min (1 / 16) (κ / 16) with ha
  have ha0 : 0 < a := by positivity
  refine ⟨c, √(a / c), hc0, Real.sqrt_pos.2 (by positivity), fun r hr hr₀ Y hY ↦ ?_⟩
  by_contra hlt
  have hlt := (not_le.1 hlt).le
  have h1 : c * r ^ 2 ≤ a := by
    have : r ^ 2 ≤ a / c := by
      calc r ^ 2 ≤ √(a / c) ^ 2 := by gcongr
        _ = _ := Real.sq_sqrt (by positivity)
    rw [le_div_iff₀ hc0] at this
    linarith
  refine hY ?_
  have hl : ∀ l, linkPotential κ (Y l) ≤ c * r ^ 2 := fun l ↦
    (Laplace.le_sumPotential (linkPotential_nonneg hκ.le) Y l).trans hlt
  have hk : ∀ l, ∃ k : specialUnitaryGroup n ℂ, ‖Y l - k‖ ≤ r / 2 := by
    intro l
    have h2 : ‖defect (Y l)‖ ≤ 1 / 4 := by
      have := (defect_sq_le hκ.le (Y l)).trans ((hl l).trans (h1.trans (min_le_left _ _)))
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 (this.trans (by norm_num))
    have h3 : ‖(Y l).det - 1‖ ≤ 1 / 4 := by
      have := (det_sub_one_sq_le hκ (Y l)).trans (mul_le_mul_of_nonneg_left
        ((hl l).trans (h1.trans (min_le_right _ _))) (inv_pos.2 hκ).le)
      refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 (this.trans (le_of_eq ?_))
      field_simp; norm_num
    obtain ⟨k, hkm, hk1, -⟩ := hnear (Y l) h2 h3
    refine ⟨⟨k, hkm⟩, (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (hk1.trans ?_)⟩
    calc C₁ * linkPotential κ (Y l) ≤ (C₁ + 1) * (c * r ^ 2) := by
          have := linkPotential_nonneg hκ.le (Y l)
          gcongr
          · linarith
          · exact hl l
      _ = (r / 2) ^ 2 := by rw [hc]; field_simp; ring
  choose k hk using hk
  exact ⟨k, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ hk l⟩

/-- On small balls around the identity a continuous function varies little, uniformly under the
group. -/
theorem exists_radius_act (hS : Continuous S) {ω : ℝ} (hω : 0 < ω) : ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ Y ∈ Metric.closedBall (oneLinks (n := n) (L := L)) r₀,
      ∀ u : L → specialUnitaryGroup n ℂ, |S (act u Y) - S (coeLinks u)| ≤ ω := by
  have hcont : Continuous fun p : (L → Matrix n n ℂ) × (L → specialUnitaryGroup n ℂ) ↦
      |S (act p.2 p.1) - S (coeLinks p.2)| :=
    ((hS.comp (continuous_act.comp (continuous_snd.prodMk continuous_fst))).sub
      (hS.comp (continuous_coeLinks.comp continuous_snd))).abs
  have hev : ∀ᶠ Y in 𝓝 (oneLinks (n := n) (L := L)),
      ∀ u ∈ (Set.univ : Set (L → specialUnitaryGroup n ℂ)),
        |S (act u Y) - S (coeLinks u)| < ω := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun u _ ↦ ?_
    refine hcont.continuousAt.eventually (gt_mem_nhds ?_)
    simp only [act_oneLinks, sub_self, abs_zero]
    exact hω
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨r / 2, half_pos hr, fun Y hY u ↦ (hb Y ?_ u (mem_univ u)).le⟩
  exact Metric.closedBall_subset_ball (by linarith) hY

/-- In small tubes the defect is small. -/
theorem exists_radius_maxDefect {ω : ℝ} (hω : 0 < ω) : ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ r : ℝ, r ≤ r₀ → ∀ Y : L → Matrix n n ℂ, Y ∈ tube r → maxDefect Y ≤ ω := by
  obtain ⟨r₀, hr₀, h⟩ := exists_radius_act (n := n) (L := L) (S := maxDefect)
    continuous_maxDefect hω
  refine ⟨r₀, hr₀, fun r hr Y ⟨k, hk⟩ ↦ ?_⟩
  have h1 : act k⁻¹ Y ∈ Metric.closedBall (oneLinks (n := n) (L := L)) r₀ := by
    rw [mem_closedBall_iff_norm]
    have : act k⁻¹ Y - oneLinks = act k⁻¹ (Y - coeLinks k) := by
      rw [act_sub, act_coeLinks, inv_mul_cancel]; rfl
    rw [this, norm_act]
    have := norm_nonneg (Y - coeLinks k)
    linarith
  have h2 := (abs_le.1 (h _ h1 1)).2
  have h3 : maxDefect (coeLinks (1 : L → specialUnitaryGroup n ℂ)) = 0 := by
    simp [maxDefect, coeLinks, defect]
  rw [maxDefect_act, maxDefect_act, h3] at h2
  linarith

/-! ### The transfer to the group -/

/-- The energy of the image of `ψ` is at most the energy of `ψ` above the ground energy. -/
theorem ksForm_localize_le_excess [Nonempty n] [ν.IsHaarMeasure] (hW : ∀ Y, 0 ≤ W Y)
    (hWc : Continuous W) (hinv : ∀ (u : L → specialUnitaryGroup n ℂ) Y, W (act u Y) = W Y)
    (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) {ω r t : ℝ} (hω : 0 < ω) (hr : 0 < r)
    {Φ : (L → Matrix n n ℂ) → ℝ} (hΦ : Continuous Φ)
    (hball : ∀ (u : L → specialUnitaryGroup n ℂ), ∀ Y ∈ Metric.closedBall (oneLinks (n := n)) r,
      |S (act u Y) - S (coeLinks u)| ≤ ω)
    (hdef : ∀ Y : L → Matrix n n ℂ, Y ∈ tube r → maxDefect Y ≤ ω) (hψ : IsTest ψ) :
    ksForm ν S (localize ν μ r t Φ ψ) ≤ (1 + ω) * (formOf μ W ψ + (∫ Y, S Y * ψ Y ^ 2 ∂μ) -
      groundEnergy μ W * normSqF μ ψ) + ω * normSqF μ ψ := by
  set E := groundEnergy μ W with hE
  set N := normSqF μ ψ with hN
  set F := formOf μ W ψ with hF
  have hSψ0 : 0 ≤ ∫ Y, S Y * ψ Y ^ 2 ∂μ := integral_nonneg fun Y ↦
    mul_nonneg (hS Y) (sq_nonneg _)
  have hisq := hψ.integrable_sq (μ := μ)
  have hTm : MeasurableSet (tube (n := n) (L := L) r) := (isClosed_tube r).measurableSet
  have h1 := ksForm_localize_le (μ := μ) (t := t) ν hr hΦ hψ hS hSc (ω := ω) hball
  refine h1.trans ?_
  have h2 := groundEnergy_add_groupGrad_le (μ := μ) ν hW hWc hinv hψ
  have hiG := integrable_groupGrad_div (μ := μ) hψ
  set G := ∫ Y, sqF (groupGrad ψ Y) / (1 + maxDefect Y) ∂μ with hG
  have hiS : Integrable (fun Y ↦ (S Y + ω) * ψ Y ^ 2) μ :=
    hψ.integrable_mul_sq (hSc.add continuous_const)
  have hi : Integrable (fun Y ↦ (1 + ω) * (1 / 2 * (sqF (groupGrad ψ Y) / (1 + maxDefect Y))) +
      (S Y + ω) * ψ Y ^ 2) μ := ((hiG.const_mul _).const_mul _).add hiS
  have hH0 : ∀ Y, 0 ≤ (1 + ω) * (1 / 2 * (sqF (groupGrad ψ Y) / (1 + maxDefect Y))) +
      (S Y + ω) * ψ Y ^ 2 := fun Y ↦ by
    have e1 := sqF_nonneg (groupGrad ψ Y)
    have e2 := maxDefect_nonneg Y
    have e3 := hS Y
    positivity
  have hiL : IntegrableOn (fun Y ↦ 1 / 2 * sqF (groupGrad ψ Y) + (S Y + ω) * ψ Y ^ 2)
      (tube r) μ := by
    have hgi : Integrable (fun Y ↦ sqF (groupGrad ψ Y)) μ := by
      refine (continuous_sqF.comp (continuous_groupGrad
        hψ.contDiff)).integrable_of_hasCompactSupport ((hψ.hasCompactSupport.fderiv ℝ).mono
          fun Y hY h' ↦ hY ?_)
      have h1 : groupGrad ψ Y = 0 := by
        funext l
        simp [groupGrad, grad_eq_zero h', lieProj]
      change sqF (groupGrad ψ Y) = 0
      rw [h1]; simp [sqF]
    exact ((hgi.const_mul _).add hiS).integrableOn
  calc ∫ Y in tube r, (1 / 2 * sqF (groupGrad ψ Y) + (S Y + ω) * ψ Y ^ 2) ∂μ
      ≤ ∫ Y in tube r, ((1 + ω) * (1 / 2 * (sqF (groupGrad ψ Y) / (1 + maxDefect Y))) +
        (S Y + ω) * ψ Y ^ 2) ∂μ := by
        refine setIntegral_mono_on hiL hi.integrableOn hTm fun Y hY ↦ ?_
        have e1 := hdef Y hY
        have e2 := maxDefect_nonneg Y
        have e3 := sqF_nonneg (groupGrad ψ Y)
        have e4 : sqF (groupGrad ψ Y) ≤
            (1 + ω) * (sqF (groupGrad ψ Y) / (1 + maxDefect Y)) := by
          rw [mul_div_assoc', le_div_iff₀ (by linarith)]
          nlinarith
        linarith
    _ ≤ ∫ Y, ((1 + ω) * (1 / 2 * (sqF (groupGrad ψ Y) / (1 + maxDefect Y))) +
        (S Y + ω) * ψ Y ^ 2) ∂μ := setIntegral_le_integral hi (Eventually.of_forall hH0)
    _ = (1 + ω) * (1 / 2 * G) + ((∫ Y, S Y * ψ Y ^ 2 ∂μ) + ω * N) := by
        rw [integral_add ((hiG.const_mul _).const_mul _) hiS, integral_const_mul,
          integral_const_mul]
        congr 1
        rw [hN, normSqF, ← integral_const_mul,
          ← integral_add (hψ.integrable_mul_sq hSc) (hisq.const_mul _)]
        exact integral_congr_ae (Eventually.of_forall fun Y ↦ by simp only; ring)
    _ ≤ _ := by
        have e1 : (1 + ω) * (1 / 2 * G) ≤ (1 + ω) * (F - E * N) := by gcongr; linarith
        have e2 : ∫ Y, S Y * ψ Y ^ 2 ∂μ ≤ (1 + ω) * ∫ Y, S Y * ψ Y ^ 2 ∂μ :=
          le_mul_of_one_le_left hSψ0 (by linarith)
        have e3 : (1 + ω) * (F + (∫ Y, S Y * ψ Y ^ 2 ∂μ) - E * N) =
            (1 + ω) * (F - E * N) + (1 + ω) * ∫ Y, S Y * ψ Y ^ 2 ∂μ := by ring
        rw [e3]
        linarith

/-- The mass outside the tube is bounded by the energy. -/
theorem setIntegral_tube_compl_le (hκ : 0 < κ) {c r t : ℝ}
    (htube : ∀ Y : L → Matrix n n ℂ, Y ∉ tube r → c * r ^ 2 ≤ massPotential κ Y) (hψ : IsTest ψ) :
    t ^ 2 * (c * r ^ 2 * ∫ Y in (tube r)ᶜ, ψ Y ^ 2 ∂μ) ≤
      formOf μ (fun Y ↦ t ^ 2 * massPotential κ Y) ψ := by
  have hVc := continuous_massPotential (n := n) (L := L) κ
  have hV0 := massPotential_nonneg (n := n) (L := L) hκ.le
  have hTm : MeasurableSet (tube (n := n) (L := L) r) := (isClosed_tube r).measurableSet
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)) (mul_integral_massPotential_le hψ)
  rw [← integral_const_mul]
  have hi := hψ.integrable_mul_sq (μ := μ) hVc
  exact (setIntegral_mono_on (hψ.integrable_sq.const_mul _).integrableOn hi.integrableOn hTm.compl
    fun Y hY ↦ mul_le_mul_of_nonneg_right (htube Y hY) (sq_nonneg _)).trans
      (setIntegral_le_integral hi (Eventually.of_forall fun Y ↦
        mul_nonneg (hV0 Y) (sq_nonneg _)))

/-- **Low-energy functions of the complex links are close to functions on the group.** -/
theorem exists_transfer [Nonempty n] [ν.IsHaarMeasure] (hκ : 0 < κ) (hS : ∀ Y, 0 ≤ S Y)
    (hSc : Continuous S) {ω Λ : ℝ} (hω : 0 < ω) (hΛ : 0 ≤ Λ) :
    ∀ᶠ t : ℝ in atTop, ∃ (r : ℝ) (Φ : (L → Matrix n n ℂ) → ℝ), 0 < r ∧ Continuous Φ ∧
      (∀ (a b : L → specialUnitaryGroup n ℂ) Y, Φ (biAct a b Y) = Φ Y) ∧
      ∀ ψ, IsTest ψ → formOf μ (fun Y ↦ t ^ 2 * massPotential κ Y + S Y) ψ ≤
        (groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y) + Λ) * normSqF μ ψ →
        (1 - ω) * normSqF μ ψ ≤ ksNorm ν (localize ν μ r t Φ ψ) ∧
        ksForm ν S (localize ν μ r t Φ ψ) ≤
          (1 + ω) * (formOf μ (fun Y ↦ t ^ 2 * massPotential κ Y + S Y) ψ -
            groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y) * normSqF μ ψ) +
              ω * normSqF μ ψ := by
  obtain ⟨α, β, γ, hprof⟩ := exists_isProfile (n := n) hκ
  have hα := hprof.α_pos
  have hβ := hprof.β_nonneg
  have hγ := hprof.γ_pos
  have hVc := continuous_massPotential (n := n) (L := L) κ
  have hV0 := massPotential_nonneg (n := n) (L := L) hκ.le
  obtain ⟨c, r₁, hc, hr₁, htube⟩ := exists_le_massPotential (n := n) (L := L) hκ
  obtain ⟨r₂, hr₂, hball⟩ := exists_radius_act (n := n) (L := L) hSc hω
  obtain ⟨r₃, hr₃, hdef⟩ := exists_radius_maxDefect (n := n) (L := L) hω
  obtain ⟨B, hB0, hB⟩ := exists_massPotential_le_sq (n := n) (L := L) hκ.le
  obtain ⟨hne, C, hC0, hCE⟩ := exists_groundEnergy_le (n := n) (L := L) (μ := μ) hκ.le
  -- the constants
  set R := 2 * (C + Λ + 1) / (c * ω) with hR
  have hR0 : 0 < R := by positivity
  set cΦ := α + β * ‖(1 : Matrix n n ℂ)‖ ^ 2 + γ * κ⁻¹ with hcΦ
  have hcΦ0 : 0 ≤ cΦ := by positivity
  set m := cΦ * B * R with hm
  set K := 50 ^ Module.finrank ℝ (L → Matrix n n ℂ) * Fintype.card L * (4 * R) *
    Real.exp (2 * m) * 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set δ := ω / (4 * (K + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hKδ : K * δ ≤ ω / 4 := by
    rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨Φ, hΦc, hΦ0, hΦinv, hΦbi, hΦV, t₀, hexc⟩ := exists_excess_bound (μ := μ) hκ hprof hδ0
  set r₀ := min (min r₁ r₂) (min r₃ 1) with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop t₀,
    eventually_ge_atTop (R / r₀ ^ 2), eventually_ge_atTop (4 * K * Λ / ω)] with t ht1 ht2 ht3 ht4
  have ht0 : 0 < t := by linarith
  set r := √(R / t) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = R / t := Real.sq_sqrt (by positivity)
  have hrr : r ≤ r₀ := by
    refine Real.sqrt_le_iff.2 ⟨hr₀0.le, ?_⟩
    rw [div_le_iff₀ (by positivity)] at ht3 ⊢
    linarith
  have hrr1 : r ≤ r₁ := hrr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrr2 : r ≤ r₂ := hrr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrr3 : r ≤ r₃ := hrr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrr4 : r ≤ 1 := hrr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hΦm : ∀ Y ∈ Metric.closedBall (oneLinks (n := n) (L := L)) r, t * Φ Y ≤ m := by
    intro Y hY
    have h1 : ‖Y - fun _ ↦ 1‖ ≤ r := mem_closedBall_iff_norm.1 hY
    have h2 := hB Y (h1.trans hrr4)
    calc t * Φ Y ≤ t * (cΦ * (B * r ^ 2)) := by
          gcongr
          refine (hΦV Y).trans ?_
          gcongr
          exact h2.trans (by gcongr)
      _ = m := by rw [hr2, hm]; field_simp
  refine ⟨r, Φ, hr0, hΦc.continuous, hΦbi, fun ψ hψ hform ↦ ?_⟩
  set E := groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y) with hE
  set N := normSqF μ ψ with hN
  have hN0 : 0 ≤ N := normSqF_nonneg ψ
  have hEt : E ≤ C * t := hCE t ht1
  have hW0 : ∀ Y : L → Matrix n n ℂ, 0 ≤ t ^ 2 * massPotential κ Y := fun Y ↦
    mul_nonneg (sq_nonneg t) (hV0 Y)
  have hWc : Continuous fun Y : L → Matrix n n ℂ ↦ t ^ 2 * massPotential κ Y :=
    continuous_const.mul hVc
  set F := formOf μ (fun Y ↦ t ^ 2 * massPotential κ Y) ψ with hF
  have hsplit := formOf_add (μ := μ) hWc hSc hψ
  have hSψ0 : 0 ≤ ∫ Y, S Y * ψ Y ^ 2 ∂μ := integral_nonneg fun Y ↦
    mul_nonneg (hS Y) (sq_nonneg _)
  rw [hsplit] at hform ⊢
  have hFE : F ≤ (E + Λ) * N := by linarith
  have hisq := hψ.integrable_sq (μ := μ)
  have hTm : MeasurableSet (tube (n := n) (L := L) r) := (isClosed_tube r).measurableSet
  constructor
  · -- the norm
    have h1 := hexc t ht2 ψ hψ
    have h2 := setIntegral_tube_le (μ := μ) ν hr0 (hΦc.of_le (by norm_num)) ht0.le hΦ0 hΦinv hΦm hψ
    set A := ∫ Y, sqF (grad ψ Y + (t * ψ Y) • grad Φ Y) ∂μ with hA
    have h3 : A ≤ 2 * (Λ + t * δ) * N := by linarith
    have h4 : 50 ^ Module.finrank ℝ (L → Matrix n n ℂ) * Fintype.card L * (2 * r) ^ 2 *
        Real.exp (2 * m) * A ≤ ω / 2 * N := by
      have e1 : (2 * r) ^ 2 = 4 * R * t⁻¹ := by rw [mul_pow, hr2]; ring
      have e2 : K * Λ * t⁻¹ ≤ ω / 4 := by
        rw [div_le_iff₀ hω] at ht4
        rw [← div_eq_mul_inv, div_le_iff₀ ht0]; linarith
      calc _ ≤ 50 ^ Module.finrank ℝ (L → Matrix n n ℂ) * Fintype.card L * (2 * r) ^ 2 *
            Real.exp (2 * m) * (2 * (Λ + t * δ) * N) := by gcongr
        _ = (K * Λ * t⁻¹ + K * δ) * N := by rw [e1, hK]; field_simp
        _ ≤ (ω / 4 + ω / 4) * N := by gcongr
        _ = _ := by ring
    -- the mass outside the tube
    have h6 := setIntegral_tube_compl_le (μ := μ) (t := t) hκ (htube r hr0 hrr1) hψ
    set T := ∫ Y in (tube r)ᶜ, ψ Y ^ 2 ∂μ with hT
    have h7 : T ≤ ω / 2 * N := by
      have e1 : t ^ 2 * (c * r ^ 2 * T) ≤ t * ((C + Λ) * N) := by
        have : (E + Λ) * N ≤ t * ((C + Λ) * N) := by
          rw [← mul_assoc]
          gcongr
          nlinarith
        exact h6.trans (hFE.trans this)
      have e2 : t ^ 2 * (c * r ^ 2 * T) = t * (c * R * T) := by rw [hr2]; field_simp
      rw [e2] at e1
      have e3 := le_of_mul_le_mul_left e1 ht0
      have e4 : c * R = 2 * (C + Λ + 1) / ω := by rw [hR]; field_simp
      rw [e4] at e3
      have e5 : 2 * (C + Λ + 1) / ω * T ≤ (C + Λ + 1) * N := by
        exact e3.trans (mul_le_mul_of_nonneg_right (by linarith) hN0)
      have e6 : (C + Λ + 1) * (2 / ω * T) ≤ (C + Λ + 1) * N := by
        calc _ = 2 * (C + Λ + 1) / ω * T := by ring
          _ ≤ _ := e5
      have e7 := le_of_mul_le_mul_left e6 (by positivity)
      calc T = ω / 2 * (2 / ω * T) := by field_simp
        _ ≤ _ := by gcongr
    have h8 : (∫ Y in tube r, ψ Y ^ 2 ∂μ) + T = N := integral_add_compl hTm hisq
    linarith
  · -- the energy
    have h1 := ksForm_localize_le_excess (μ := μ) (t := t) ν hW0 hWc
      (fun u Y ↦ by rw [massPotential_act]) hS hSc hω hr0 hΦc.continuous
      (fun u Y hY ↦ hball Y (Metric.closedBall_subset_closedBall hrr2 hY) u) (hdef r hrr3) hψ
    exact h1

/-! ### The lower bound of the levels -/

theorem isTest_combo {ι : Type*} [Fintype ι] (c : ι → ℝ) {ψ : ι → (L → Matrix n n ℂ) → ℝ}
    (hψ : ∀ i, IsTest (ψ i)) : IsTest (combo c ψ) where
  contDiff := ContDiff.sum fun i _ ↦ contDiff_const.mul (hψ i).contDiff
  hasCompactSupport := by
    refine HasCompactSupport.intro (K := ⋃ i, tsupport (ψ i))
      (isCompact_iUnion fun i ↦ (hψ i).hasCompactSupport) fun Y hY ↦ ?_
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hY (mem_iUnion.2 ⟨i, h⟩), mul_zero]

/-- **The lower bound of the levels** for a class `𝒜` of functions of the complex links that the
localization maps to a class `ℬ` of functions on the group. At large mass, every trial space of the
orbifold form gives a trial space of the Kogut–Susskind form with almost the same energy above the
zero-point energy. -/
theorem eventually_minMax_le_of_isTrial [Nonempty n] [ν.IsHaarMeasure] (hκ : 0 < κ)
    (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) (k : ℕ) {ω₁ : ℝ} (hω₁ : 0 < ω₁)
    {𝒜 ℬ : Set ((L → Matrix n n ℂ) → ℝ)} (h𝒜 : ∀ ψ ∈ 𝒜, IsTest ψ)
    (hℬ : ∀ (r t : ℝ) (Φ : (L → Matrix n n ℂ) → ℝ), 0 < r → Continuous Φ →
      (∀ (a b : L → specialUnitaryGroup n ℂ) Y, Φ (biAct a b Y) = Φ Y) →
        ∀ ψ ∈ 𝒜, localize ν μ r t Φ ψ ∈ ℬ) :
    ∀ᶠ t : ℝ in atTop, ∀ (e : ℝ) (ψ : Fin (k + 1) → (L → Matrix n n ℂ) → ℝ),
      IsTrial 𝒜 (formOf μ fun Y ↦ t ^ 2 * massPotential κ Y + S Y) (normSqF μ) k e ψ →
        minMax ℬ (ksForm ν S) (ksNorm ν) k - ω₁ ≤
          e - groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y) := by
  set Λ := |minMax ℬ (ksForm ν S) (ksNorm ν) k| with hΛ
  have hΛ0 : 0 ≤ Λ := abs_nonneg _
  -- the small parameter
  set ω := min (1 / 2) (ω₁ / (4 * (Λ + 1))) with hω
  have hω0 : 0 < ω := lt_min (by norm_num) (by positivity)
  have hω1 : ω ≤ 1 / 2 := min_le_left _ _
  have hω2 : ω * (4 * (Λ + 1)) ≤ ω₁ := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  filter_upwards [exists_transfer (μ := μ) ν hκ hS hSc hω0 hΛ0, eventually_ge_atTop 0]
    with t ⟨r, Φ, hr, hΦ, hΦbi, htr⟩ _ e ψ ⟨hψ𝒜, hpos, hle⟩
  set E := groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y) with hE
  have hψ : ∀ i, IsTest (ψ i) := fun i ↦ h𝒜 _ (hψ𝒜 i)
  have hV0 := massPotential_nonneg (n := n) (L := L) hκ.le
  have hVc := continuous_massPotential (n := n) (L := L) κ
  rcases le_or_gt (e - E) Λ with he | he
  · have hc : ∀ c : Fin (k + 1) → ℝ, localize ν μ r t Φ (combo c ψ) =
        combo c fun i ↦ localize ν μ r t Φ (ψ i) := fun c ↦ funext fun U ↦
      localize_sum ν hr hΦ Finset.univ c (fun i ↦ (hψ i).contDiff.continuous) U
    have hb : ∀ c : Fin (k + 1) → ℝ,
        (1 - ω) * normSqF μ (combo c ψ) ≤ ksNorm ν (combo c fun i ↦ localize ν μ r t Φ (ψ i)) ∧
          ksForm ν S (combo c fun i ↦ localize ν μ r t Φ (ψ i)) ≤
            ((1 + ω) * (e - E) + ω) * normSqF μ (combo c ψ) := by
      intro c
      have hN := normSqF_nonneg (μ := μ) (combo c ψ)
      have h1 := htr (combo c ψ) (isTest_combo c hψ) ((hle c).trans (by gcongr; linarith))
      rw [hc] at h1
      refine ⟨h1.1, h1.2.trans ?_⟩
      have h2 := hle c
      nlinarith
    -- the energy is nonnegative
    have heE : 0 ≤ e - E := by
      have h1 : (fun _ ↦ 1 : Fin (k + 1) → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
      have h2 := hpos _ h1
      have hT := isTest_combo (fun _ ↦ 1 : Fin (k + 1) → ℝ) hψ
      have h3 := hle fun _ ↦ 1
      have h4 := formOf_add (μ := μ) (W := fun Y ↦ t ^ 2 * massPotential κ Y)
        (continuous_const.mul hVc) hSc hT
      have h5 : 0 ≤ ∫ Y, S Y * combo (fun _ ↦ 1 : Fin (k + 1) → ℝ) ψ Y ^ 2 ∂μ :=
        integral_nonneg fun Y ↦ mul_nonneg (hS Y) (sq_nonneg _)
      have h6 := groundEnergy_mul_le (μ := μ)
        (fun Y ↦ mul_nonneg (sq_nonneg t) (hV0 Y)) hT
      rw [h4] at h3
      have h7 : E * normSqF μ (combo (fun _ ↦ 1 : Fin (k + 1) → ℝ) ψ) ≤
          e * normSqF μ (combo (fun _ ↦ 1 : Fin (k + 1) → ℝ) ψ) := by linarith
      linarith [le_of_mul_le_mul_right h7 h2]
    have h1ω : 0 < 1 - ω := by linarith
    set e' := ((1 + ω) * (e - E) + ω) / (1 - ω) with he'
    have he'0 : 0 ≤ e' := by positivity
    have htrial : IsTrial ℬ (ksForm ν S) (ksNorm ν) k e'
        fun i ↦ localize ν μ r t Φ (ψ i) := by
      refine ⟨fun i ↦ hℬ r t Φ hr hΦ hΦbi _ (hψ𝒜 i), fun c h ↦ ?_, fun c ↦ ?_⟩
      · exact (mul_pos h1ω (hpos c h)).trans_le (hb c).1
      · refine (hb c).2.trans ?_
        calc _ = e' * ((1 - ω) * normSqF μ (combo c ψ)) := by rw [he']; field_simp
          _ ≤ _ := by gcongr; exact (hb c).1
    have h1 : minMax ℬ (ksForm ν S) (ksNorm ν) k ≤ e' := minMax_le (ksForm_nonneg ν hS) htrial
    have h2 : e' ≤ e - E + ω₁ := by
      rw [he', div_le_iff₀ h1ω]
      nlinarith [mul_le_mul_of_nonneg_left he hω0.le, mul_nonneg hω0.le heE]
    linarith
  · have := le_abs_self (minMax ℬ (ksForm ν S) (ksNorm ν) k)
    linarith

/-- **The lower bound of the levels.** -/
theorem eventually_ksLevel_le_of_isTrial [Nonempty n] [ν.IsHaarMeasure] (hκ : 0 < κ)
    (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) (k : ℕ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) :
    ∀ᶠ t : ℝ in atTop, ∀ (e : ℝ) (ψ : Fin (k + 1) → (L → Matrix n n ℂ) → ℝ),
      IsTrial {ψ | IsTest ψ} (formOf μ fun Y ↦ t ^ 2 * massPotential κ Y + S Y) (normSqF μ) k e ψ →
        ksLevel ν S k - ω₁ ≤ e - groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y) :=
  eventually_minMax_le_of_isTrial ν hκ hS hSc k hω₁ (fun _ h ↦ h)
    fun _ _ _ hr hΦ _ _ hψ ↦ contDiff_localize ν hr hΦ hψ.contDiff

end LGT.Orbifold

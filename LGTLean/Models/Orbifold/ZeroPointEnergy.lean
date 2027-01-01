/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.GroundProfile
import LGTLean.Models.Orbifold.HamiltonianUpper

/-!
# The ground energy of the scalars to leading order

The ground energy of `-½ Δ + t² V`, with `V` the mass potential, is `t e₀ + o(t)`, where `e₀` is the
zero-point energy `LGT.Orbifold.zeroPoint`. The lower bound is the ground-state representation: for
a function `Φ` the form of `ψ` is `½ ∫ |∇ψ + t ψ ∇Φ|²` plus a potential term
(`LGT.Orbifold.formOf_eq_profile`). The upper bound is a trial function `χ exp (-t Φ)`.

Hence the energy of `ψ` above the ground energy bounds `½ ∫ |∇ψ + t ψ ∇Φ|²` up to an error `o(t)`
(`LGT.Orbifold.exists_excess_bound`).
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
  {μ : Measure (L → Matrix n n ℂ)} [μ.IsAddHaarMeasure] {κ α β γ : ℝ}

/-- **The ground-state representation** of the form, for an arbitrary `C²` function `Φ`. -/
theorem formOf_eq_profile {W Φ ψ : (L → Matrix n n ℂ) → ℝ} (hWc : Continuous W)
    (hΦ : ContDiff ℝ 2 Φ) (hψ : IsTest ψ) (t : ℝ) :
    formOf μ W ψ = 1 / 2 * (∫ Y, sqF (grad ψ Y + (t * ψ Y) • grad Φ Y) ∂μ) +
      ∫ Y, (W Y - 1 / 2 * t ^ 2 * sqF (grad Φ Y) + t * halfLaplacian Φ Y) * ψ Y ^ 2 ∂μ := by
  have hψc := hψ.contDiff.continuous
  have hg1 : ContDiff ℝ 1 (grad Φ) := contDiff_grad hΦ
  have hgc := hg1.continuous
  have hsq := hasCompactSupport_sq hψ.hasCompactSupport
  -- integration by parts
  have hF : ContDiff ℝ 1 fun Y ↦ ψ Y ^ 2 := hψ.contDiff.pow 2
  have hDF : ∀ Y, fderiv ℝ (fun Y ↦ ψ Y ^ 2) Y (grad Φ Y) =
      2 * ψ Y * innF (grad ψ Y) (grad Φ Y) := fun Y ↦ by
    have h := ((hψ.contDiff.differentiable one_ne_zero Y).hasFDerivAt.pow 2).fderiv
    rw [h, innF_grad]
    simp
  have hparts := Laplace.integral_fderiv_apply_eq (μ := μ) hg1 hF hsq
  have hc1 : Continuous fun Y ↦ innF (grad ψ Y) (grad Φ Y) := by
    simp only [innF_grad]
    exact (hψ.contDiff.continuous_fderiv one_ne_zero).clm_apply hgc
  have hi1 : Integrable (fun Y ↦ 2 * ψ Y * innF (grad ψ Y) (grad Φ Y)) μ :=
    ((continuous_const.mul hψc).mul hc1).integrable_of_hasCompactSupport
      (hψ.hasCompactSupport.mul_left (f := fun _ ↦ (2 : ℝ))).mul_right
  have hi2 : Integrable (fun Y ↦ Laplace.divergence (grad Φ) Y * ψ Y ^ 2) μ :=
    ((Laplace.continuous_divergence hg1).mul (hψc.pow 2)).integrable_of_hasCompactSupport
      hsq.mul_left
  simp only [hDF] at hparts
  -- the square
  have hE : ∀ Y, sqF (grad ψ Y + (t * ψ Y) • grad Φ Y) = sqF (grad ψ Y) +
      t * (2 * ψ Y * innF (grad ψ Y) (grad Φ Y)) + t ^ 2 * sqF (grad Φ Y) * ψ Y ^ 2 := fun Y ↦ by
    rw [sqF_add_smul]; ring
  have hi3 : Integrable (fun Y ↦ t ^ 2 * sqF (grad Φ Y) * ψ Y ^ 2) μ :=
    hψ.integrable_mul_sq (continuous_const.mul (continuous_sqF.comp hgc))
  have hi4 := hψ.integrable_grad (μ := μ)
  have hi5 := hψ.integrable_mul_sq (μ := μ) hWc
  have hi45 : Integrable (fun Y ↦ sqF (grad ψ Y) + t * (2 * ψ Y * innF (grad ψ Y) (grad Φ Y))) μ :=
    hi4.add (hi1.const_mul t)
  have e1 : ∫ Y, sqF (grad ψ Y + (t * ψ Y) • grad Φ Y) ∂μ = (∫ Y, sqF (grad ψ Y) ∂μ) +
      t * (∫ Y, 2 * ψ Y * innF (grad ψ Y) (grad Φ Y) ∂μ) +
        ∫ Y, t ^ 2 * sqF (grad Φ Y) * ψ Y ^ 2 ∂μ := by
    simp only [hE]
    rw [integral_add hi45 hi3, integral_add hi4 (hi1.const_mul t), integral_const_mul]
  have hi6 : Integrable (fun Y ↦ W Y * ψ Y ^ 2 - 1 / 2 * (t ^ 2 * sqF (grad Φ Y) * ψ Y ^ 2)) μ :=
    hi5.sub (hi3.const_mul _)
  have e2 : ∫ Y, (W Y - 1 / 2 * t ^ 2 * sqF (grad Φ Y) + t * halfLaplacian Φ Y) * ψ Y ^ 2 ∂μ =
      (∫ Y, W Y * ψ Y ^ 2 ∂μ) - 1 / 2 * (∫ Y, t ^ 2 * sqF (grad Φ Y) * ψ Y ^ 2 ∂μ) +
        t / 2 * ∫ Y, Laplace.divergence (grad Φ) Y * ψ Y ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hi5 (hi3.const_mul _),
      ← integral_add hi6 (hi2.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun Y ↦ ?_)
    simp only [halfLaplacian]
    ring
  rw [e1, e2, hparts, formOf, integral_add (hi4.const_mul _) hi5, integral_const_mul]
  ring

/-- A trial function `χ exp (-t Φ)`: the first term of the representation sees only `∇χ`. -/
theorem sqF_grad_mul_exp {χ Φ : (L → Matrix n n ℂ) → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hΦ : ContDiff ℝ 1 Φ) (t : ℝ) (Y : L → Matrix n n ℂ) :
    sqF (grad (fun Y ↦ χ Y * Real.exp (-(t * Φ Y))) Y +
      (t * (χ Y * Real.exp (-(t * Φ Y)))) • grad Φ Y) =
        Real.exp (-(t * Φ Y)) ^ 2 * sqF (grad χ Y) := by
  have he : ContDiff ℝ 1 fun Y ↦ Real.exp (-(t * Φ Y)) := ((contDiff_const.mul hΦ).neg).exp
  have h1 : grad (fun Y ↦ Real.exp (-(t * Φ Y))) Y = (-(t * Real.exp (-(t * Φ Y)))) • grad Φ Y :=
    grad_comp (T := fun x ↦ Real.exp (-(t * x))) (T' := fun x ↦ -(t * Real.exp (-(t * x))))
      (fun x ↦ by
        have h : HasDerivAt (fun x : ℝ ↦ -(t * x)) (-(t * 1)) x :=
          ((hasDerivAt_id x).const_mul t).fun_neg
        exact h.exp.congr_deriv (by ring)) hΦ Y
  rw [← sqF_smul]
  congr 1
  rw [grad_mul hχ he, h1]
  module

/-- **The upper bound of the ground energy of the scalars** to leading order. -/
theorem exists_groundEnergy_le_zeroPoint [Nonempty n] (hκ : 0 < κ) (h : IsProfile n κ α β γ)
    {δ : ℝ} (hδ : 0 < δ) : ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t →
      groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y) ≤ t * (zeroPoint n L α β γ + δ) := by
  set Φ₀ : (L → Matrix n n ℂ) → ℝ := profile α β γ with hΦ₀
  set e₀ := zeroPoint n L α β γ with he₀
  have hV0 := massPotential_nonneg (n := n) (L := L) hκ.le
  have hVs : ContDiff ℝ 1 (massPotential (n := n) (L := L) κ) :=
    Laplace.contDiff_sumPotential (contDiff_linkPotential κ)
  have hVc := hVs.continuous
  have hΦ0 : ∀ Y, 0 ≤ Φ₀ Y := profile_nonneg h
  have hc2 : ContDiff ℝ 2 Φ₀ := contDiff_profile
  set ρ := min (1 / 2) (δ / 2 / (|e₀| + 2)) with hρ
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ1 : ρ ≤ 1 / 2 := min_le_left _ _
  have hρ2 : ρ * (|e₀| + 2) ≤ δ / 2 := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  have hρe : (1 + ρ) * (e₀ + ρ) ≤ e₀ + δ / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self e₀) hρ0.le]
  -- the neighbourhood of the group
  obtain ⟨C₁, c₁, hC₁, hc₁, heik⟩ := exists_eikonal_profile (L := L) hκ h
  obtain ⟨C₂, c₂, hC₂, hc₂, hVΦ⟩ := exists_massPotential_le_profile (L := L) hκ h
  obtain ⟨c₃, hc₃, hlap⟩ := exists_near_one hκ (continuous_halfLaplacian hc2)
    (halfLaplacian_act hc2 profile_act) hρ0
  set b := min (min c₁ c₂) (min c₃ ((ρ / 2 / (C₁ + 1)) ^ 2)) with hb
  have hb0 : 0 < b := lt_min (lt_min hc₁ hc₂) (lt_min hc₃ (by positivity))
  have hb1 : b ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hb2 : b ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hb3 : b ≤ c₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hb4 : b ≤ (ρ / 2 / (C₁ + 1)) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  let Φ : (L → Matrix n n ℂ) → ℝ := fun Y ↦ (1 + ρ) * Φ₀ Y
  have hΦc : ContDiff ℝ 2 Φ := contDiff_const.mul hc2
  have hgΦ : ∀ Y, grad Φ Y = (1 + ρ) • grad Φ₀ Y := fun Y ↦
    grad_comp (T := fun x ↦ (1 + ρ) * x) (T' := fun _ ↦ 1 + ρ)
      (fun x ↦ by simpa using (hasDerivAt_id x).const_mul (1 + ρ)) (hc2.of_le (by norm_num)) Y
  have hhΦ : ∀ Y, halfLaplacian Φ Y = (1 + ρ) * halfLaplacian Φ₀ Y := fun Y ↦ by
    have h1 : grad Φ = fun Y ↦ (1 + ρ) • grad Φ₀ Y := funext hgΦ
    rw [halfLaplacian, h1, Laplace.divergence_const_smul (contDiff_grad hc2), halfLaplacian]
    ring
  have hpot : ∀ t : ℝ, 0 ≤ t → ∀ Y, massPotential κ Y ≤ b →
      t ^ 2 * massPotential κ Y - 1 / 2 * t ^ 2 * sqF (grad Φ Y) + t * halfLaplacian Φ Y ≤
        t * (e₀ + δ / 2) := by
    intro t ht Y hY
    have h1 := (abs_le.1 (heik Y (hY.trans hb1))).1
    have h2 : √(massPotential κ Y) ≤ ρ / 2 / (C₁ + 1) :=
      (Real.sqrt_le_sqrt (hY.trans hb4)).trans_eq (Real.sqrt_sq (by positivity))
    have h3 : C₁ * √(massPotential κ Y) ≤ ρ / 2 := by
      calc _ ≤ (C₁ + 1) * (ρ / 2 / (C₁ + 1)) := by gcongr; linarith
        _ = ρ / 2 := by field_simp
    have h4 := mul_le_mul_of_nonneg_right h3 (hV0 Y)
    have h5 : (1 - ρ / 2) * massPotential κ Y ≤ 1 / 2 * sqF (grad Φ₀ Y) := by linarith
    have h6 : massPotential κ Y ≤ 1 / 2 * sqF (grad Φ Y) := by
      rw [hgΦ, sqF_smul]
      have e1 : (1 + ρ) ^ 2 * ((1 - ρ / 2) * massPotential κ Y) ≤
          (1 + ρ) ^ 2 * (1 / 2 * sqF (grad Φ₀ Y)) := by gcongr
      have e2 : 1 ≤ (1 + ρ) ^ 2 * (1 - ρ / 2) := by nlinarith [mul_pos hρ0 hρ0]
      have e3 := mul_le_mul_of_nonneg_right e2 (hV0 Y)
      linarith
    have h7 := (abs_le.1 (hlap Y (hY.trans hb3))).2
    have h8 : halfLaplacian Φ Y ≤ e₀ + δ / 2 := by
      rw [hhΦ]
      refine le_trans ?_ hρe
      have : halfLaplacian Φ₀ Y ≤ e₀ + ρ := by rw [he₀, zeroPoint]; linarith
      gcongr
    have h9 := mul_le_mul_of_nonneg_left h6 (sq_nonneg t)
    have h10 := mul_le_mul_of_nonneg_left h8 ht
    linarith
  -- the cutoff
  set a := b / 2 with ha
  have hab : a < b := by linarith
  have ha0 : 0 < a := by positivity
  let χ : (L → Matrix n n ℂ) → ℝ := Laplace.cutoff (massPotential κ) a b
  have hχc : ContDiff ℝ 1 χ := Laplace.contDiff_cutoff (n := 1) hVs a b
  have hχs : HasCompactSupport χ := by
    refine HasCompactSupport.intro (Laplace.isCompact_sumPotential_le (δ := b)
      (contDiff_linkPotential (m := 0) κ).continuous (linkPotential_nonneg hκ.le)
        (isCompact_linkPotential_le hκ.le b)) fun Y hY ↦ ?_
    exact Laplace.cutoff_eq_zero hab (not_le.1 hY).le
  have hχt : IsTest χ := ⟨hχc, hχs⟩
  set J := ∫ Y, sqF (grad χ Y) ∂μ with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun Y ↦ sqF_nonneg _
  set m := a / C₂ with hm
  have hm0 : 0 < m := by positivity
  have hgχ : ∀ t : ℝ, 0 ≤ t → ∀ Y, Real.exp (-(t * Φ Y)) ^ 2 * sqF (grad χ Y) ≤
      Real.exp (-(2 * m * t)) * sqF (grad χ Y) := by
    intro t ht Y
    rcases lt_or_ge (massPotential κ Y) a with h1 | h1
    · have h2 : χ =ᶠ[𝓝 Y] fun _ ↦ 1 := by
        filter_upwards [(isOpen_lt hVc continuous_const).mem_nhds h1] with X hX
        exact Laplace.cutoff_eq_one hab (le_of_lt hX)
      have h3 : grad χ Y = 0 := grad_eq_zero (by rw [h2.fderiv_eq]; simp)
      rw [h3]; simp [sqF]
    · rcases le_or_gt (massPotential κ Y) b with h2 | h2
      · have h3 := hVΦ Y (h2.trans hb2)
        have h4 : m ≤ Φ₀ Y := by rw [hm, div_le_iff₀ hC₂]; linarith
        have h5 : m ≤ Φ Y := by
          change m ≤ (1 + ρ) * Φ₀ Y
          nlinarith [hΦ0 Y]
        refine mul_le_mul_of_nonneg_right ?_ (sqF_nonneg _)
        rw [← Real.exp_natCast_mul]
        refine Real.exp_le_exp.2 ?_
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left h5 ht]
      · have h3 : χ =ᶠ[𝓝 Y] fun _ ↦ 0 := by
          filter_upwards [(isOpen_lt continuous_const hVc).mem_nhds h2] with X hX
          exact Laplace.cutoff_eq_zero hab (le_of_lt hX)
        have h4 : grad χ Y = 0 := grad_eq_zero (by rw [h3.fderiv_eq]; simp)
        rw [h4]; simp [sqF]
  -- the norm from below
  obtain ⟨B, hB0, hB⟩ := exists_massPotential_le_sq (n := n) (L := L) hκ.le
  set C₃ := (1 + ρ) * ((α + β * ‖(1 : Matrix n n ℂ)‖ ^ 2 + γ * κ⁻¹) * B) with hC₃
  have hC₃0 : 0 ≤ C₃ := by
    have := h.α_pos; have := h.β_nonneg; have := h.γ_pos
    positivity
  set D := Module.finrank ℝ (L → Matrix n n ℂ) with hD
  set v := μ.real (Metric.ball (0 : L → Matrix n n ℂ) 1) with hv
  have hv0 : 0 < v := ENNReal.toReal_pos (Metric.measure_ball_pos μ _ one_pos).ne'
    measure_ball_lt_top.ne
  have hnorm : ∀ t : ℝ, 1 ≤ t → B / a ≤ t → Real.exp (-(2 * C₃)) * ((t⁻¹) ^ D * v) ≤
      normSqF μ (fun Y ↦ χ Y * Real.exp (-(t * Φ Y))) := by
    intro t ht1 ht2
    have ht0 : 0 < t := by linarith
    have hψt : IsTest fun Y ↦ χ Y * Real.exp (-(t * Φ Y)) :=
      ⟨hχc.mul ((contDiff_const.mul (hΦc.of_le (by norm_num))).neg).exp, hχs.mul_right⟩
    have hball : μ.real (Metric.ball (fun _ : L ↦ (1 : Matrix n n ℂ)) t⁻¹) = (t⁻¹) ^ D * v := by
      rw [Measure.real, Measure.addHaar_ball_of_pos μ _ (by positivity), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
      rfl
    rw [← hball, normSqF, mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine (setIntegral_mono_on ((integrableOn_const measure_ball_lt_top.ne))
      hψt.integrable_sq.integrableOn measurableSet_ball fun Y hY ↦ ?_).trans
        (setIntegral_le_integral hψt.integrable_sq (Eventually.of_forall fun Y ↦ sq_nonneg _))
    have hY1 : ‖Y - fun _ ↦ 1‖ ≤ t⁻¹ := (mem_ball_iff_norm.1 hY).le
    have hti : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
    have hY2 : massPotential κ Y ≤ B * t⁻¹ := by
      refine (hB Y (hY1.trans hti)).trans ?_
      gcongr
      calc ‖Y - fun _ ↦ 1‖ ^ 2 ≤ (t⁻¹) ^ 2 := by gcongr
        _ ≤ t⁻¹ := by nlinarith [inv_pos.2 ht0]
    have hY3 : massPotential κ Y ≤ a := by
      refine hY2.trans ?_
      rw [div_le_iff₀ ha0] at ht2
      rw [← div_eq_mul_inv, div_le_iff₀ ht0]; linarith
    have hY4 : t * Φ Y ≤ C₃ := by
      have h1 := profile_le hκ h Y
      have h2 : Φ Y ≤ (1 + ρ) * ((α + β * ‖(1 : Matrix n n ℂ)‖ ^ 2 + γ * κ⁻¹) * (B * t⁻¹)) := by
        have := h.α_pos; have := h.β_nonneg; have := h.γ_pos
        exact mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) (by linarith)
      calc _ ≤ t * ((1 + ρ) * ((α + β * ‖(1 : Matrix n n ℂ)‖ ^ 2 + γ * κ⁻¹) * (B * t⁻¹))) := by
            gcongr
        _ = _ := by rw [hC₃]; field_simp
    have hY5 : χ Y = 1 := Laplace.cutoff_eq_one hab hY3
    change _ ≤ (χ Y * Real.exp (-(t * Φ Y))) ^ 2
    rw [hY5, one_mul, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    linarith
  -- the exponentially small term
  have hlim : Tendsto (fun t : ℝ ↦ J * (t ^ D * Real.exp (-(2 * m * t)))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero D).comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * m))
    have h2 := (h1.const_mul (((2 * m) ^ D)⁻¹)).const_mul J
    rw [mul_zero, mul_zero] at h2
    refine h2.congr fun t ↦ ?_
    simp only [Function.comp, id, mul_pow]
    field_simp
  have hsmall := hlim.eventually (gt_mem_nhds
    (show 0 < δ * (Real.exp (-(2 * C₃)) * v) by positivity))
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 hsmall
  refine ⟨max (max 1 (B / a)) t₁, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht2 : B / a ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht3 := ht₁ t ((le_max_right _ _).trans ht)
  have ht0 : 0 < t := by linarith
  let ψ : (L → Matrix n n ℂ) → ℝ := fun Y ↦ χ Y * Real.exp (-(t * Φ Y))
  have hψt : IsTest ψ :=
    ⟨hχc.mul ((contDiff_const.mul (hΦc.of_le (by norm_num))).neg).exp, hχs.mul_right⟩
  have hN := hnorm t ht1 ht2
  have hN0 : 0 < normSqF μ ψ := lt_of_lt_of_le (by positivity) hN
  refine groundEnergy_le (fun Y ↦ mul_nonneg (sq_nonneg t) (hV0 Y)) hψt hN0 ?_
  rw [formOf_eq_profile (W := fun Y ↦ t ^ 2 * massPotential κ Y) (continuous_const.mul hVc) hΦc
    hψt t]
  have hT1 : ∫ Y, sqF (grad ψ Y + (t * ψ Y) • grad Φ Y) ∂μ ≤ Real.exp (-(2 * m * t)) * J := by
    rw [hJ, ← integral_const_mul]
    have e1 : ∀ Y, sqF (grad ψ Y + (t * ψ Y) • grad Φ Y) =
        Real.exp (-(t * Φ Y)) ^ 2 * sqF (grad χ Y) := fun Y ↦
      sqF_grad_mul_exp hχc (hΦc.of_le (by norm_num)) t Y
    simp only [e1]
    refine integral_mono ?_ (hχt.integrable_grad.const_mul _) (hgχ t ht0.le)
    exact (((((continuous_const.mul hΦc.continuous).neg).rexp).pow 2).mul
      (continuous_sqF_grad hχc)).integrable_of_hasCompactSupport
        (hasCompactSupport_sqF_grad hχs).mul_left
  have hT2 : ∫ Y, (t ^ 2 * massPotential κ Y - 1 / 2 * t ^ 2 * sqF (grad Φ Y) +
      t * halfLaplacian Φ Y) * ψ Y ^ 2 ∂μ ≤ t * (e₀ + δ / 2) * normSqF μ ψ := by
    rw [normSqF, ← integral_const_mul]
    refine integral_mono (hψt.integrable_mul_sq (((continuous_const.mul hVc).sub
      (continuous_const.mul (continuous_sqF.comp (contDiff_grad hΦc).continuous))).add
        (continuous_const.mul (continuous_halfLaplacian hΦc))))
      (hψt.integrable_sq.const_mul _) fun Y ↦ ?_
    rcases le_or_gt (massPotential κ Y) b with h1 | h1
    · exact mul_le_mul_of_nonneg_right (hpot t ht0.le Y h1) (sq_nonneg _)
    · have : ψ Y = 0 := by
        change χ Y * _ = 0
        rw [show χ Y = 0 from Laplace.cutoff_eq_zero hab h1.le, zero_mul]
      simp [this]
  have hT3 : 1 / 2 * (Real.exp (-(2 * m * t)) * J) ≤ t * (δ / 2) * normSqF μ ψ := by
    have e1 : Real.exp (-(2 * m * t)) * J ≤ δ * (Real.exp (-(2 * C₃)) * ((t⁻¹) ^ D * v)) := by
      have e2 : Real.exp (-(2 * m * t)) * J =
          (t⁻¹) ^ D * (J * (t ^ D * Real.exp (-(2 * m * t)))) := by
        rw [inv_pow]; field_simp
      rw [e2]
      calc _ ≤ (t⁻¹) ^ D * (δ * (Real.exp (-(2 * C₃)) * v)) := by gcongr
        _ = _ := by ring
    have e3 : δ * (Real.exp (-(2 * C₃)) * ((t⁻¹) ^ D * v)) ≤ δ * normSqF μ ψ := by gcongr
    have e4 : δ * normSqF μ ψ ≤ t * (δ * normSqF μ ψ) := le_mul_of_one_le_left (by positivity) ht1
    linarith
  calc _ ≤ 1 / 2 * (Real.exp (-(2 * m * t)) * J) + t * (e₀ + δ / 2) * normSqF μ ψ := by
        gcongr
    _ ≤ t * (δ / 2) * normSqF μ ψ + t * (e₀ + δ / 2) * normSqF μ ψ := by gcongr
    _ = _ := by ring

/-- **The excess energy bounds the gradient relative to the approximate ground state.** -/
theorem exists_excess_bound [Nonempty n] (hκ : 0 < κ) (h : IsProfile n κ α β γ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ Φ : (L → Matrix n n ℂ) → ℝ, ContDiff ℝ 2 Φ ∧ (∀ Y, 0 ≤ Φ Y) ∧
      (∀ (u : L → specialUnitaryGroup n ℂ) Y, Φ (act u Y) = Φ Y) ∧
      (∀ (a b : L → specialUnitaryGroup n ℂ) Y, Φ (biAct a b Y) = Φ Y) ∧
      (∀ Y, Φ Y ≤ (α + β * ‖(1 : Matrix n n ℂ)‖ ^ 2 + γ * κ⁻¹) * massPotential κ Y) ∧
      ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t → ∀ ψ, IsTest ψ →
        1 / 2 * (∫ Y, sqF (grad ψ Y + (t * ψ Y) • grad Φ Y) ∂μ) ≤
          formOf μ (fun Y ↦ t ^ 2 * massPotential κ Y) ψ -
            groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y) * normSqF μ ψ +
              t * δ * normSqF μ ψ := by
  obtain ⟨Φ, hΦc, hΦ0, hΦinv, hΦbi, hΦV, t₁, ht₁⟩ :=
    exists_truncatedProfile (L := L) hκ h (half_pos hδ)
  obtain ⟨t₂, ht₂⟩ := exists_groundEnergy_le_zeroPoint (μ := μ) hκ h (half_pos hδ)
  refine ⟨Φ, hΦc, hΦ0, hΦinv, hΦbi, hΦV, max t₁ t₂, fun t ht ψ hψ ↦ ?_⟩
  have hVc := continuous_massPotential (n := n) (L := L) κ
  have h1 := ht₂ t ((le_max_right _ _).trans ht)
  have h2 : t * (zeroPoint n L α β γ - δ / 2) * normSqF μ ψ ≤
      ∫ Y, (t ^ 2 * massPotential κ Y - 1 / 2 * t ^ 2 * sqF (grad Φ Y) +
        t * halfLaplacian Φ Y) * ψ Y ^ 2 ∂μ := by
    rw [normSqF, ← integral_const_mul]
    exact integral_mono (hψ.integrable_sq.const_mul _)
      (hψ.integrable_mul_sq (((continuous_const.mul hVc).sub
        (continuous_const.mul (continuous_sqF.comp (contDiff_grad hΦc).continuous))).add
          (continuous_const.mul (continuous_halfLaplacian hΦc))))
      fun Y ↦ mul_le_mul_of_nonneg_right (ht₁ t ((le_max_left _ _).trans ht) Y) (sq_nonneg _)
  rw [formOf_eq_profile (W := fun Y ↦ t ^ 2 * massPotential κ Y) (continuous_const.mul hVc) hΦc
    hψ t]
  have h3 := mul_le_mul_of_nonneg_right h1 (normSqF_nonneg (μ := μ) ψ)
  linarith

end LGT.Orbifold

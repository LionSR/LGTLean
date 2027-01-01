/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.GroupTrial

/-!
# The upper bound of the orbifold ground energy

A nearly optimal function `f` of the scalars, invariant under the group, is multiplied by the
extension `χ` of a trial function of the Kogut–Susskind form. The energy of `χ f` exceeds that of
`f` by `½ ∫ |∇χ|² f²` (`LGT.Orbifold.formOf_mul_le`), and `f²` concentrates on the group
(`LGT.Orbifold.exists_concentration`).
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
  {f χ W : (L → Matrix n n ℂ) → ℝ}

/-! ### Products -/

theorem grad_mul {p : (L → Matrix n n ℂ) → ℝ} (hp : ContDiff ℝ 1 p) (hf : ContDiff ℝ 1 f)
    (Y : L → Matrix n n ℂ) :
    grad (fun Y ↦ p Y * f Y) Y = p Y • grad f Y + f Y • grad p Y := by
  have h := ((hp.differentiable one_ne_zero Y).hasFDerivAt.mul
    (hf.differentiable one_ne_zero Y).hasFDerivAt).fderiv
  have h' : fderiv ℝ (fun Y ↦ p Y * f Y) Y = p Y • fderiv ℝ f Y + f Y • fderiv ℝ p Y := h
  funext l
  simp only [grad, Pi.add_apply, Pi.smul_apply]
  rw [h', map_add, map_smul, map_smul, map_add, map_smul, map_smul]

theorem sqF_smul_add_smul (a b : ℝ) (X Z : L → Matrix n n ℂ) :
    sqF (a • X + b • Z) = a ^ 2 * sqF X + 2 * a * b * innF X Z + b ^ 2 * sqF Z := by
  rw [sqF_add_smul, sqF_smul, innF_comm (a • X), innF_smul_right, innF_comm Z X]
  ring

theorem sqF_grad_mul {p : (L → Matrix n n ℂ) → ℝ} (hp : ContDiff ℝ 1 p) (hf : ContDiff ℝ 1 f)
    (Y : L → Matrix n n ℂ) :
    sqF (grad (fun Y ↦ p Y * f Y) Y) = p Y ^ 2 * sqF (grad f Y) +
      2 * p Y * f Y * innF (grad f Y) (grad p Y) + f Y ^ 2 * sqF (grad p Y) := by
  rw [grad_mul hp hf, sqF_smul_add_smul]

theorem grad_one_sub_sq (hχ : ContDiff ℝ 1 χ) (s c : ℝ) (Y : L → Matrix n n ℂ) :
    grad (fun Y ↦ c - s * χ Y ^ 2) Y = (-(2 * s * χ Y)) • grad χ Y := by
  have h := ((((hχ.differentiable one_ne_zero Y).hasFDerivAt.pow 2).const_mul s).const_sub
    c).fderiv
  have h' : fderiv ℝ (fun Y ↦ c - s * χ Y ^ 2) Y = (-(2 * s * χ Y)) • fderiv ℝ χ Y := by
    refine h.trans ?_
    ext X
    simp
    ring
  funext l
  simp only [grad, Pi.smul_apply]
  rw [h', map_smul, map_smul]

theorem IsTest.mul_left {p : (L → Matrix n n ℂ) → ℝ} (hf : IsTest f) (hp : ContDiff ℝ 1 p) :
    IsTest fun Y ↦ p Y * f Y where
  contDiff := hp.mul hf.contDiff
  hasCompactSupport := hf.hasCompactSupport.mul_left

theorem integral_combination {f₀ f₁ f₂ f₃ f₄ : (L → Matrix n n ℂ) → ℝ} {s : ℝ}
    (i₀ : Integrable f₀ μ) (i₂ : Integrable f₂ μ) (i₃ : Integrable f₃ μ) (i₄ : Integrable f₄ μ)
    (h : ∀ Y, 2 * s * f₁ Y = s * f₄ Y + f₀ Y + s ^ 2 * f₂ Y - f₃ Y) :
    2 * s * ∫ Y, f₁ Y ∂μ =
      s * (∫ Y, f₄ Y ∂μ) + (∫ Y, f₀ Y ∂μ) + s ^ 2 * (∫ Y, f₂ Y ∂μ) - ∫ Y, f₃ Y ∂μ := by
  have j1 : Integrable (fun Y ↦ s * f₄ Y + f₀ Y) μ := (i₄.const_mul s).add i₀
  have j2 : Integrable (fun Y ↦ s * f₄ Y + f₀ Y + s ^ 2 * f₂ Y) μ := j1.add (i₂.const_mul _)
  rw [← integral_const_mul]
  simp only [h]
  rw [integral_sub j2 i₃, integral_add j1 (i₂.const_mul _), integral_add (i₄.const_mul s) i₀,
    integral_const_mul, integral_const_mul]

/-- **The energy of a product**, up to the excess of the energy of `f` over the minimum. -/
theorem formOf_mul_le (hW : ∀ Y, 0 ≤ W Y) (hWc : Continuous W) (hf : IsTest f)
    (hχ : IsTest χ) {s : ℝ} (hs : 0 < s) :
    formOf μ W (fun Y ↦ χ Y * f Y) - groundEnergy μ W * normSqF μ (fun Y ↦ χ Y * f Y) ≤
      1 / 2 * ∫ Y, sqF (grad χ Y) * f Y ^ 2 ∂μ +
        (formOf μ W f - groundEnergy μ W * normSqF μ f +
          s ^ 2 * formOf μ W (fun Y ↦ χ Y ^ 2 * f Y)) / (2 * s) := by
  set E := groundEnergy μ W with hE
  have hE0 : 0 ≤ E := groundEnergy_nonneg hW
  have hχc := hχ.contDiff
  have h1 := hf.mul_left hχc
  have h2 := hf.mul_left (hχc.pow 2)
  have h3 := hf.mul_left (p := fun Y ↦ 1 - s * χ Y ^ 2)
    (contDiff_const.sub (contDiff_const.mul (hχc.pow 2)))
  have hmin := groundEnergy_mul_le (μ := μ) hW h3
  have hg2 : ∀ Y, grad (fun Y ↦ χ Y ^ 2) Y = (2 * χ Y) • grad χ Y := fun Y ↦ by
    have := grad_one_sub_sq hχc (-1) 0 Y
    simpa using this
  -- the identity of the forms
  have i0 := hf.integrable_form (μ := μ) hWc
  have i1 := h1.integrable_form (μ := μ) hWc
  have i2 := h2.integrable_form (μ := μ) hWc
  have i3 := h3.integrable_form (μ := μ) hWc
  have i4 : Integrable (fun Y ↦ sqF (grad χ Y) * f Y ^ 2) μ :=
    hf.integrable_mul_sq (continuous_sqF_grad hχc)
  have hform : 2 * s * formOf μ W (fun Y ↦ χ Y * f Y) =
      s * (∫ Y, sqF (grad χ Y) * f Y ^ 2 ∂μ) + formOf μ W f +
        s ^ 2 * formOf μ W (fun Y ↦ χ Y ^ 2 * f Y) -
          formOf μ W (fun Y ↦ (1 - s * χ Y ^ 2) * f Y) := by
    refine integral_combination i0 i2 i3 i4 fun Y ↦ ?_
    rw [sqF_grad_mul hχc hf.contDiff, sqF_grad_mul (hχc.pow 2) hf.contDiff,
      sqF_grad_mul (contDiff_const.sub (contDiff_const.mul (hχc.pow 2))) hf.contDiff, hg2,
      grad_one_sub_sq hχc, sqF_smul, sqF_smul, innF_smul_right, innF_smul_right]
    ring
  have hnorm : 2 * s * normSqF μ (fun Y ↦ χ Y * f Y) = normSqF μ f +
      s ^ 2 * normSqF μ (fun Y ↦ χ Y ^ 2 * f Y) -
        normSqF μ (fun Y ↦ (1 - s * χ Y ^ 2) * f Y) := by
    have h := integral_combination (μ := μ) (s := s) (f₁ := fun Y ↦ (χ Y * f Y) ^ 2)
      (f₄ := fun _ ↦ 0) hf.integrable_sq h2.integrable_sq h3.integrable_sq (integrable_zero _ _ _)
      fun Y ↦ by ring
    rw [integral_zero, mul_zero, zero_add] at h
    exact h
  have hn2 : 0 ≤ E * (s ^ 2 * normSqF μ (fun Y ↦ χ Y ^ 2 * f Y)) :=
    mul_nonneg hE0 (mul_nonneg (sq_nonneg s) (normSqF_nonneg _))
  have h2s : 0 < 2 * s := by positivity
  rw [← sub_le_iff_le_add', le_div_iff₀ h2s]
  have e1 : E * (2 * s * normSqF μ (fun Y ↦ χ Y * f Y)) = E * (normSqF μ f +
      s ^ 2 * normSqF μ (fun Y ↦ χ Y ^ 2 * f Y) -
        normSqF μ (fun Y ↦ (1 - s * χ Y ^ 2) * f Y)) := by rw [hnorm]
  linarith

/-- The energy of `χ² f` is bounded by that of `f`, in terms of bounds of `χ` and its gradient. -/
theorem formOf_sq_mul_le (hχ : IsTest χ) {A D : ℝ} (hA : ∀ Y, ‖χ Y‖ ≤ A)
    (hD : ∀ Y, ‖sqF (grad χ Y)‖ ≤ D) (hW : ∀ Y, 0 ≤ W Y) (hWc : Continuous W) (hf : IsTest f) :
    formOf μ W (fun Y ↦ χ Y ^ 2 * f Y) ≤
      (2 * (A ^ 2) ^ 2 + 4 * A ^ 2 * D) * (formOf μ W f + normSqF μ f) := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have h2 := hf.mul_left (hχ.contDiff.pow 2)
  have hg2 : ∀ Y, grad (fun Y ↦ χ Y ^ 2) Y = (2 * χ Y) • grad χ Y := fun Y ↦ by
    have := grad_one_sub_sq hχ.contDiff (-1) 0 Y
    simpa using this
  rw [formOf, formOf, normSqF, ← integral_add (hf.integrable_form hWc) hf.integrable_sq,
    ← integral_const_mul]
  refine integral_mono (h2.integrable_form hWc)
    (((hf.integrable_form hWc).add hf.integrable_sq).const_mul _) fun Y ↦ ?_
  simp only
  rw [sqF_grad_mul (hχ.contDiff.pow 2) hf.contDiff, hg2, sqF_smul]
  have c1 : χ Y ^ 2 ≤ A ^ 2 := by
    rw [← sq_abs (χ Y)]; exact pow_le_pow_left₀ (abs_nonneg _) (hA Y) 2
  have c2 : sqF (grad χ Y) ≤ D := (le_abs_self _).trans (hD Y)
  have c3 := sqF_nonneg (grad f Y)
  have c4 := sqF_nonneg (grad χ Y)
  -- the mixed term
  have c5 := sqF_nonneg (χ Y ^ 2 • grad f Y + (-(f Y)) • ((2 * χ Y) • grad χ Y))
  rw [sqF_smul_add_smul, sqF_smul] at c5
  have c6 : (χ Y ^ 2) ^ 2 ≤ (A ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) c1 2
  have c7 : (χ Y ^ 2) ^ 2 * sqF (grad f Y) ≤ (A ^ 2) ^ 2 * sqF (grad f Y) := by gcongr
  have c8 : χ Y ^ 2 * sqF (grad χ Y) * f Y ^ 2 ≤ A ^ 2 * D * f Y ^ 2 := by gcongr
  have c9 : W Y * (χ Y ^ 2 * f Y) ^ 2 ≤ (A ^ 2) ^ 2 * (W Y * f Y ^ 2) := by
    have := mul_le_mul_of_nonneg_right c6 (mul_nonneg (hW Y) (sq_nonneg (f Y)))
    calc _ = (χ Y ^ 2) ^ 2 * (W Y * f Y ^ 2) := by ring
      _ ≤ _ := this
  have p1 : 0 ≤ (A ^ 2) ^ 2 * (W Y * f Y ^ 2) :=
    mul_nonneg (by positivity) (mul_nonneg (hW Y) (sq_nonneg _))
  have p2 : 0 ≤ (A ^ 2) ^ 2 * f Y ^ 2 := by positivity
  have p3 : 0 ≤ A ^ 2 * D * (1 / 2 * sqF (grad f Y) + W Y * f Y ^ 2) :=
    mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg (hW Y) (sq_nonneg _)))
  nlinarith

/-- The energy of `χ² f` is bounded by that of `f`, with a constant that depends on `χ` only. -/
theorem exists_formOf_sq_mul_le (hχ : IsTest χ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ W : (L → Matrix n n ℂ) → ℝ, (∀ Y, 0 ≤ W Y) → Continuous W →
      ∀ f : (L → Matrix n n ℂ) → ℝ, IsTest f →
        formOf μ W (fun Y ↦ χ Y ^ 2 * f Y) ≤ M * (formOf μ W f + normSqF μ f) := by
  obtain ⟨A, hA⟩ := hχ.hasCompactSupport.exists_bound_of_continuous hχ.contDiff.continuous
  obtain ⟨D, hD⟩ := (hasCompactSupport_sqF_grad hχ.hasCompactSupport).exists_bound_of_continuous
    (continuous_sqF_grad hχ.contDiff)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  exact ⟨2 * (A ^ 2) ^ 2 + 4 * A ^ 2 * D, by positivity, fun W hW hWc f hf ↦
    formOf_sq_mul_le hχ hA hD hW hWc hf⟩

/-! ### Invariant nearly optimal functions -/

variable [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν]

set_option maxHeartbeats 450000 in
-- The radial comparison expands the quadratic forms on the two spaces.
/-- The radial part has no larger energy for an invariant potential. -/
theorem formOf_radialPart_le [Nonempty n] [ν.IsHaarMeasure] (hW : ∀ Y, 0 ≤ W Y)
    (hWc : Continuous W) (hinv : ∀ (u : L → specialUnitaryGroup n ℂ) Y, W (act u Y) = W Y)
    (hf : IsTest f) {η : ℝ} (hη : 0 < η) :
    formOf μ W (radialPart ν η f) ≤ formOf μ W f := by
  have hfc := hf.contDiff.continuous
  have hr := isTest_radialPart ν hη hf
  have hform := integral_average ν (μ := μ)
    (g := fun Y ↦ 1 / 2 * sqF (grad f Y) + W Y * f Y ^ 2)
    ((continuous_const.mul (continuous_sqF_grad hf.contDiff)).add (hWc.mul (hfc.pow 2)))
    ((hasCompactSupport_sqF_grad hf.hasCompactSupport).mul_left.add
      (hasCompactSupport_sq hf.hasCompactSupport).mul_left)
  rw [formOf, formOf, ← hform.2]
  refine integral_mono (hr.integrable_form hWc) hform.1 fun Y ↦ ?_
  have h2 := sqF_grad_radialPart_le ν hη hf Y
  have h3 := (radialPart_sq_bounds ν hη f Y).1
  have hi1 := integrable_act ν (continuous_transverse hf.contDiff) Y
  have hi2 := integrable_act ν (g := fun Y ↦ f Y ^ 2) (hfc.pow 2) Y
  have hi3 := integrable_act ν (g := fun Y ↦ 1 / 2 * sqF (grad f Y) + W Y * f Y ^ 2)
    ((continuous_const.mul (continuous_sqF_grad hf.contDiff)).add (hWc.mul (hfc.pow 2))) Y
  have h4 : 1 / 2 * average ν (transverse f) Y + W Y * average ν (fun Y ↦ f Y ^ 2) Y ≤
      average ν (fun Y ↦ 1 / 2 * sqF (grad f Y) + W Y * f Y ^ 2) Y := by
    rw [average, average, average, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi1.const_mul _) (hi2.const_mul _)]
    refine integral_mono ((hi1.const_mul _).add (hi2.const_mul _)) hi3 fun u ↦ ?_
    simp only [hinv, transverse]
    have e1 : 0 ≤ sqF (groupGrad f (act u Y)) / (1 + maxDefect (act u Y)) := by
      have := sqF_nonneg (groupGrad f (act u Y))
      have := maxDefect_nonneg (act u Y)
      positivity
    linarith
  have h5 := mul_le_mul_of_nonneg_left h3 (hW Y)
  simp only
  linarith

/-- There are invariant functions with energy close to the minimum. -/
theorem exists_invariant_test_le [Nonempty n] [ν.IsHaarMeasure]
    (hne : ∃ ψ : (L → Matrix n n ℂ) → ℝ, IsTest ψ ∧ 0 < normSqF μ ψ) (hW : ∀ Y, 0 ≤ W Y)
    (hWc : Continuous W) (hinv : ∀ (u : L → specialUnitaryGroup n ℂ) Y, W (act u Y) = W Y)
    {e : ℝ} (he : 0 < e) : ∃ f : (L → Matrix n n ℂ) → ℝ, IsTest f ∧ 0 < normSqF μ f ∧
      (∀ (u : L → specialUnitaryGroup n ℂ) Y, f (act u Y) = f Y) ∧
      formOf μ W f ≤ (groundEnergy μ W + e) * normSqF μ f := by
  obtain ⟨g, hg, hg0, hgE⟩ := exists_test_le hne W (half_pos he)
  obtain ⟨I, hI0, hI⟩ := exists_normSqF_radialPart ν (μ := μ) hg
  set E := groundEnergy μ W with hE
  have hE0 : 0 ≤ E := groundEnergy_nonneg hW
  set N := normSqF μ g with hN
  -- the loss of norm allowed
  set q := N * (e / 2) / (E + e) with hq
  have hq0 : 0 < q := by positivity
  set η := q / (2 * (I + 1)) with hη
  have hη0 : 0 < η := by positivity
  have h1 : 2 * η * I ≤ q := by
    rw [hη]
    have : 2 * (q / (2 * (I + 1))) * I = q * (I / (I + 1)) := by field_simp
    rw [this]
    exact mul_le_of_le_one_right hq0.le ((div_le_one (by linarith)).2 (by linarith))
  have h2 : N - q ≤ normSqF μ (radialPart ν η g) := by linarith [hI η hη0]
  have h3 : (E + e / 2) * N = (E + e) * (N - q) := by rw [hq]; field_simp; ring
  have h4 : 0 < N - q := by
    have h5 : 0 < (E + e) * (N - q) := by rw [← h3]; positivity
    exact (mul_pos_iff_of_pos_left (by linarith)).1 h5
  refine ⟨radialPart ν η g, isTest_radialPart ν hη0 hg, h4.trans_le h2, fun u Y ↦ ?_, ?_⟩
  · rw [radialPart, radialPart, average_act]
  · calc _ ≤ formOf μ W g := formOf_radialPart_le ν hW hWc hinv hg hη0
      _ ≤ (E + e / 2) * N := hgE
      _ = (E + e) * (N - q) := h3
      _ ≤ _ := by gcongr

/-! ### Concentration -/

/-- **Concentration on the group**: for an invariant function `f`, the mean of `G` with weight `f²`
is close to its mean over the group if the mean of the mass potential is small. -/
theorem exists_concentration [Nonempty n] [ν.IsHaarMeasure] {κ : ℝ} (hκ : 0 < κ)
    {G : (L → Matrix n n ℂ) → ℝ} (hG : Continuous G) (hGs : HasCompactSupport G) {ω : ℝ}
    (hω : 0 < ω) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : (L → Matrix n n ℂ) → ℝ, IsTest f →
      (∀ (u : L → specialUnitaryGroup n ℂ) Y, f (act u Y) = f Y) →
        |(∫ Y, G Y * f Y ^ 2 ∂μ) - (∫ u : L → specialUnitaryGroup n ℂ, G (coeLinks u)
          ∂(Measure.pi fun _ ↦ ν)) * normSqF μ f| ≤
            ω * normSqF μ f + C * ∫ Y, massPotential κ Y * f Y ^ 2 ∂μ := by
  obtain ⟨δ, hδ, hnear⟩ := exists_near_group (n := n) (L := L) hκ hG hω
  obtain ⟨B, hB⟩ := hGs.exists_bound_of_continuous hG
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set g₀ := ∫ u : L → specialUnitaryGroup n ℂ, G (coeLinks u) ∂(Measure.pi fun _ ↦ ν) with hg₀
  have hVc := continuous_massPotential (n := n) (L := L) κ
  have hV0 := massPotential_nonneg (n := n) (L := L) hκ.le
  have hicoe : Integrable (fun u : L → specialUnitaryGroup n ℂ ↦ G (coeLinks u))
      (Measure.pi fun _ ↦ ν) :=
    (hG.comp continuous_coeLinks).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hav : ∀ Y, |average ν G Y - g₀| ≤ ω + 2 * B / δ * massPotential κ Y := by
    intro Y
    rcases le_or_gt (massPotential κ Y) δ with h | h
    · obtain ⟨-, k, hk⟩ := hnear Y h
      have h1 : |average ν G Y - g₀| ≤ ω := by
        rw [← average_act ν G k Y, average, hg₀, ← integral_sub (integrable_act ν hG _) hicoe,
          ← Real.norm_eq_abs]
        have h2 := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : L ↦ ν)
          (f := fun u ↦ G (act u (act k Y)) - G (coeLinks u)) (C := ω)
          (Eventually.of_forall fun u ↦ hk u)
        simpa using h2
      have : 0 ≤ 2 * B / δ * massPotential κ Y := mul_nonneg (by positivity) (hV0 Y)
      linarith
    · have h1 : ‖average ν G Y‖ ≤ B := by
        have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : L ↦ ν)
          (f := fun u ↦ G (act u Y)) (C := B) (Eventually.of_forall fun u ↦ hB _)
        simpa [average] using this
      have h2 : ‖g₀‖ ≤ B := by
        have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : L ↦ ν)
          (f := fun u ↦ G (coeLinks u)) (C := B) (Eventually.of_forall fun u ↦ hB _)
        simpa using this
      have h3 : 2 * B ≤ 2 * B / δ * massPotential κ Y := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        gcongr
      have h4 : |average ν G Y - g₀| ≤ ‖average ν G Y‖ + ‖g₀‖ := abs_sub _ _
      linarith
  refine ⟨2 * B / δ, by positivity, fun f hf hinv ↦ ?_⟩
  have hfc := hf.contDiff.continuous
  have h1 := integral_average ν (μ := μ) (g := fun Y ↦ G Y * f Y ^ 2) (hG.mul (hfc.pow 2))
    hGs.mul_right
  have h2 : average ν (fun Y ↦ G Y * f Y ^ 2) = fun Y ↦ average ν G Y * f Y ^ 2 := by
    funext Y
    simp only [average, hinv, integral_mul_const]
  rw [h2] at h1
  have hiV := hf.integrable_mul_sq (μ := μ) hVc
  rw [← h1.2, normSqF, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub h1.1 (hf.integrable_sq.const_mul _),
    ← integral_add (hf.integrable_sq.const_mul _) (hiV.const_mul _), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hf.integrable_sq.const_mul _).add (hiV.const_mul _))
    (Eventually.of_forall fun Y ↦ ?_)
  rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f Y))]
  refine (mul_le_mul_of_nonneg_right (hav Y) (sq_nonneg _)).trans (le_of_eq ?_)
  ring

end LGT.Orbifold

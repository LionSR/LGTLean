/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.OneLinkUpper
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# One `U(1)` orbifold link: the infinite-mass limit of the levels

For `H = -½ Δ + (m² / 8) (|z|² - 1)²` on `L²(ℂ)`, the Hamiltonian of one orbifold link of
arXiv:2506.00755v4 with gauge group `U(1)` in suitable units, the lowest level of angular momentum
`ℓ` lies above the lowest level of angular momentum zero by `ℓ² / 2 + O(1 / m)`
(`LGT.Orbifold.OneLink.exists_abs_level_sub_le`). The numbers `ℓ² / 2` are the levels of the
Kogut–Susskind Hamiltonian `-½ ∂²/∂θ²` of the link.

Section 3 of the source finds the width `(2m)^(-1/2)` of the wave function of the scalars. The error
of the energy differences is of the smaller order `1 / m`.

**Scope restriction (one link of `U(1)`):** the source states the limit for `SU(N)` on a lattice;
here there is one link, no plaquette, and the levels are infima of Rayleigh quotients over compactly
supported `C¹` functions; see `docs/paper-gaps/bhm25_one_link_rotor.tex`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace LGT.Orbifold.OneLink

variable {ℓ : ℤ} {ψ f : ℂ → ℂ}

/-! ### The two cutoffs -/

/-- The profile `sin (π T(s) / 2)`. -/
def sinCut (s : ℝ) : ℝ := Real.sin (Real.pi / 2 * cut s)

/-- The profile `cos (π T(s) / 2)`. -/
def cosCut (s : ℝ) : ℝ := Real.cos (Real.pi / 2 * cut s)

theorem contDiff_sinCut : ContDiff ℝ 1 sinCut :=
  Real.contDiff_sin.comp (contDiff_const.mul (contDiff_cut (k := 1)))

theorem contDiff_cosCut : ContDiff ℝ 1 cosCut :=
  Real.contDiff_cos.comp (contDiff_const.mul (contDiff_cut (k := 1)))

theorem deriv_sinCut (s : ℝ) :
    deriv sinCut s = Real.cos (Real.pi / 2 * cut s) * (Real.pi / 2 * deriv cut s) :=
  ((((contDiff_cut (k := 1)).differentiable one_ne_zero s).hasDerivAt.const_mul _).sin).deriv

theorem deriv_cosCut (s : ℝ) :
    deriv cosCut s = -Real.sin (Real.pi / 2 * cut s) * (Real.pi / 2 * deriv cut s) :=
  ((((contDiff_cut (k := 1)).differentiable one_ne_zero s).hasDerivAt.const_mul _).cos).deriv

/-- The cutoff near the circle. -/
def near (z : ℂ) : ℝ := sinCut (4 * defect₁ z ^ 2)

/-- The cutoff away from the circle. -/
def away (z : ℂ) : ℝ := cosCut (4 * defect₁ z ^ 2)

theorem near_sq_add_away_sq (z : ℂ) : near z ^ 2 + away z ^ 2 = 1 := Real.sin_sq_add_cos_sq _

theorem contDiff_near : ContDiff ℝ 1 near :=
  contDiff_sinCut.comp (contDiff_const.mul (contDiff_defect₁.pow 2))

theorem contDiff_away : ContDiff ℝ 1 away :=
  contDiff_cosCut.comp (contDiff_const.mul (contDiff_defect₁.pow 2))

theorem near_eq_zero {z : ℂ} (h : 1 / 8 ≤ defect₁ z ^ 2) : near z = 0 := by
  rw [near, sinCut, cut_eq_zero (by linarith)]; simp

theorem away_sq_le (z : ℂ) : away z ^ 2 ≤ 16 * defect₁ z ^ 2 := by
  rcases le_or_gt (defect₁ z ^ 2) (1 / 16) with h | h
  · rw [away, cosCut, cut_eq_one (by linarith), mul_one, Real.cos_pi_div_two]
    nlinarith [sq_nonneg (defect₁ z)]
  · nlinarith [near_sq_add_away_sq z, sq_nonneg (near z)]

/-- The localization error is bounded by a multiple of `(|z|² - 1)²`. -/
theorem exists_localization_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ,
    gradSq (fun z ↦ (near z : ℂ)) z + gradSq (fun z ↦ (away z : ℂ)) z ≤ C * defect₁ z ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := exists_deriv_cut_bound
  refine ⟨512 * (Real.pi / 2 * B) ^ 2, by positivity, fun z ↦ ?_⟩
  have h1 : gradSq (fun z ↦ (near z : ℂ)) z = _ := gradSq_radial contDiff_sinCut 4 z
  have h2 : gradSq (fun z ↦ (away z : ℂ)) z = _ := gradSq_radial contDiff_cosCut 4 z
  rw [h1, h2, deriv_sinCut, deriv_cosCut]
  set y := 4 * defect₁ z ^ 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have h3 := Real.sin_sq_add_cos_sq (Real.pi / 2 * cut y)
  have h4 : 16 * (4 : ℝ) ^ 2 * (Real.cos (Real.pi / 2 * cut y) * (Real.pi / 2 * deriv cut y)) ^ 2 *
      defect₁ z ^ 2 * ‖z‖ ^ 2 + 16 * (4 : ℝ) ^ 2 *
      (-Real.sin (Real.pi / 2 * cut y) * (Real.pi / 2 * deriv cut y)) ^ 2 * defect₁ z ^ 2 *
      ‖z‖ ^ 2 = 256 * ((Real.pi / 2 * deriv cut y) ^ 2 * ‖z‖ ^ 2) * defect₁ z ^ 2 := by
    linear_combination 256 * (Real.pi / 2 * deriv cut y) ^ 2 * defect₁ z ^ 2 * ‖z‖ ^ 2 * h3
  rw [h4]
  rcases le_or_gt y (1 / 2) with h | h
  · have h5 : (Real.pi / 2 * deriv cut y) ^ 2 ≤ (Real.pi / 2 * B) ^ 2 := by
      rw [← sq_abs (Real.pi / 2 * deriv cut y), abs_mul, abs_of_pos (by positivity)]
      gcongr
      exact hB y hy0
    have h6 : ‖z‖ ^ 2 ≤ 2 := by
      have : defect₁ z ≤ 1 := by nlinarith
      unfold defect₁ at this
      linarith
    calc _ ≤ 256 * ((Real.pi / 2 * B) ^ 2 * 2) * defect₁ z ^ 2 := by gcongr
      _ = _ := by ring
  · rw [deriv_cut_eq_zero h]
    simp
    positivity

/-- Products with a radial cutoff keep the angular momentum. -/
theorem IsTrial.mul_radial (hf : IsTrial ℓ f) {A : ℂ → ℝ} (hA : ContDiff ℝ 1 A)
    (hinv : ∀ w z : ℂ, ‖w‖ = 1 → A (w * z) = A z) : IsTrial ℓ fun z ↦ (A z : ℂ) * f z where
  contDiff := (Complex.ofRealCLM.contDiff.comp hA).mul hf.contDiff
  hasCompactSupport := hf.hasCompactSupport.mul_left
  equivariant w z hw := by
    rw [hinv w z hw, hf.equivariant w z hw]; ring

theorem defect₁_mul {w : ℂ} (hw : ‖w‖ = 1) (z : ℂ) : defect₁ (w * z) = defect₁ z := by
  rw [defect₁, defect₁, norm_mul, hw, one_mul]

/-! ### Multiplication by a phase -/

/-- The function `(z / |z|)^ℓ f(z)`. -/
def withPhase (ℓ : ℤ) (f : ℂ → ℂ) (z : ℂ) : ℂ := (z / (‖z‖ : ℂ)) ^ ℓ * f z

theorem norm_withPhase {z : ℂ} (hz : z ≠ 0) : ‖withPhase ℓ f z‖ = ‖f z‖ := by
  rw [withPhase, norm_mul, norm_zpow, norm_div, Complex.norm_real, norm_norm,
    div_self (norm_ne_zero_iff.2 hz), one_zpow, one_mul]

theorem contDiffAt_zpow {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 1 g z) (h0 : g z ≠ 0) (ℓ : ℤ) :
    ContDiffAt ℝ 1 (fun z ↦ g z ^ ℓ) z := by
  cases ℓ with
  | ofNat k => simpa using hg.pow k
  | negSucc k =>
    simp only [zpow_negSucc]
    exact (hg.pow (k + 1)).inv (pow_ne_zero _ h0)

theorem isTrial_withPhase (hf : IsTrial 0 f) (hf0 : ∀ᶠ z in 𝓝 0, f z = 0) :
    IsTrial ℓ (withPhase ℓ f) where
  contDiff := by
    refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    rcases eq_or_ne z 0 with rfl | hz
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hf0] with y hy
      rw [withPhase, hy, mul_zero]
    · have hn : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
      have h1 : ContDiffAt ℝ 1 (fun z : ℂ ↦ ((‖z‖ : ℝ) : ℂ)) z :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz)
      have h2 : ContDiffAt ℝ 1 (fun z : ℂ ↦ z / ((‖z‖ : ℝ) : ℂ)) z := by
        simp only [div_eq_mul_inv]
        exact contDiffAt_id.mul (h1.inv hn)
      exact (contDiffAt_zpow h2 (div_ne_zero hz hn) ℓ).mul
        hf.contDiff.contDiffAt
  hasCompactSupport := hf.hasCompactSupport.mul_left
  equivariant w z hw := by
    have h1 := hf.equivariant w z hw
    rw [zpow_zero, one_mul] at h1
    rw [withPhase, withPhase, h1, norm_mul, hw, one_mul, mul_div_assoc, mul_zpow, mul_assoc]

/-- A phase of angular momentum `ℓ` adds `ℓ² |f|² / |z|²` to the gradient of a radial function. -/
theorem gradSq_withPhase (hf : IsTrial 0 f) (hf0 : ∀ᶠ z in 𝓝 0, f z = 0) {z : ℂ} (hz : z ≠ 0) :
    gradSq (withPhase ℓ f) z = gradSq f z + ℓ ^ 2 * ‖f z‖ ^ 2 / ‖z‖ ^ 2 := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have ht : IsTrial ℓ (withPhase ℓ f) := isTrial_withPhase hf hf0
  have hrad : ‖fderiv ℝ (withPhase ℓ f) z z‖ = ‖fderiv ℝ f z z‖ := by
    have h1 := HasFDerivAt.hasLineDerivAt
      (ht.contDiff.differentiable one_ne_zero z).hasFDerivAt z
    have h2 := HasFDerivAt.hasLineDerivAt
      (hf.contDiff.differentiable one_ne_zero z).hasFDerivAt z
    have h3 : HasDerivAt (fun s : ℝ ↦ (z / (‖z‖ : ℂ)) ^ ℓ * f (z + s • z))
        ((z / (‖z‖ : ℂ)) ^ ℓ * fderiv ℝ f z z) 0 := HasDerivAt.const_mul _ h2
    have h4 : HasDerivAt (fun s : ℝ ↦ withPhase ℓ f (z + s • z))
        ((z / (‖z‖ : ℂ)) ^ ℓ * fderiv ℝ f z z) 0 := by
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
      have hs' : 0 < 1 + s := by linarith
      have e1 : z + s • z = ((1 + s : ℝ) : ℂ) * z := by
        rw [Complex.real_smul]; push_cast; ring
      have e2 : z + s • z ≠ 0 := by
        rw [e1]; exact mul_ne_zero (by exact_mod_cast hs'.ne') hz
      rw [withPhase]
      congr 2
      rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs', Complex.ofReal_mul,
        mul_div_mul_left _ _ (by exact_mod_cast hs'.ne')]
    rw [HasDerivAt.unique h1 h4, norm_mul, norm_zpow, norm_div, Complex.norm_real, norm_norm,
      div_self hz0.ne', one_zpow, one_mul]
  have h1 := norm_sq_mul_gradSq (withPhase ℓ f) z
  have h2 := norm_sq_mul_gradSq f z
  have h3 : ‖fderiv ℝ (withPhase ℓ f) z (Complex.I * z)‖ ^ 2 = ℓ ^ 2 * ‖f z‖ ^ 2 := by
    rw [fderiv_angular ht, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_pow,
      Complex.norm_intCast, sq_abs, norm_withPhase hz]
  have h4 : fderiv ℝ f z (Complex.I * z) = 0 := by simpa using fderiv_angular hf z
  rw [hrad, h3] at h1
  rw [h4, norm_zero, zero_pow two_ne_zero, add_zero] at h2
  field_simp
  linarith

/-! ### The upper bound -/

/-- The second moment of `|z|² - 1` is bounded by the energy. -/
theorem second_moment_le (hf : IsTrial ℓ f) {m : ℝ} (hm : 0 < m) :
    ∫ z, defect₁ z ^ 2 * ‖f z‖ ^ 2 ≤ 8 / m ^ 2 * energy 1 m f := by
  have hd : Continuous defect₁ := (contDiff_defect₁ (k := 0)).continuous
  rw [energy, ← integral_const_mul]
  refine integral_mono (integrable_mul_norm_sq hf.contDiff hf.hasCompactSupport (hd.pow 2))
    ((integrable_energy hf.contDiff hf.hasCompactSupport _ _).const_mul _) fun z ↦ ?_
  have h := gradSq_nonneg f z
  have h1 : 8 / m ^ 2 * (1 / 2 * gradSq f z + m ^ 2 / 8 * (‖z‖ ^ 2 - 1) ^ 2 * ‖f z‖ ^ 2) =
      4 / m ^ 2 * gradSq f z + defect₁ z ^ 2 * ‖f z‖ ^ 2 := by
    unfold defect₁; field_simp; ring
  simp only
  rw [h1]
  have : 0 ≤ 4 / m ^ 2 * gradSq f z := by positivity
  linarith

/-- The energies of the two localized functions. -/
theorem energy_localization_le {C : ℝ}
    (hC : ∀ z : ℂ, gradSq (fun z ↦ (near z : ℂ)) z + gradSq (fun z ↦ (away z : ℂ)) z ≤
      C * defect₁ z ^ 2) (hf : IsTrial 0 f) (m : ℝ) :
    energy 1 m (fun z ↦ (near z : ℂ) * f z) + energy 1 m (fun z ↦ (away z : ℂ) * f z) ≤
      energy 1 m f + C / 2 * ∫ z, defect₁ z ^ 2 * ‖f z‖ ^ 2 := by
  have hd : Continuous defect₁ := (contDiff_defect₁ (k := 0)).continuous
  have hn := hf.mul_radial contDiff_near fun w z hw ↦ by rw [near, near, defect₁_mul hw]
  have ha := hf.mul_radial contDiff_away fun w z hw ↦ by rw [away, away, defect₁_mul hw]
  have i1 := integrable_energy hn.contDiff hn.hasCompactSupport 1 m
  have i2 := integrable_energy ha.contDiff ha.hasCompactSupport 1 m
  have i3 := integrable_energy hf.contDiff hf.hasCompactSupport 1 m
  have i4 := (integrable_mul_norm_sq hf.contDiff hf.hasCompactSupport
    (g := fun z ↦ defect₁ z ^ 2) (hd.pow 2)).const_mul (C / 2)
  rw [energy, energy, energy, ← integral_const_mul, ← integral_add i1 i2, ← integral_add i3 i4]
  refine integral_mono (i1.add i2) (i3.add i4) fun z ↦ ?_
  have h1 := gradSq_localization contDiff_near contDiff_away near_sq_add_away_sq hf.contDiff z
  have h2 := mul_le_mul_of_nonneg_right (hC z) (sq_nonneg ‖f z‖)
  have h3 : ‖(near z : ℂ) * f z‖ ^ 2 + ‖(away z : ℂ) * f z‖ ^ 2 = ‖f z‖ ^ 2 := by
    rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← add_mul, near_sq_add_away_sq, one_mul]
  simp only
  have h4 : m ^ 2 / 8 * (‖z‖ ^ 2 - 1) ^ 2 * ‖(near z : ℂ) * f z‖ ^ 2 +
      m ^ 2 / 8 * (‖z‖ ^ 2 - 1) ^ 2 * ‖(away z : ℂ) * f z‖ ^ 2 =
      m ^ 2 / 8 * (‖z‖ ^ 2 - 1) ^ 2 * ‖f z‖ ^ 2 := by rw [← mul_add, h3]
  linarith

theorem normSq_localization (hf : IsTrial 0 f) :
    normSq (fun z ↦ (near z : ℂ) * f z) + normSq (fun z ↦ (away z : ℂ) * f z) = normSq f ∧
      normSq (fun z ↦ (away z : ℂ) * f z) ≤ 16 * ∫ z, defect₁ z ^ 2 * ‖f z‖ ^ 2 := by
  have hd : Continuous defect₁ := (contDiff_defect₁ (k := 0)).continuous
  have hn := hf.mul_radial contDiff_near fun w z hw ↦ by rw [near, near, defect₁_mul hw]
  have ha := hf.mul_radial contDiff_away fun w z hw ↦ by rw [away, away, defect₁_mul hw]
  have i1 := integrable_norm_sq hn.contDiff hn.hasCompactSupport
  have i2 := integrable_norm_sq ha.contDiff ha.hasCompactSupport
  have e : ∀ (r : ℝ) (w : ℂ), ‖(r : ℂ) * w‖ ^ 2 = r ^ 2 * ‖w‖ ^ 2 := fun r w ↦ by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  constructor
  · rw [normSq, normSq, normSq, ← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [e]
    rw [← add_mul, near_sq_add_away_sq, one_mul]
  · rw [normSq, ← integral_const_mul]
    refine integral_mono i2
      ((integrable_mul_norm_sq hf.contDiff hf.hasCompactSupport (hd.pow 2)).const_mul _)
      fun z ↦ ?_
    simp only [e]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (away_sq_le z) (sq_nonneg _)

/-- The energy of a radial function near the circle multiplied by a phase. -/
theorem energy_withPhase_le (hf : IsTrial 0 f) (hs : ∀ z, 1 / 8 ≤ defect₁ z ^ 2 → f z = 0)
    (hf0 : ∀ᶠ z in 𝓝 0, f z = 0) (m : ℝ) :
    energy 1 m (withPhase ℓ f) ≤ energy 1 m f + ℓ ^ 2 / 2 *
      (normSq f - (∫ z, (‖z‖ ^ 2 - 1) * ‖f z‖ ^ 2) + 4 * ∫ z, defect₁ z ^ 2 * ‖f z‖ ^ 2) := by
  have hd : Continuous defect₁ := (contDiff_defect₁ (k := 0)).continuous
  have ht : IsTrial ℓ (withPhase ℓ f) := isTrial_withPhase hf hf0
  have i1 := integrable_energy hf.contDiff hf.hasCompactSupport 1 m
  have i2 := integrable_norm_sq hf.contDiff hf.hasCompactSupport
  have i3 := integrable_mul_norm_sq hf.contDiff hf.hasCompactSupport
    (g := fun z ↦ ‖z‖ ^ 2 - 1) (by fun_prop)
  have i4 := integrable_mul_norm_sq hf.contDiff hf.hasCompactSupport
    (g := fun z ↦ defect₁ z ^ 2) (hd.pow 2)
  have i5 : Integrable fun z ↦ ‖f z‖ ^ 2 - (‖z‖ ^ 2 - 1) * ‖f z‖ ^ 2 := i2.sub i3
  have i6 : Integrable fun z ↦ (ℓ : ℝ) ^ 2 / 2 * ((‖f z‖ ^ 2 - (‖z‖ ^ 2 - 1) * ‖f z‖ ^ 2) +
      4 * (defect₁ z ^ 2 * ‖f z‖ ^ 2)) := (i5.add (i4.const_mul 4)).const_mul _
  rw [energy, energy, normSq, ← integral_const_mul 4, ← integral_sub i2 i3,
    ← integral_add i5 (i4.const_mul 4), ← integral_const_mul, ← integral_add i1 i6]
  refine integral_mono_ae (integrable_energy ht.contDiff ht.hasCompactSupport 1 m)
    (i1.add i6) ?_
  have hae : ∀ᵐ z : ℂ, z ≠ 0 := by simp [ae_iff]
  filter_upwards [hae] with z hz
  have hz0 : 0 < ‖z‖ ^ 2 := by positivity
  rw [gradSq_withPhase hf hf0 hz, norm_withPhase hz]
  have key : ‖f z‖ ^ 2 / ‖z‖ ^ 2 ≤
      ‖f z‖ ^ 2 - (‖z‖ ^ 2 - 1) * ‖f z‖ ^ 2 + 4 * (defect₁ z ^ 2 * ‖f z‖ ^ 2) := by
    rcases le_or_gt (1 / 8) (defect₁ z ^ 2) with h | h
    · rw [hs z h]; simp
    · have h1 : 1 / 2 ≤ ‖z‖ ^ 2 := by unfold defect₁ at h; nlinarith
      have h2 : 1 ≤ (1 - (‖z‖ ^ 2 - 1) + 4 * defect₁ z ^ 2) * ‖z‖ ^ 2 := by
        unfold defect₁
        nlinarith [mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (‖z‖ ^ 2 - 1))]
      rw [div_le_iff₀ hz0]
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖f z‖)]
  have h5 : (ℓ : ℝ) ^ 2 * ‖f z‖ ^ 2 / ‖z‖ ^ 2 = ℓ ^ 2 * (‖f z‖ ^ 2 / ‖z‖ ^ 2) := by ring
  have h6 := mul_le_mul_of_nonneg_left key (sq_nonneg (ℓ : ℝ))
  rw [h5]
  linarith

theorem eventually_near_zero : ∀ᶠ z : ℂ in 𝓝 0, 1 / 8 ≤ defect₁ z ^ 2 := by
  have hd : Continuous fun z ↦ defect₁ z ^ 2 :=
    (contDiff_defect₁ (k := 0)).continuous.pow 2
  have h : (1 / 8 : ℝ) < defect₁ 0 ^ 2 := by simp [defect₁]; norm_num
  exact (hd.continuousAt.eventually (lt_mem_nhds h)).mono fun z hz ↦ hz.le

/-- **The upper bound**: trial functions of angular momentum `ℓ`. -/
theorem exists_upper_bound (ℓ : ℤ) : ∃ C M : ℝ, 0 ≤ C ∧ 1 ≤ M ∧ ∀ m : ℝ, M ≤ m →
    (∃ ψ, IsTrial ℓ ψ ∧ 0 < normSq ψ) ∧ level m ℓ ≤ level m 0 + ℓ ^ 2 / 2 + C / m := by
  obtain ⟨K, hK0, hK⟩ := exists_level_zero_le
  obtain ⟨G, hG0, hG⟩ := exists_localization_bound
  set D₁ := 1 + 4 * G * (K + 1) with hD₁
  set D₂ := 2 * D₁ + 8 * K + 2 with hD₂
  have hD₁0 : 0 ≤ D₁ := by positivity
  have hD₂0 : 0 ≤ D₂ := by positivity
  refine ⟨2 * D₁ + ℓ ^ 2 / 2 * (D₂ + 32 * (K + 2 * D₁)), 256 * (K + 1), by positivity,
    by linarith, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  obtain ⟨hann, hLK⟩ := hK m hm1
  set L := level m 0 with hL
  have hL0 : 0 ≤ L := level_nonneg _ _
  obtain ⟨f, hf, hN, hE⟩ := exists_trial_lt ⟨_, isTrial_annular hm1, hann⟩ m
    (one_div_pos.2 hm0)
  have hinv : 1 / m ≤ 1 := by rw [div_le_one hm0]; exact hm1
  -- the second moment of `f`
  have hX := second_moment_le hf hm0
  have hX' : ∫ z, defect₁ z ^ 2 * ‖f z‖ ^ 2 ≤ 8 * (K + 1) / m * normSq f := by
    refine hX.trans ?_
    have h1 : energy 1 m f ≤ (K + 1) * m * normSq f := by
      refine hE.trans (mul_le_mul_of_nonneg_right ?_ hN.le)
      nlinarith
    calc _ ≤ 8 / m ^ 2 * ((K + 1) * m * normSq f) := by gcongr
      _ = _ := by field_simp
  -- the localized function
  have hn := hf.mul_radial contDiff_near fun w z hw ↦ by rw [near, near, defect₁_mul hw]
  have ha := hf.mul_radial contDiff_away fun w z hw ↦ by rw [away, away, defect₁_mul hw]
  have hloc := energy_localization_le hG hf m
  obtain ⟨hN1, hN2⟩ := normSq_localization hf
  have hEa := level_mul_normSq_le ha m
  set F : ℂ → ℂ := fun z ↦ (near z : ℂ) * f z with hF
  set A : ℂ → ℂ := fun z ↦ (away z : ℂ) * f z with hA
  have hNF : normSq f ≤ 2 * normSq F := by
    have h1 : 16 * (8 * (K + 1) / m * normSq f) ≤ 1 / 2 * normSq f := by
      have h2 : 16 * (8 * (K + 1) / m) ≤ 1 / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hm0]; linarith
      calc _ = 16 * (8 * (K + 1) / m) * normSq f := by ring
        _ ≤ _ := by gcongr
    linarith
  have hNF0 : 0 < normSq F := by linarith
  have hEF : energy 1 m F ≤ (L + 2 * D₁ / m) * normSq F := by
    have h1 : G / 2 * ∫ z, defect₁ z ^ 2 * ‖f z‖ ^ 2 ≤ G / 2 * (8 * (K + 1) / m * normSq f) := by
      gcongr
    have h2 : energy 1 m F ≤ L * normSq F + D₁ / m * normSq f := by
      have h3 : D₁ / m * normSq f =
          1 / m * normSq f + G / 2 * (8 * (K + 1) / m * normSq f) := by rw [hD₁]; ring
      have h4 : L * normSq f = L * normSq F + L * normSq A := by rw [← hN1]; ring
      rw [h3]
      linarith
    calc _ ≤ L * normSq F + D₁ / m * (2 * normSq F) := h2.trans (by gcongr)
      _ = _ := by ring
  -- moments of the localized function
  have hX2 : ∫ z, defect₁ z ^ 2 * ‖F z‖ ^ 2 ≤ 8 * (K + 2 * D₁) / m * normSq F := by
    refine (second_moment_le hn hm0).trans ?_
    have h1 : energy 1 m F ≤ (K + 2 * D₁) * m * normSq F := by
      refine hEF.trans (mul_le_mul_of_nonneg_right ?_ hNF0.le)
      have : 2 * D₁ / m ≤ 2 * D₁ * m := by
        rw [div_le_iff₀ hm0]; nlinarith [mul_nonneg hD₁0 hm0.le]
      linarith
    calc _ ≤ 8 / m ^ 2 * ((K + 2 * D₁) * m * normSq F) := by gcongr
      _ = _ := by field_simp
  have hX1 : -∫ z, (‖z‖ ^ 2 - 1) * ‖F z‖ ^ 2 ≤ D₂ / m * normSq F := by
    have h1 := level_mul_le_energy_sub hn (c := -1) hm0 (by norm_num; nlinarith)
    rw [abs_neg, abs_one, mul_one, neg_sq, one_pow, mul_one, neg_one_mul, sub_neg_eq_add] at h1
    have h2 : 8 / m ^ 2 * L ≤ 8 * K / m := by
      calc _ ≤ 8 / m ^ 2 * (K * m) := by gcongr
        _ = _ := by field_simp
    have h3 : 2 / m ^ 2 ≤ 2 / m := by
      gcongr
      nlinarith
    have h4 : (L - (8 * K / m + 2 / m)) * normSq F ≤
        ((1 - 8 / m ^ 2) * L - 2 / m ^ 2) * normSq F :=
      mul_le_mul_of_nonneg_right (by linarith) hNF0.le
    have h5 : D₂ / m * normSq F =
        (L + 2 * D₁ / m) * normSq F - (L - (8 * K / m + 2 / m)) * normSq F := by
      rw [hD₂]; ring
    rw [h5]
    linarith
  -- the trial function
  have hFs : ∀ z, 1 / 8 ≤ defect₁ z ^ 2 → F z = 0 := fun z hz ↦ by
    simp [hF, near_eq_zero hz]
  have hF0 : ∀ᶠ z in 𝓝 0, F z = 0 := eventually_near_zero.mono hFs
  have ht : IsTrial ℓ (withPhase ℓ F) := isTrial_withPhase hn hF0
  have hNt : normSq (withPhase ℓ F) = normSq F := by
    refine integral_congr_ae ?_
    have hae : ∀ᵐ z : ℂ, z ≠ 0 := by simp [ae_iff]
    filter_upwards [hae] with z hz
    rw [norm_withPhase hz]
  have hNt0 : 0 < normSq (withPhase ℓ F) := by rw [hNt]; exact hNF0
  refine ⟨⟨_, ht, hNt0⟩, level_le ht hNt0 ?_⟩
  rw [hNt]
  refine (energy_withPhase_le hn hFs hF0 m).trans ?_
  have h1 : normSq F - (∫ z, (‖z‖ ^ 2 - 1) * ‖F z‖ ^ 2) + 4 * ∫ z, defect₁ z ^ 2 * ‖F z‖ ^ 2 ≤
      (1 + (D₂ + 32 * (K + 2 * D₁)) / m) * normSq F := by
    calc _ ≤ normSq F + D₂ / m * normSq F + 4 * (8 * (K + 2 * D₁) / m * normSq F) := by linarith
      _ = _ := by ring
  calc _ ≤ (L + 2 * D₁ / m) * normSq F +
        ℓ ^ 2 / 2 * ((1 + (D₂ + 32 * (K + 2 * D₁)) / m) * normSq F) := by gcongr
    _ = _ := by ring

/-- **The infinite-mass limit of one `U(1)` link, with the rate `1 / m`**: the lowest level of
angular momentum `ℓ` of `-½ Δ + (m² / 8) (|z|² - 1)²` differs from the lowest level of angular
momentum zero by `ℓ² / 2 + O(1 / m)`. -/
theorem exists_abs_level_sub_le (ℓ : ℤ) : ∃ C : ℝ, ∀ᶠ m : ℝ in atTop,
    |level m ℓ - level m 0 - ℓ ^ 2 / 2| ≤ C / m := by
  obtain ⟨C, M, hC0, hM, hup⟩ := exists_upper_bound ℓ
  obtain ⟨K, hK0, hK⟩ := exists_level_zero_le
  refine ⟨C + (4 * ℓ ^ 2 * K + ℓ ^ 4 / 2), ?_⟩
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (4 * (ℓ : ℝ) ^ 2)] with m h1 h2
  have hm1 : 1 ≤ m := hM.trans h1
  have hm0 : 0 < m := by linarith
  obtain ⟨hne, hu⟩ := hup m h1
  have hLK := (hK m hm1).2
  have hl : (1 - 4 * ℓ ^ 2 / m ^ 2) * level m 0 + (ℓ ^ 2 / 2 - ℓ ^ 4 / (2 * m ^ 2)) ≤ level m ℓ :=
    le_level hne fun ψ hψ ↦ lower_bound hm0 (by nlinarith) hψ
  have h3 : 4 * (ℓ : ℝ) ^ 2 / m ^ 2 * level m 0 ≤ 4 * ℓ ^ 2 * K / m := by
    calc _ ≤ 4 * (ℓ : ℝ) ^ 2 / m ^ 2 * (K * m) := by gcongr
      _ = _ := by field_simp
  have h4 : (ℓ : ℝ) ^ 4 / (2 * m ^ 2) ≤ ℓ ^ 4 / 2 / m := by
    rw [div_div]
    gcongr
    nlinarith
  have h5 : (C + (4 * ℓ ^ 2 * K + ℓ ^ 4 / 2)) / m =
      C / m + (4 * ℓ ^ 2 * K / m + ℓ ^ 4 / 2 / m) := by ring
  have h6 : 0 ≤ C / m := by positivity
  have h7 : 0 ≤ 4 * (ℓ : ℝ) ^ 2 * K / m + ℓ ^ 4 / 2 / m := by positivity
  rw [h5, abs_le]
  constructor <;> linarith

end LGT.Orbifold.OneLink

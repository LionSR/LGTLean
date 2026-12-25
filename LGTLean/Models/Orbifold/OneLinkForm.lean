/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The energy form of one `U(1)` orbifold link

For one link with gauge group `U(1)` the orbifold Hamiltonian of arXiv:2506.00755v4,
`eq:Hamiltonian_orbifold` with the first term of `eq:H_add`, is in suitable units

  `H = -½ Δ + (m² / 8) (|z|² - 1)²` on `L²(ℂ)`,

normalized so that the frequency of the radial oscillation is `m`. This file defines its quadratic
form on compactly supported `C¹` functions, the lowest value `level m ℓ` of the form among functions
of angular momentum `ℓ`, and the scaling relation between different radii and masses.

The statements are variational: `level m ℓ` is an infimum of Rayleigh quotients, and no
self-adjoint operator is constructed.
-/

open MeasureTheory Set

noncomputable section

namespace LGT.Orbifold.OneLink

/-- The squared length of the gradient of a function on `ℂ`. -/
def gradSq (ψ : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖fderiv ℝ ψ z 1‖ ^ 2 + ‖fderiv ℝ ψ z Complex.I‖ ^ 2

/-- The quadratic form of `-½ Δ + (m² / 8) (|z|² - s)²`. -/
def energy (s m : ℝ) (ψ : ℂ → ℂ) : ℝ :=
  ∫ z, (1 / 2 * gradSq ψ z + m ^ 2 / 8 * (‖z‖ ^ 2 - s) ^ 2 * ‖ψ z‖ ^ 2)

/-- The squared `L²` norm. -/
def normSq (ψ : ℂ → ℂ) : ℝ := ∫ z, ‖ψ z‖ ^ 2

/-- Compactly supported `C¹` functions of angular momentum `ℓ`. -/
structure IsTrial (ℓ : ℤ) (ψ : ℂ → ℂ) : Prop where
  contDiff : ContDiff ℝ 1 ψ
  hasCompactSupport : HasCompactSupport ψ
  equivariant : ∀ w z : ℂ, ‖w‖ = 1 → ψ (w * z) = w ^ ℓ * ψ z

/-- The lowest energy of angular momentum `ℓ`: the infimum of the Rayleigh quotients. -/
def level (m : ℝ) (ℓ : ℤ) : ℝ :=
  sInf {e | ∃ ψ, IsTrial ℓ ψ ∧ 0 < normSq ψ ∧ e = energy 1 m ψ / normSq ψ}

theorem gradSq_nonneg (ψ : ℂ → ℂ) (z : ℂ) : 0 ≤ gradSq ψ z := by unfold gradSq; positivity

variable {ℓ : ℤ} {ψ : ℂ → ℂ}

theorem energy_nonneg (s m : ℝ) (ψ : ℂ → ℂ) : 0 ≤ energy s m ψ :=
  integral_nonneg fun z ↦ by
    have := gradSq_nonneg ψ z
    simp only [Pi.zero_apply]
    positivity

theorem normSq_nonneg (ψ : ℂ → ℂ) : 0 ≤ normSq ψ := integral_nonneg fun _ ↦ sq_nonneg _

theorem continuous_gradSq (h : ContDiff ℝ 1 ψ) : Continuous (gradSq ψ) := by
  have hc := h.continuous_fderiv one_ne_zero
  exact ((hc.clm_apply continuous_const).norm.pow 2).add
    ((hc.clm_apply continuous_const).norm.pow 2)

theorem integrable_gradSq (h : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    Integrable (gradSq ψ) := by
  refine (continuous_gradSq h).integrable_of_hasCompactSupport ((hs.fderiv ℝ).mono ?_)
  intro z hz h'
  exact hz (by simp [gradSq, h'])

/-- Continuous multiples of `|ψ|²` are integrable. -/
theorem integrable_mul_norm_sq (h : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) {g : ℂ → ℝ}
    (hg : Continuous g) : Integrable fun z ↦ g z * ‖ψ z‖ ^ 2 := by
  refine (hg.mul (h.continuous.norm.pow 2)).integrable_of_hasCompactSupport (hs.mono ?_)
  intro z hz h'
  exact hz (by simp [h'])

theorem integrable_norm_sq (h : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    Integrable fun z ↦ ‖ψ z‖ ^ 2 := by
  simpa using integrable_mul_norm_sq h hs (g := fun _ ↦ 1) continuous_const

theorem integrable_energy (h : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) (s m : ℝ) :
    Integrable fun z ↦ 1 / 2 * gradSq ψ z + m ^ 2 / 8 * (‖z‖ ^ 2 - s) ^ 2 * ‖ψ z‖ ^ 2 :=
  ((integrable_gradSq h hs).const_mul _).add (integrable_mul_norm_sq h hs (by fun_prop))

theorem level_mul_normSq_le (hψ : IsTrial ℓ ψ) (m : ℝ) :
    level m ℓ * normSq ψ ≤ energy 1 m ψ := by
  rcases (normSq_nonneg ψ).eq_or_lt with h | h
  · rw [← h, mul_zero]; exact energy_nonneg _ _ _
  · rw [← le_div_iff₀ h]
    refine csInf_le ⟨0, ?_⟩ ⟨ψ, hψ, h, rfl⟩
    rintro e ⟨φ, -, hφ, rfl⟩
    exact div_nonneg (energy_nonneg _ _ _) hφ.le

theorem level_nonneg (m : ℝ) (ℓ : ℤ) : 0 ≤ level m ℓ := by
  refine Real.sInf_nonneg ?_
  rintro e ⟨φ, -, hφ, rfl⟩
  exact div_nonneg (energy_nonneg _ _ _) hφ.le

/-- An upper bound of the level by a trial function. -/
theorem level_le (hψ : IsTrial ℓ ψ) (h : 0 < normSq ψ) {m b : ℝ}
    (hb : energy 1 m ψ ≤ b * normSq ψ) : level m ℓ ≤ b :=
  le_of_mul_le_mul_right ((level_mul_normSq_le hψ m).trans hb) h

/-- A lower bound of the level, given one trial function. -/
theorem le_level (hne : ∃ ψ, IsTrial ℓ ψ ∧ 0 < normSq ψ) {m b : ℝ}
    (hb : ∀ ψ, IsTrial ℓ ψ → b * normSq ψ ≤ energy 1 m ψ) : b ≤ level m ℓ := by
  obtain ⟨φ, hφ, hφ0⟩ := hne
  refine le_csInf ⟨_, φ, hφ, hφ0, rfl⟩ ?_
  rintro e ⟨ψ, hψ, h, rfl⟩
  rw [le_div_iff₀ h]
  exact hb ψ hψ

/-- A trial function whose energy is close to the level. -/
theorem exists_trial_lt (hne : ∃ ψ, IsTrial ℓ ψ ∧ 0 < normSq ψ) (m : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ, IsTrial ℓ ψ ∧ 0 < normSq ψ ∧ energy 1 m ψ ≤ (level m ℓ + ε) * normSq ψ := by
  obtain ⟨φ, hφ, hφ0⟩ := hne
  obtain ⟨e, ⟨ψ, hψ, h, rfl⟩, he⟩ := Real.lt_sInf_add_pos
    (s := {e | ∃ ψ, IsTrial ℓ ψ ∧ 0 < normSq ψ ∧ e = energy 1 m ψ / normSq ψ})
    ⟨_, φ, hφ, hφ0, rfl⟩ hε
  exact ⟨ψ, hψ, h, (div_le_iff₀ h).1 he.le⟩

/-! ### Scaling -/

theorem fderiv_comp_mul (h : ContDiff ℝ 1 ψ) (r : ℝ) (z v : ℂ) :
    fderiv ℝ (fun z ↦ ψ (r • z)) z v = r • fderiv ℝ ψ (r • z) v := by
  have h1 := ((h.differentiable one_ne_zero (r • z)).hasFDerivAt).comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul r)
  have h2 : fderiv ℝ (fun z ↦ ψ (r • z)) z = _ := h1.fderiv
  rw [h2]
  simp

theorem gradSq_comp_mul (h : ContDiff ℝ 1 ψ) (r : ℝ) (z : ℂ) :
    gradSq (fun z ↦ ψ (r • z)) z = r ^ 2 * gradSq ψ (r • z) := by
  simp only [gradSq, fderiv_comp_mul h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem IsTrial.comp_mul (h : IsTrial ℓ ψ) {r : ℝ} (hr : r ≠ 0) :
    IsTrial ℓ fun z ↦ ψ (r • z) where
  contDiff := h.contDiff.comp (contDiff_const_smul r)
  hasCompactSupport := h.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero r hr)
  equivariant w z hw := by
    rw [← h.equivariant w _ hw]
    congr 1
    simp only [Complex.real_smul]
    ring

theorem integral_comp_mul (f : ℂ → ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ z, f (r • z) = (r ^ 2)⁻¹ * ∫ z, f z := by
  rw [Measure.integral_comp_smul_of_nonneg volume f r (hR := hr.le),
    Complex.finrank_real_complex, smul_eq_mul]

theorem normSq_comp_mul (ψ : ℂ → ℂ) {r : ℝ} (hr : 0 < r) :
    normSq (fun z ↦ ψ (r • z)) = (r ^ 2)⁻¹ * normSq ψ :=
  integral_comp_mul (fun z ↦ ‖ψ z‖ ^ 2) hr

/-- A circle of radius `r` with mass `m` is a unit circle with mass `m r³`. -/
theorem energy_comp_mul (h : ContDiff ℝ 1 ψ) {r : ℝ} (hr : 0 < r) (m : ℝ) :
    energy 1 (m * r ^ 3) (fun z ↦ ψ (r • z)) = energy (r ^ 2) m ψ := by
  have h1 := integral_comp_mul (fun z ↦ 1 / 2 * gradSq ψ z +
    m ^ 2 / 8 * (‖z‖ ^ 2 - r ^ 2) ^ 2 * ‖ψ z‖ ^ 2) hr
  have h2 : ∫ z, (1 / 2 * gradSq ψ z + m ^ 2 / 8 * (‖z‖ ^ 2 - r ^ 2) ^ 2 * ‖ψ z‖ ^ 2) =
      r ^ 2 * ∫ z, (1 / 2 * gradSq ψ (r • z) +
        m ^ 2 / 8 * (‖r • z‖ ^ 2 - r ^ 2) ^ 2 * ‖ψ (r • z)‖ ^ 2) := by
    rw [h1, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [energy, energy, h2, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [gradSq_comp_mul h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem energy_mono (h : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) (s : ℝ) {m m' : ℝ}
    (hm : 0 ≤ m) (hmm : m ≤ m') : energy s m ψ ≤ energy s m' ψ :=
  integral_mono (integrable_energy h hs _ _) (integrable_energy h hs _ _) fun z ↦ by
    simp only
    gcongr

theorem mul_energy_le (h : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) (s m : ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ 1) : t ^ 2 * energy s m ψ ≤ energy s (m * t) ψ := by
  rw [energy, energy, ← integral_const_mul]
  refine integral_mono ((integrable_energy h hs _ _).const_mul _) (integrable_energy h hs _ _)
    fun z ↦ ?_
  have h1 := gradSq_nonneg ψ z
  have h2 : t ^ 2 ≤ 1 := pow_le_one₀ ht0 ht
  simp only
  nlinarith

/-- **The energy on a circle with another radius** is bounded below by the level of the unit
circle. -/
theorem level_mul_le_energy (hψ : IsTrial ℓ ψ) {m a : ℝ} (hm : 0 ≤ m) (ha : |a| ≤ 1 / 2) :
    (1 - 2 * |a|) * level m ℓ * normSq ψ ≤ energy (1 + a) m ψ := by
  have ha' := abs_le.1 ha
  have hE := level_nonneg m ℓ
  have hN := normSq_nonneg ψ
  set r := √(1 + a) with hr
  have hr2 : r ^ 2 = 1 + a := Real.sq_sqrt (by linarith)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hcomp := hψ.comp_mul hr0.ne'
  rw [← hr2, ← energy_comp_mul hψ.contDiff hr0]
  have hNc := normSq_comp_mul ψ hr0
  have hL := level_mul_normSq_le hcomp m
  rw [hNc] at hL
  rcases le_or_gt 0 a with h0 | h0
  · have hr1 : 1 ≤ r := by nlinarith
    refine le_trans ?_ (hL.trans (energy_mono hcomp.contDiff hcomp.hasCompactSupport 1 hm
      (le_mul_of_one_le_right hm (one_le_pow₀ hr1))))
    rw [abs_of_nonneg h0, hr2]
    have h1 : 1 - 2 * a ≤ (1 + a)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by linarith)]; nlinarith
    calc _ ≤ (1 + a)⁻¹ * level m ℓ * normSq ψ := by gcongr
      _ = _ := by ring
  · have hr1 : r ≤ 1 := by nlinarith
    refine le_trans ?_ (mul_energy_le hcomp.contDiff hcomp.hasCompactSupport 1 m
      (by positivity : 0 ≤ r ^ 3) (pow_le_one₀ hr0.le hr1))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hL (sq_nonneg (r ^ 3)))
    have h1 : (r ^ 3) ^ 2 * (level m ℓ * ((r ^ 2)⁻¹ * normSq ψ)) =
        (r ^ 2) ^ 2 * (level m ℓ * normSq ψ) := by field_simp
    rw [h1, hr2, abs_of_neg h0, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith

/-- **The first moment**: a term linear in `|z|² - 1` shifts the radius, and changes the lower
bound of the energy only by a term of order `level m ℓ / m²`. -/
theorem level_mul_le_energy_sub (hψ : IsTrial ℓ ψ) {m c : ℝ} (hm : 0 < m)
    (hc : 8 * |c| ≤ m ^ 2) :
    ((1 - 8 * |c| / m ^ 2) * level m ℓ - 2 * c ^ 2 / m ^ 2) * normSq ψ ≤
      energy 1 m ψ - c * ∫ z, (‖z‖ ^ 2 - 1) * ‖ψ z‖ ^ 2 := by
  have h1 : |4 * c / m ^ 2| = 4 * |c| / m ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < m ^ 2)]; norm_num
  have h2 := level_mul_le_energy hψ hm.le (a := 4 * c / m ^ 2) (by
    rw [h1, div_le_iff₀ (by positivity)]; linarith)
  have h3 : energy 1 m ψ - c * ∫ z, (‖z‖ ^ 2 - 1) * ‖ψ z‖ ^ 2 =
      energy (1 + 4 * c / m ^ 2) m ψ - 2 * c ^ 2 / m ^ 2 * normSq ψ := by
    have hi := hψ.contDiff
    have hs := hψ.hasCompactSupport
    rw [energy, energy, normSq, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (integrable_energy hi hs _ _)
        ((integrable_mul_norm_sq hi hs (by fun_prop)).const_mul c),
      ← integral_sub (integrable_energy hi hs _ _) ((integrable_norm_sq hi hs).const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only
    field_simp
    ring
  rw [h3, sub_mul]
  refine sub_le_sub_right (le_trans (le_of_eq ?_) h2) _
  rw [h1]
  ring

end LGT.Orbifold.OneLink

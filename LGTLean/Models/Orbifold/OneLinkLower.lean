/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.OneLinkForm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# One `U(1)` orbifold link: the lower bound of the levels

For one link with gauge group `U(1)` the orbifold Hamiltonian is, in suitable units,
`H = -½ Δ + (m² / 8) (|z|² - 1)²` on functions of `z ∈ ℂ` (`OneLinkForm.lean`). Its quadratic form
with the circle of squared radius `s` instead of `1` is `energy s m ψ`, a trial function of angular
momentum `ℓ` (`IsTrial ℓ ψ`) is a compactly supported `C¹` function with `ψ(w z) = w^ℓ ψ(z)` for
`|w| = 1`, and `level m ℓ` is the infimum of `energy 1 m ψ / ‖ψ‖²` over these functions.

The main theorem, for `m > 0` with `4 ℓ² ≤ m²` and every trial function `ψ` of angular momentum
`ℓ`, is

  `((1 - 4 ℓ² / m²) level m 0 + ℓ² / 2 - ℓ⁴ / (2 m²)) ‖ψ‖² ≤ energy 1 m ψ`.

Since `level m 0 = O(m)`, the level of angular momentum `ℓ` lies above that of angular momentum zero
by at least `ℓ² / 2 - O(1 / m)`.

*Proof.* The function `|ψ|` has angular momentum zero and satisfies
`|∇ψ|² ≥ |∇|ψ||² + ℓ² |ψ|² / |z|²`. Moreover `1 / |z|² ≥ 1 - (|z|² - 1)`, and the second term,
linear in `|z|² - 1`, only shifts `s = 1` to `s = 1 + 2 ℓ² / m²`, which changes the level of angular
momentum zero by a controlled factor. Since `|ψ|` need not be differentiable, it is replaced by
`√(|ψ|² + η²) - η`, and `η → 0`.

## Main definitions

* `LGT.Orbifold.OneLink.modulus`: the function `√(|ψ|² + η²) - η`.

## Main results

* `LGT.Orbifold.OneLink.gradSq_modulus_le`: the diamagnetic inequality.
* `LGT.Orbifold.OneLink.lower_bound`: the lower bound displayed above.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace LGT.Orbifold.OneLink

variable {ℓ : ℤ} {ψ : ℂ → ℂ}

/-- The squared gradient in polar coordinates: `|z|² |∇ψ(z)|² = |Dψ(z)[z]|² + |Dψ(z)[i z]|²`, the
sum of the radial and of the angular part. -/
theorem norm_sq_mul_gradSq (ψ : ℂ → ℂ) (z : ℂ) :
    ‖z‖ ^ 2 * gradSq ψ z =
      ‖fderiv ℝ ψ z z‖ ^ 2 + ‖fderiv ℝ ψ z (Complex.I * z)‖ ^ 2 := by
  set A := fderiv ℝ ψ z
  have h1 : A z = z.re • A 1 + z.im • A Complex.I := by
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by
      simp [Complex.re_add_im]]
    rw [map_add, map_smul, map_smul]
  have h2 : A (Complex.I * z) = (-z.im) • A 1 + z.re • A Complex.I := by
    conv_lhs => rw [show Complex.I * z = (-z.im) • (1 : ℂ) + z.re • Complex.I by
      apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
  rw [h1, h2, gradSq]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

/-- The angular derivative of a function of angular momentum `ℓ` is `Dψ(z)[i z] = i ℓ ψ(z)`. -/
theorem fderiv_angular (hψ : IsTrial ℓ ψ) (z : ℂ) :
    fderiv ℝ ψ z (Complex.I * z) = ℓ * Complex.I * ψ z := by
  have hc : HasDerivAt (fun θ : ℝ ↦ Complex.exp (θ * Complex.I) * z) (Complex.I * z) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ ↦ (θ : ℂ) * Complex.I) Complex.I 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
    simpa using (h1.cexp).mul_const z
  have hd : HasFDerivAt ψ (fderiv ℝ ψ z) (Complex.exp ((0 : ℝ) * Complex.I) * z) := by
    simpa using (hψ.contDiff.differentiable one_ne_zero z).hasFDerivAt
  have h2 := hd.comp_hasDerivAt (0 : ℝ) hc
  have h3 : HasDerivAt (fun θ : ℝ ↦ Complex.exp (θ * (ℓ * Complex.I)) * ψ z)
      (ℓ * Complex.I * ψ z) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ ↦ (θ : ℂ) * (ℓ * Complex.I)) (ℓ * Complex.I) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (ℓ * Complex.I)
    simpa using (h1.cexp).mul_const (ψ z)
  refine h2.unique (h3.congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ ?_))
  simp only [Function.comp]
  rw [hψ.equivariant _ _ (Complex.norm_exp_ofReal_mul_I θ), ← Complex.exp_intCast_mul]
  congr 2
  ring

/-! ### The modulus -/

/-- The function `√(|ψ|² + η²) - η`, a `C¹` approximation of the modulus `|ψ|` for `η > 0`. -/
def modulus (η : ℝ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ := ((√(‖ψ z‖ ^ 2 + η ^ 2) - η : ℝ) : ℂ)

/-- For `η > 0` the function `f = √(|ψ|² + η²) - η` satisfies `|ψ|² - 2 η |ψ| ≤ f² ≤ |ψ|²`. -/
theorem modulus_bounds {η : ℝ} (hη : 0 < η) (ψ : ℂ → ℂ) (z : ℂ) :
    ‖modulus η ψ z‖ ^ 2 ≤ ‖ψ z‖ ^ 2 ∧
      ‖ψ z‖ ^ 2 - 2 * η * ‖ψ z‖ ≤ ‖modulus η ψ z‖ ^ 2 := by
  have h0 := norm_nonneg (ψ z)
  set s := √(‖ψ z‖ ^ 2 + η ^ 2) with hs
  have h1 : s ^ 2 = ‖ψ z‖ ^ 2 + η ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h2 : η ≤ s := by nlinarith
  have h3 : s ≤ ‖ψ z‖ + η := by nlinarith
  rw [modulus, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← hs]
  constructor <;> nlinarith

/-- The regularized modulus of a trial function of angular momentum `ℓ` is a trial function of
angular momentum zero. -/
theorem isTrial_modulus {η : ℝ} (hη : 0 < η) (hψ : IsTrial ℓ ψ) :
    IsTrial 0 (modulus η ψ) where
  contDiff := by
    have h1 : ContDiff ℝ 1 fun z ↦ ‖ψ z‖ ^ 2 + η ^ 2 :=
      (hψ.contDiff.norm_sq ℝ).add contDiff_const
    exact Complex.ofRealCLM.contDiff.comp
      ((h1.sqrt fun z ↦ by positivity).sub contDiff_const)
  hasCompactSupport := hψ.hasCompactSupport.mono fun z hz h' ↦ hz (by
    simp [modulus, h', Real.sqrt_sq hη.le])
  equivariant w z hw := by
    simp only [modulus]
    rw [hψ.equivariant w z hw, norm_mul, norm_zpow, hw, one_zpow, one_mul, zpow_zero, one_mul]

/-- **The diamagnetic inequality** for a function `ψ` of angular momentum `ℓ`: for `z ≠ 0` and
`f = √(|ψ|² + η²) - η`, `|∇f(z)|² + ℓ² |ψ(z)|² / |z|² ≤ |∇ψ(z)|²`. -/
theorem gradSq_modulus_le {η : ℝ} (hη : 0 < η) (hψ : IsTrial ℓ ψ) {z : ℂ} (hz : z ≠ 0) :
    gradSq (modulus η ψ) z + ℓ ^ 2 * ‖ψ z‖ ^ 2 / ‖z‖ ^ 2 ≤ gradSq ψ z := by
  have hz0 : 0 < ‖z‖ ^ 2 := by positivity
  have hm := isTrial_modulus hη hψ
  set s := √(‖ψ z‖ ^ 2 + η ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : ‖ψ z‖ ≤ s := Real.le_sqrt_of_sq_le (by nlinarith)
  -- the radial derivative of the modulus
  have hrad : ‖fderiv ℝ (modulus η ψ) z z‖ ≤ ‖fderiv ℝ ψ z z‖ := by
    have hd := (hψ.contDiff.differentiable one_ne_zero z).hasFDerivAt
    have h1 := ((hd.norm_sq).add_const (η ^ 2)).sqrt (by positivity)
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp z (h1.sub_const η)).fderiv
    have h3 : fderiv ℝ (modulus η ψ) z = _ := h2
    rw [h3]
    have h4 := abs_real_inner_le_norm (ψ z) (fderiv ℝ ψ z z)
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real,
      Real.norm_eq_abs, _root_.smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, ← hs]
    have h5 : 1 / (2 * s) * (2 * inner ℝ (ψ z) (fderiv ℝ ψ z z)) =
        inner ℝ (ψ z) (fderiv ℝ ψ z z) / s := by field_simp
    rw [h5, abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
    refine h4.trans ?_
    rw [mul_comm]
    gcongr
  have h1 := norm_sq_mul_gradSq (modulus η ψ) z
  have h2 := norm_sq_mul_gradSq ψ z
  have h3 : fderiv ℝ (modulus η ψ) z (Complex.I * z) = 0 := by
    simpa using fderiv_angular hm z
  have h4 : ‖fderiv ℝ ψ z (Complex.I * z)‖ ^ 2 = ℓ ^ 2 * ‖ψ z‖ ^ 2 := by
    rw [fderiv_angular hψ, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_pow,
      Complex.norm_intCast, sq_abs]
  rw [h3, norm_zero, zero_pow two_ne_zero, add_zero] at h1
  rw [h4] at h2
  have h5 : ‖fderiv ℝ (modulus η ψ) z z‖ ^ 2 ≤ ‖fderiv ℝ ψ z z‖ ^ 2 := by gcongr
  rw [← le_sub_iff_add_le', div_le_iff₀ hz0]
  nlinarith

/-! ### The lower bound -/

/-- For `m > 0` the energy of a function of angular momentum `ℓ` is at least
`(ℓ² / 2 - ℓ⁴ / (2 m²)) ‖ψ‖²` plus
the energy of its regularized modulus in the potential with the squared radius `1 + 2 ℓ² / m²`. -/
theorem energy_modulus_add_le {η : ℝ} (hη : 0 < η) (hψ : IsTrial ℓ ψ) {m : ℝ} (hm : 0 < m) :
    energy (1 + 2 * ℓ ^ 2 / m ^ 2) m (modulus η ψ) +
      ((ℓ : ℝ) ^ 2 / 2 - ℓ ^ 4 / (2 * m ^ 2)) * normSq ψ ≤ energy 1 m ψ := by
  have ht := isTrial_modulus hη hψ
  rw [energy, energy, normSq, ← integral_const_mul,
    ← integral_add (integrable_energy ht.contDiff ht.hasCompactSupport _ _)
      ((integrable_norm_sq hψ.contDiff hψ.hasCompactSupport).const_mul _)]
  refine integral_mono_ae ((integrable_energy ht.contDiff ht.hasCompactSupport _ _).add
    ((integrable_norm_sq hψ.contDiff hψ.hasCompactSupport).const_mul _))
    (integrable_energy hψ.contDiff hψ.hasCompactSupport _ _) ?_
  have hae : ∀ᵐ z : ℂ, z ≠ 0 := by
    simp [ae_iff]
  filter_upwards [hae] with z hz
  have h1 := gradSq_modulus_le hη hψ hz
  have h2 := (modulus_bounds hη ψ z).1
  have hz0 : 0 < ‖z‖ ^ 2 := by positivity
  have h3 : 2 - ‖z‖ ^ 2 ≤ 1 / ‖z‖ ^ 2 := by
    rw [le_div_iff₀ hz0]; nlinarith [sq_nonneg (‖z‖ ^ 2 - 1)]
  have h4 : (ℓ : ℝ) ^ 2 * ‖ψ z‖ ^ 2 * (2 - ‖z‖ ^ 2) ≤ ℓ ^ 2 * ‖ψ z‖ ^ 2 / ‖z‖ ^ 2 := by
    rw [div_eq_mul_one_div]
    gcongr
  have h5 : m ^ 2 / 8 * (‖z‖ ^ 2 - (1 + 2 * ℓ ^ 2 / m ^ 2)) ^ 2 * ‖modulus η ψ z‖ ^ 2 ≤
      m ^ 2 / 8 * (‖z‖ ^ 2 - (1 + 2 * ℓ ^ 2 / m ^ 2)) ^ 2 * ‖ψ z‖ ^ 2 := by gcongr
  have h6 : m ^ 2 / 8 * (‖z‖ ^ 2 - (1 + 2 * ℓ ^ 2 / m ^ 2)) ^ 2 * ‖ψ z‖ ^ 2 =
      m ^ 2 / 8 * (‖z‖ ^ 2 - 1) ^ 2 * ‖ψ z‖ ^ 2 -
        ℓ ^ 2 / 2 * (‖z‖ ^ 2 - 1) * ‖ψ z‖ ^ 2 + ℓ ^ 4 / (2 * m ^ 2) * ‖ψ z‖ ^ 2 := by
    field_simp
    ring
  linarith

/-- **The lower bound of the energy at angular momentum `ℓ`**: for `m > 0` and `4 ℓ² ≤ m²`,
`((1 - 4 ℓ² / m²) level m 0 + ℓ² / 2 - ℓ⁴ / (2 m²)) ‖ψ‖² ≤ energy 1 m ψ`. -/
theorem lower_bound {m : ℝ} (hm : 0 < m) (hℓ : 4 * (ℓ : ℝ) ^ 2 ≤ m ^ 2) (hψ : IsTrial ℓ ψ) :
    ((1 - 4 * ℓ ^ 2 / m ^ 2) * level m 0 + (ℓ ^ 2 / 2 - ℓ ^ 4 / (2 * m ^ 2))) * normSq ψ ≤
      energy 1 m ψ := by
  set a : ℝ := 2 * ℓ ^ 2 / m ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 / 2 := by rw [ha, div_le_iff₀ (by positivity)]; linarith
  set c := (1 - 2 * a) * level m 0 with hc
  have hc0 : 0 ≤ c := mul_nonneg (by linarith) (level_nonneg _ _)
  set I := ∫ z, ‖ψ z‖ with hI
  have hIi : Integrable fun z ↦ ‖ψ z‖ :=
    hψ.contDiff.continuous.norm.integrable_of_hasCompactSupport hψ.hasCompactSupport.norm
  have key : ∀ η : ℝ, 0 < η → c * (normSq ψ - 2 * η * I) +
      (ℓ ^ 2 / 2 - ℓ ^ 4 / (2 * m ^ 2)) * normSq ψ ≤ energy 1 m ψ := by
    intro η hη
    have ht := isTrial_modulus hη hψ
    refine le_trans (add_le_add ?_ le_rfl) (energy_modulus_add_le hη hψ hm)
    have h1 := level_mul_le_energy ht hm.le (a := a) (by rwa [abs_of_nonneg ha0])
    rw [abs_of_nonneg ha0] at h1
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc0) h1
    rw [normSq, normSq, hI, ← integral_const_mul,
      ← integral_sub (integrable_norm_sq hψ.contDiff hψ.hasCompactSupport) (hIi.const_mul _)]
    exact integral_mono ((integrable_norm_sq hψ.contDiff hψ.hasCompactSupport).sub
      (hIi.const_mul _)) (integrable_norm_sq ht.contDiff ht.hasCompactSupport)
      fun z ↦ (modulus_bounds hη ψ z).2
  have hlim : Tendsto (fun η : ℝ ↦ c * (normSq ψ - 2 * η * I) +
      (ℓ ^ 2 / 2 - ℓ ^ 4 / (2 * m ^ 2)) * normSq ψ) (𝓝[>] 0)
      (𝓝 (c * (normSq ψ - 2 * 0 * I) + (ℓ ^ 2 / 2 - ℓ ^ 4 / (2 * m ^ 2)) * normSq ψ)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h := le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun η hη ↦ key η hη)
  refine le_trans (le_of_eq ?_) h
  rw [hc, ha]
  ring

end LGT.Orbifold.OneLink

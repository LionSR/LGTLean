/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.State
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponential decay of correlations from a gap

Let `ω` be an invariant state of a one-parameter group `τ_t` with a gap `m > 0`
(`ManyBody.HasGap`), and let `A` and `B` be two commuting observables. If the commutator
`[A, τ_t(B)]` remains small for a long time, which a Lieb–Robinson bound gives for two distant
regions, then `ω(A B) - ω(A) ω(B)` is small:

`|ω(A B) - ω(A) ω(B)| ≤ ‖A‖ ‖B‖ e^{-m²/(4σ)} + (1/2π) ∫ e^{-σ t²} |ω([A, τ_t(B)])| / |t| dt`

for every `σ > 0` (`ManyBody.HasGap.norm_apply_mul_sub_le`), and with a bound of the commutator by
`4 ‖A‖ ‖B‖ N u |t| (2 q u |t|)^r / r!` and `v = 2 e q u`

`|ω(A B) - ω(A) ω(B)| ≤ ‖A‖ ‖B‖ (1 + N √r) e^{-r m²/(m² + 2 v²)}`

(`ManyBody.HasGap.norm_apply_mul_sub_le_exp`).

*The argument.* Let `a(t) = ω(A τ_t(B)) - ω(A) ω(B)` and `b(t) = ω(τ_t(B) A) - ω(A) ω(B)`. The
function `k_η(t) = (1/2π) e^{-σ t²}/(η - i t)`, `η > 0`, has a Fourier transform that is at most
`e^{-m²/(4σ)}/2` on `[m, ∞)`. By the gap `∫ k_η(t) a(t) dt` and `∫ k_η(t) b(-t) dt` are at most
`‖A‖ ‖B‖ e^{-m²/(4σ)}/2`. In the sum of the two integrals the function `a + b` appears with the
kernel `(1/2π) e^{-σ t²} η/(η² + t²)`, which gives `a(0) = b(0)` for `η → 0`, and the difference
`a - b` with the kernel `(i/2π) e^{-σ t²} t/(η² + t²)`.

That a gap and a Lieb–Robinson bound give exponential decay is known for quantum spin systems:
M. B. Hastings and T. Koma, arXiv:math-ph/0507008, and B. Nachtergaele and R. Sims,
arXiv:math-ph/0506030, whose use of a Gaussian filter is followed here. The formulation in terms of
the functions `t ↦ ω(A τ_t(B))`, with no Hamiltonian, so that it applies to an infinite system and
to unbounded terms, and the constants are the library's own. The rate is not optimal.

The statements mention no gauge theory; the file moves to QICLean with `ManyBody.LocalNet`.

## Main results

* `ManyBody.norm_le_of_forall_integral_le` — the bound for two functions of the time.
* `ManyBody.HasGap.norm_apply_mul_sub_le`, `ManyBody.HasGap.norm_apply_mul_sub_le_exp` — **the
  decay of correlations**.
-/

open Filter Topology MeasureTheory Set
open scoped Real

noncomputable section

namespace ManyBody

/-! ### The filter -/

section Filter

variable {σ : ℝ}

/-- The function `(1/2π) e^{-σ t²} / (η - i t)`. Its Fourier transform at `x` is
`∫_0^∞ e^{-η u} G(x + u) du`, `G` the normalized Gaussian of variance `2 σ`. -/
private def gapFilter (σ η t : ℝ) : ℂ :=
  ((2 * π)⁻¹ * Real.exp (-σ * t ^ 2) : ℝ) * ((η : ℂ) - t * Complex.I)⁻¹

private theorem filter_ne_zero {η : ℝ} (hη : 0 < η) (t : ℝ) : (η : ℂ) - t * Complex.I ≠ 0 :=
  fun h ↦ hη.ne' (by simpa using congrArg Complex.re h)

private theorem norm_filter_inv_le {η : ℝ} (hη : 0 < η) (t : ℝ) :
    ‖((η : ℂ) - t * Complex.I)⁻¹‖ ≤ η⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ hη ?_
  have h1 := Complex.abs_re_le_norm ((η : ℂ) - t * Complex.I)
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero] at h1
  exact (le_abs_self η).trans h1

private theorem integrable_gapFilter (hσ : 0 < σ) {η : ℝ} (hη : 0 < η) :
    Integrable (gapFilter σ η) := by
  refine ((integrable_exp_neg_mul_sq hσ).const_mul (2 * π)⁻¹).ofReal.mul_bdd (c := η⁻¹) ?_ ?_
  · exact (Continuous.inv₀ (by fun_prop) (filter_ne_zero hη)).aestronglyMeasurable
  · exact ae_of_all _ (norm_filter_inv_le hη)

/-- The Fourier transform of the filter is small on the positive half axis. -/
private theorem norm_integral_gapFilter_le (hσ : 0 < σ) {η : ℝ} (hη : 0 < η) {x : ℝ}
    (hx : 0 ≤ x) : ‖∫ t, gapFilter σ η t * Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)‖ ≤
      Real.exp (-(x ^ 2 / (4 * σ))) / 2 := by
  have hb : 0 < (σ : ℂ).re := by simpa using hσ
  set G : ℝ → ℝ → ℂ := fun t u ↦ (((2 * π)⁻¹ * Real.exp (-σ * t ^ 2) : ℝ) : ℂ) *
    Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) * Complex.exp (-((η : ℂ) - t * Complex.I) * u)
    with hG
  -- the integral over `u`
  have h1 : ∀ t, gapFilter σ η t * Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) =
      ∫ u in Ioi (0 : ℝ), G t u := fun t ↦ by
    rw [hG]
    simp only
    rw [integral_const_mul, integral_exp_mul_complex_Ioi (by simpa using hη), gapFilter]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]
    ring
  have h2 : Integrable (Function.uncurry G) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have h3 : Integrable (fun p : ℝ × ℝ ↦ (2 * π)⁻¹ * Real.exp (-σ * p.1 ^ 2) *
        Real.exp (-η * p.2)) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
      ((integrable_exp_neg_mul_sq hσ).const_mul (2 * π)⁻¹).mul_prod
        (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hη) 0)
    refine h3.mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun p ↦ le_of_eq ?_)
    · rw [hG]
      simp only [Function.uncurry_def]
      fun_prop
    · rw [hG, Function.uncurry_def]
      simp only
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_exp,
        mul_one, Real.norm_of_nonneg (by positivity)]
      simp
  -- the integral over `t`
  have h4 : ∀ u : ℝ, ∫ t, G t u = Complex.exp (-(η : ℂ) * u) * (2 * π : ℂ)⁻¹ *
      ((π / σ : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-(((x + u : ℝ) : ℂ)) ^ 2 / (4 * σ))) := fun u ↦ by
    rw [← fourierIntegral_gaussian hb, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    rw [hG]
    simp only
    push_cast
    rw [show -((η : ℂ) - t * Complex.I) * u = -η * u + t * u * Complex.I by ring, Complex.exp_add,
      show Complex.I * ((x : ℂ) + u) * t = t * x * Complex.I + t * u * Complex.I by ring,
      Complex.exp_add]
    ring
  have h5 : ∀ u ∈ Ioi (0 : ℝ), ‖∫ t, G t u‖ ≤ (2 * π)⁻¹ * √(π / σ) *
      Real.exp (-(x ^ 2 / (4 * σ))) * Real.exp (-(1 / (4 * σ)) * u ^ 2) := fun u hu ↦ by
    have hu : 0 < u := hu
    have h6 : (π / σ : ℂ) ^ (1 / 2 : ℂ) = (√(π / σ) : ℝ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      push_cast
      rfl
    rw [h4, h6, norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_inv]
    have h7 : ‖(2 * π : ℂ)‖ = 2 * π := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have h8 : (-(((x + u : ℝ) : ℂ)) ^ 2 / (4 * σ)).re = -(x + u) ^ 2 / (4 * σ) := by
      rw [show (-(((x + u : ℝ) : ℂ)) ^ 2 / (4 * σ)) = ((-(x + u) ^ 2 / (4 * σ) : ℝ) : ℂ) by
        push_cast; ring, Complex.ofReal_re]
    have h9 : (-(η : ℂ) * u).re = -(η * u) := by simp
    rw [h7, h8, h9, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
    calc _ = (2 * π)⁻¹ * √(π / σ) * (Real.exp (-(η * u)) * Real.exp (-(x + u) ^ 2 / (4 * σ))) := by
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h10 : -(x + u) ^ 2 / (4 * σ) = -(x ^ 2 / (4 * σ)) + -(1 / (4 * σ)) * u ^ 2 -
              2 * x * u / (4 * σ) := by ring
          have h11 : 0 ≤ 2 * x * u / (4 * σ) := by positivity
          have h12 : 0 ≤ η * u := by positivity
          linarith
  have h6 : (0 : ℝ) < 1 / (4 * σ) := by positivity
  simp only [h1]
  rw [integral_integral_swap h2]
  refine (norm_integral_le_of_norm_le ((integrable_exp_neg_mul_sq h6).const_mul _).restrict
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ h5))).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_gaussian_Ioi]
  have h7 : √(π / σ) * √(π / (1 / (4 * σ))) = 2 * π := by
    rw [← Real.sqrt_mul (by positivity), show π / σ * (π / (1 / (4 * σ))) = (2 * π) ^ 2 by
      field_simp; ring, Real.sqrt_sq (by positivity)]
  have h8 : (2 * π)⁻¹ * (2 * π) = 1 := inv_mul_cancel₀ (by positivity)
  linear_combination ((2 * π)⁻¹ * Real.exp (-(x ^ 2 / (4 * σ))) / 2) * h7 +
    (Real.exp (-(x ^ 2 / (4 * σ))) / 2) * h8

/-- For small `η` the function `η / (η² + t²)` picks out the value at zero. -/
private theorem tendsto_integral_poisson {F : ℝ → ℂ} (hF : Continuous F) {C : ℝ}
    (hC : ∀ t, ‖F t‖ ≤ C) :
    Tendsto (fun η : ℝ ↦ ∫ t, F t * ((η / (η ^ 2 + t ^ 2) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (π * F 0)) := by
  have h1 : ∀ η ∈ Ioi (0 : ℝ), ∫ u : ℝ, F (η * u) * (((1 + u ^ 2)⁻¹ : ℝ) : ℂ) =
      ∫ t, F t * ((η / (η ^ 2 + t ^ 2) : ℝ) : ℂ) := fun η hη ↦ by
    have hη : 0 < η := hη
    have h2 := Measure.integral_comp_mul_left
      (fun t ↦ F t * (((1 + (t / η) ^ 2)⁻¹ : ℝ) : ℂ)) η
    simp only [mul_div_cancel_left₀ _ hη.ne'] at h2
    rw [h2, ← integral_smul, abs_of_pos (inv_pos.2 hη)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    change (η⁻¹ : ℝ) • (F t * _) = _
    rw [Complex.real_smul, mul_left_comm, ← Complex.ofReal_mul]
    congr 2
    field_simp
  have h3 : ∫ u : ℝ, F 0 * (((1 + u ^ 2)⁻¹ : ℝ) : ℂ) = π * F 0 := by
    rw [integral_const_mul, integral_complex_ofReal, integral_univ_inv_one_add_sq, mul_comm]
  rw [← h3]
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall h1) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun u : ℝ ↦ C * (1 + u ^ 2)⁻¹)
    (Eventually.of_forall fun η ↦ ?_) (Eventually.of_forall fun η ↦ ae_of_all _ fun u ↦ ?_)
      (integrable_inv_one_add_sq.const_mul C) (ae_of_all _ fun u ↦ ?_)
  · exact ((by fun_prop : Continuous fun u ↦ F (η * u)).mul (Complex.continuous_ofReal.comp
      ((by fun_prop : Continuous fun u : ℝ ↦ 1 + u ^ 2).inv₀
        fun u ↦ by positivity))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
  · refine Tendsto.mul_const _ ?_
    have h4 : Tendsto (fun η : ℝ ↦ F (η * u)) (𝓝 0) (𝓝 (F (0 * u))) :=
      (by fun_prop : Continuous fun η : ℝ ↦ F (η * u)).tendsto 0
    rw [zero_mul] at h4
    exact h4.mono_left nhdsWithin_le_nhds

/-- **The bound of two correlation functions at time zero.** Let `a` and `b` be bounded continuous
functions with `a(0) = b(0) = c`, let `∫ f(t) a(t) dt` and `∫ f(t) b(-t) dt` be at most `ε K` for
every integrable `f` with `|∫ f(t) e^{i t x} dt| ≤ ε` for `x ≥ m`, and let
`|a(t) - b(t)| ≤ |t| w(t)`. Then `|c| ≤ K e^{-m²/(4σ)} + (1/2π) ∫ e^{-σ t²} w(t) dt` for every
`σ > 0`. -/
theorem norm_le_of_forall_integral_le {a b : ℝ → ℂ} {c : ℂ} {m K C : ℝ} (hm : 0 ≤ m) (hσ : 0 < σ)
    (ha : Continuous a) (hb : Continuous b) (ha0 : a 0 = c) (hb0 : b 0 = c)
    (haC : ∀ t, ‖a t‖ ≤ C) (hbC : ∀ t, ‖b t‖ ≤ C)
    (h1 : ∀ (f : ℝ → ℂ) (ε : ℝ), Integrable f →
      (∀ x : ℝ, m ≤ x → ‖∫ t, f t * Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)‖ ≤ ε) →
        ‖∫ t, f t * a t‖ ≤ ε * K)
    (h2 : ∀ (f : ℝ → ℂ) (ε : ℝ), Integrable f →
      (∀ x : ℝ, m ≤ x → ‖∫ t, f t * Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)‖ ≤ ε) →
        ‖∫ t, f t * b (-t)‖ ≤ ε * K)
    {w : ℝ → ℝ} (hw : ∀ t, ‖a t - b t‖ ≤ |t| * w t) (hw0 : ∀ t, 0 ≤ w t)
    (hwi : Integrable fun t ↦ Real.exp (-σ * t ^ 2) * w t) :
    ‖c‖ ≤ Real.exp (-(m ^ 2 / (4 * σ))) * K + (2 * π)⁻¹ * ∫ t, Real.exp (-σ * t ^ 2) * w t := by
  set F : ℝ → ℂ := fun t ↦ (((2 * π)⁻¹ * Real.exp (-σ * t ^ 2) : ℝ) : ℂ) * (a t + b t) with hF
  have hFc : Continuous F := by fun_prop
  have hC : 0 ≤ C := (norm_nonneg _).trans (haC 0)
  have hFC : ∀ t, ‖F t‖ ≤ (2 * π)⁻¹ * (C + C) := fun t ↦ by
    rw [hF, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : Real.exp (-σ * t ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans
      ((norm_add_le _ _).trans (add_le_add (haC t) (hbC t)))
  have h3 := (tendsto_integral_poisson hFc hFC).norm
  have h4 : π * F 0 = c := by
    rw [hF]
    simp only [ha0, hb0]
    push_cast
    rw [zero_pow two_ne_zero, mul_zero, Complex.exp_zero]
    field_simp
    ring
  rw [h4] at h3
  refine le_of_tendsto h3 (eventually_nhdsWithin_of_forall fun η hη ↦ ?_)
  have hη : 0 < η := hη
  have hf := integrable_gapFilter hσ hη
  -- the bound by the gap
  have h5 : ∀ x : ℝ, m ≤ x →
      ‖∫ t, gapFilter σ η t * Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)‖ ≤
        Real.exp (-(m ^ 2 / (4 * σ))) / 2 := fun x hx ↦ by
    refine (norm_integral_gapFilter_le hσ hη (hm.trans hx)).trans ?_
    have h6 : m ^ 2 / (4 * σ) ≤ x ^ 2 / (4 * σ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hm hx 2) (by positivity)
    have h7 := Real.exp_le_exp.2 (neg_le_neg h6)
    linarith
  have h6 := h1 _ _ hf h5
  have h7 := h2 _ _ hf h5
  -- the sum of the two integrals
  have hia : Integrable fun t ↦ gapFilter σ η t * a t :=
    hf.mul_bdd ha.aestronglyMeasurable (ae_of_all _ haC)
  have hib : Integrable fun t ↦ gapFilter σ η (-t) * b t :=
    hf.comp_neg.mul_bdd hb.aestronglyMeasurable (ae_of_all _ hbC)
  have h8 : ∫ t, gapFilter σ η t * b (-t) = ∫ t, gapFilter σ η (-t) * b t := by
    rw [← integral_neg_eq_self]
    simp only [neg_neg]
  have h9 : ∀ t, F t * ((η / (η ^ 2 + t ^ 2) : ℝ) : ℂ) =
      gapFilter σ η t * a t + gapFilter σ η (-t) * b t -
        (((2 * π)⁻¹ * Real.exp (-σ * t ^ 2) : ℝ) : ℂ) * ((t / (η ^ 2 + t ^ 2) : ℝ) : ℂ) *
          Complex.I * (a t - b t) := fun t ↦ by
    have h10 := filter_ne_zero hη t
    have h11 := filter_ne_zero hη (-t)
    have h12 : ((η : ℂ) - t * Complex.I) * (η - (-t : ℝ) * Complex.I) = η ^ 2 + t ^ 2 := by
      push_cast
      linear_combination (-(t : ℂ) ^ 2) * Complex.I_sq
    have h13 : ((η : ℂ) ^ 2 + t ^ 2) ≠ 0 := h12 ▸ mul_ne_zero h10 h11
    have h14 : ((η : ℂ) - t * Complex.I)⁻¹ = (η + t * Complex.I) / (η ^ 2 + t ^ 2) := by
      rw [← h12, eq_div_iff (mul_ne_zero h10 h11), inv_mul_cancel_left₀ h10]
      push_cast
      ring
    have h15 : ((η : ℂ) - (-t : ℝ) * Complex.I)⁻¹ = (η - t * Complex.I) / (η ^ 2 + t ^ 2) := by
      rw [← h12, eq_div_iff (mul_ne_zero h10 h11), mul_comm (_ - _) (_ - _),
        inv_mul_cancel_left₀ h11]
    rw [hF, gapFilter, gapFilter, h14, h15, neg_sq]
    push_cast
    ring
  have h10 : ∀ t, ‖(((2 * π)⁻¹ * Real.exp (-σ * t ^ 2) : ℝ) : ℂ) *
      ((t / (η ^ 2 + t ^ 2) : ℝ) : ℂ) * Complex.I * (a t - b t)‖ ≤
        (2 * π)⁻¹ * (Real.exp (-σ * t ^ 2) * w t) := fun t ↦ by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < η ^ 2 + t ^ 2), mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
      (by positivity)
    calc |t| / (η ^ 2 + t ^ 2) * ‖a t - b t‖ ≤ |t| / (η ^ 2 + t ^ 2) * (|t| * w t) :=
          mul_le_mul_of_nonneg_left (hw t) (by positivity)
      _ = t ^ 2 / (η ^ 2 + t ^ 2) * w t := by rw [← sq_abs t]; ring
      _ ≤ 1 * w t := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).2 (le_add_of_nonneg_left (sq_nonneg η))) (hw0 t)
      _ = w t := one_mul _
  have hi : Integrable fun t ↦ (((2 * π)⁻¹ * Real.exp (-σ * t ^ 2) : ℝ) : ℂ) *
      ((t / (η ^ 2 + t ^ 2) : ℝ) : ℂ) * Complex.I * (a t - b t) := by
    refine (hwi.const_mul (2 * π)⁻¹).mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ h10)
    have h11 : Continuous fun t : ℝ ↦ t / (η ^ 2 + t ^ 2) :=
      Continuous.div continuous_id (continuous_const.add (continuous_pow 2)) fun t ↦
        (add_pos_of_pos_of_nonneg (pow_pos hη 2) (sq_nonneg t)).ne'
    have h12 : Continuous fun t : ℝ ↦ ((t / (η ^ 2 + t ^ 2) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp h11
    fun_prop
  have h11 := norm_integral_le_of_norm_le (hwi.const_mul (2 * π)⁻¹) (ae_of_all _ h10)
  rw [integral_const_mul] at h11
  simp only [h9]
  have hiab : Integrable fun t ↦ gapFilter σ η t * a t + gapFilter σ η (-t) * b t := hia.add hib
  rw [integral_sub hiab hi, integral_add hia hib, ← h8]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) h11)
  linarith

end Filter

/-! ### States with a gap -/

section Gap

variable {𝒬 : Type*} [NormedRing 𝒬] [NormedAlgebra ℂ 𝒬] {τ : ℝ → 𝒬 → 𝒬} {ω : 𝒬 →L[ℂ] ℂ} {m : ℝ}

/-- **The decay of correlations from a gap.** Let `ω`, of norm at most one, have the gap `m` for the
isometries `τ_t`, let `A` and `B` commute, and let `|ω([A, τ_t(B)])| ≤ |t| w(t)`. For every `σ > 0`

`|ω(A B) - ω(A) ω(B)| ≤ ‖A‖ ‖B‖ e^{-m²/(4σ)} + (1/2π) ∫ e^{-σ t²} w(t) dt`.

The hypothesis `hinv` is the invariance of the state, `ω(τ_{-t}(τ_t(B) A)) = ω(τ_t(B) A)`. -/
theorem HasGap.norm_apply_mul_sub_le (h : HasGap τ ω m) (hm : 0 ≤ m) (hω : ‖ω‖ ≤ 1) {A B : 𝒬}
    (h0 : τ 0 B = B) (hτ : ∀ t, ‖τ t B‖ ≤ ‖B‖) (hinv : ∀ t, ω (τ t B * A) = ω (B * τ (-t) A))
    (hc : Continuous fun t ↦ ω (A * τ t B)) (hc' : Continuous fun t ↦ ω (B * τ t A))
    (hAB : A * B = B * A) {σ : ℝ} (hσ : 0 < σ) {w : ℝ → ℝ}
    (hw : ∀ t, ‖ω (A * τ t B - τ t B * A)‖ ≤ |t| * w t) (hw0 : ∀ t, 0 ≤ w t)
    (hwi : Integrable fun t ↦ Real.exp (-σ * t ^ 2) * w t) :
    ‖ω (A * B) - ω A * ω B‖ ≤ Real.exp (-(m ^ 2 / (4 * σ))) * (‖A‖ * ‖B‖) +
      (2 * π)⁻¹ * ∫ t, Real.exp (-σ * t ^ 2) * w t := by
  have h1 : ∀ C : 𝒬, ‖ω C‖ ≤ ‖C‖ := fun C ↦
    (ω.le_opNorm C).trans (mul_le_of_le_one_left (norm_nonneg C) hω)
  have h2 : ∀ C : 𝒬, ‖C‖ ≤ ‖A‖ * ‖B‖ → ‖ω C - ω A * ω B‖ ≤ ‖A‖ * ‖B‖ + ‖A‖ * ‖B‖ := fun C hC ↦
    (norm_sub_le _ _).trans (add_le_add ((h1 C).trans hC) (by
      rw [norm_mul]
      exact mul_le_mul (h1 A) (h1 B) (norm_nonneg _) (norm_nonneg _)))
  refine norm_le_of_forall_integral_le (a := fun t ↦ ω (A * τ t B) - ω A * ω B)
    (b := fun t ↦ ω (τ t B * A) - ω A * ω B) (C := ‖A‖ * ‖B‖ + ‖A‖ * ‖B‖) hm hσ
    (hc.sub continuous_const) ?_ (by rw [h0]) (by rw [h0, hAB]) (fun t ↦ h2 _ ?_) (fun t ↦ h2 _ ?_)
    (fun f ε hf hf0 ↦ h A B f ε hf hf0) (fun f ε hf hf0 ↦ ?_) (fun t ↦ ?_) hw0 hwi
  · simp only [hinv]
    exact (hc'.comp continuous_neg).sub continuous_const
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hτ t) (norm_nonneg A))
  · rw [mul_comm ‖A‖]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hτ t) (norm_nonneg A))
  · have h3 := h B A f ε hf hf0
    simp only [hinv, neg_neg]
    rwa [mul_comm ‖A‖, mul_comm (ω A)]
  · rw [sub_sub_sub_cancel_right, ← map_sub]
    exact hw t

/-- **Exponential decay of correlations from a gap and a Lieb–Robinson bound.** Let `ω`, of norm at
most one, have the gap `m > 0` for the isometries `τ_t`, let `A` and `B` commute, and let

`|ω([A, τ_t(B)])| ≤ 4 ‖A‖ ‖B‖ N (u |t|) (2 q u |t|)^r / r!`

with `r ≥ 1`, `q ≥ 1`. Then, with the velocity `v = 2 e q u`,

`|ω(A B) - ω(A) ω(B)| ≤ ‖A‖ ‖B‖ (1 + N √r) e^{-r m² / (m² + 2 v²)}`.

The rate is not optimal; for `m` much smaller than `v` it is `m²/(2 v²)`. -/
theorem HasGap.norm_apply_mul_sub_le_exp (h : HasGap τ ω m) (hm : 0 < m) (hω : ‖ω‖ ≤ 1) {A B : 𝒬}
    (h0 : τ 0 B = B) (hτ : ∀ t, ‖τ t B‖ ≤ ‖B‖) (hinv : ∀ t, ω (τ t B * A) = ω (B * τ (-t) A))
    (hc : Continuous fun t ↦ ω (A * τ t B)) (hc' : Continuous fun t ↦ ω (B * τ t A))
    (hAB : A * B = B * A) {N u q : ℝ} (hN : 0 ≤ N) (hu : 0 ≤ u) (hq : 1 ≤ q) {r : ℕ} (hr : 0 < r)
    (hLR : ∀ t, ‖ω (A * τ t B - τ t B * A)‖ ≤
      4 * ‖A‖ * ‖B‖ * (N * (u * |t|)) * ((2 * q * (u * |t|)) ^ r / r.factorial)) :
    ‖ω (A * B) - ω A * ω B‖ ≤ ‖A‖ * ‖B‖ * (1 + N * √r) *
      Real.exp (-(r * (m ^ 2 / (m ^ 2 + 2 * (2 * Real.exp 1 * q * u) ^ 2)))) := by
  set v := 2 * Real.exp 1 * q * u with hv
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hD : 0 < m ^ 2 + 2 * v ^ 2 := by positivity
  set σ := (m ^ 2 + 2 * v ^ 2) / (4 * r) with hσ
  have hσ0 : 0 < σ := by positivity
  set W := 4 * ‖A‖ * ‖B‖ * (N * u) * (Real.exp (-r) * Real.exp (v ^ 2 / (2 * σ))) with hW
  have hW0 : 0 ≤ W := by positivity
  have h1 : ∀ t : ℝ, ‖ω (A * τ t B - τ t B * A)‖ ≤
      |t| * (W * Real.exp (σ / 2 * t ^ 2)) := fun t ↦ by
    refine (hLR t).trans ?_
    have h2 : (2 * q * (u * |t|)) ^ r / r.factorial ≤ Real.exp (-r) * Real.exp (v * |t|) := by
      have h3 := Real.pow_div_factorial_le_exp (v * |t|) (by positivity) r
      rw [hv, show 2 * Real.exp 1 * q * u * |t| = Real.exp 1 * (2 * q * (u * |t|)) by ring, mul_pow,
        ← Real.exp_natCast_mul, mul_one, mul_div_assoc] at h3
      rw [Real.exp_neg, hv, show 2 * Real.exp 1 * q * u * |t| = Real.exp 1 * (2 * q * (u * |t|)) by
        ring, ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos _)]
      exact h3
    have h3 : v * |t| ≤ v ^ 2 / (2 * σ) + σ / 2 * t ^ 2 := by
      have h4 : v ^ 2 / (2 * σ) + σ / 2 * t ^ 2 - v * |t| = (v - σ * |t|) ^ 2 / (2 * σ) := by
        rw [← sq_abs t]
        field_simp
        ring
      have h5 : 0 ≤ (v - σ * |t|) ^ 2 / (2 * σ) := by positivity
      linarith
    calc _ ≤ 4 * ‖A‖ * ‖B‖ * (N * (u * |t|)) *
          (Real.exp (-r) * (Real.exp (v ^ 2 / (2 * σ)) * Real.exp (σ / 2 * t ^ 2))) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
          rw [← Real.exp_add (v ^ 2 / (2 * σ))]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) (Real.exp_nonneg _)
      _ = _ := by ring
  have h2 : ∀ t : ℝ, Real.exp (-σ * t ^ 2) * (W * Real.exp (σ / 2 * t ^ 2)) =
      W * Real.exp (-(σ / 2) * t ^ 2) := fun t ↦ by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have h3 := h.norm_apply_mul_sub_le hm.le hω h0 hτ hinv hc hc' hAB hσ0 h1 (fun t ↦ by positivity)
    (by simp only [h2]; exact (integrable_exp_neg_mul_sq (half_pos hσ0)).const_mul W)
  simp only [h2] at h3
  rw [integral_const_mul, integral_gaussian] at h3
  refine h3.trans ?_
  -- the exponents
  have h4 : m ^ 2 / (4 * σ) = r * (m ^ 2 / (m ^ 2 + 2 * v ^ 2)) := by
    rw [hσ]
    field_simp
  have h5 : Real.exp (-r) * Real.exp (v ^ 2 / (2 * σ)) =
      Real.exp (-(r * (m ^ 2 / (m ^ 2 + 2 * v ^ 2)))) := by
    rw [← Real.exp_add, hσ]
    congr 1
    field_simp
    ring
  -- the constant
  have h6 : (2 * π)⁻¹ * (4 * u) * √(π / (σ / 2)) ≤ √r := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), show π / (σ / 2) = 8 * π * r / (m ^ 2 + 2 * v ^ 2) by
      rw [hσ]; field_simp; ring, mul_div_assoc', div_le_iff₀ hD]
    have h7 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h8 : 4 * u ≤ v := by
      rw [hv]
      calc 4 * u = 2 * 2 * 1 * u := by ring
        _ ≤ _ := by gcongr
    have h9 : 16 * u ^ 2 ≤ v ^ 2 := by nlinarith
    have h10 : ((2 * π)⁻¹ * (4 * u)) ^ 2 * (8 * π * r) = r * (32 * u ^ 2 / π) := by
      field_simp
      ring
    rw [h10]
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ Real.pi_pos).2 ?_) hr'.le
    nlinarith [Real.two_le_pi, sq_nonneg m, sq_nonneg v]
  rw [h4, hW, h5]
  have h7 : (0 : ℝ) ≤ ‖A‖ * ‖B‖ * N * Real.exp (-(r * (m ^ 2 / (m ^ 2 + 2 * v ^ 2)))) := by
    positivity
  have h8 := mul_le_mul_of_nonneg_left h6 h7
  linarith

end Gap

end ManyBody

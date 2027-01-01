/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FilterTail

/-!
# One-sided frequencies and the Poisson kernel

Let `f` be an integrable filter and `F`, `F₀` bounded continuous functions of the time. Let the
filtered function `f F` have no frequencies in one half line, and `f F₀` none in the other. Then
the value `F(0)` is controlled by the sum `F + F₀`:

`2π |f(0) F(0)| ≤ ∫ |f(t)| ψ(t) dt` if `|F(t) + F₀(t)| ≤ |t| ψ(t)`

(`SpectralFilter.norm_mul_le_of_one_sided`).

*Proof.* The first condition gives `∫ f F / (ε + it) dt = 0`, the second `∫ f F₀ / (ε - it) dt = 0`,
for every `ε > 0`, since `1/(ε ± it) = ∫_0^∞ e^{-(ε ± it) r} dr`. So
`∫ f F · 2ε/(ε² + t²) dt = ∫ f (F + F₀)/(ε - it) dt`. For `ε → 0` the left side tends to
`2π f(0) F(0)`, and the right side is at most `∫ |f| |F + F₀|/|t| dt`.

For a correlation function of a system with a gap this replaces the smooth step function of the
energy in the proof of clustering, whose Fourier transform is singular at `t = 0`. No spectral
theorem for the unbounded Hamiltonian is needed.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter MeasureTheory Topology

noncomputable section

namespace SpectralFilter

variable {f : ℝ → ℝ} {F F₀ : ℝ → ℂ} {M : ℝ}

theorem integrable_mul_bounded (hf : Integrable f) (hF : Continuous F) (hM : ∀ t, ‖F t‖ ≤ M) :
    Integrable fun t ↦ (f t : ℂ) * F t :=
  hf.ofReal.mul_bdd (c := M) hF.aestronglyMeasurable (.of_forall hM)

theorem add_mul_I_ne_zero {ε : ℝ} (hε : 0 < ε) (x : ℝ) : (ε : ℂ) + x * Complex.I ≠ 0 := fun h ↦ by
  have h1 := congrArg Complex.re h
  exact hε.ne' (by simpa using h1)

theorem abs_le_norm_add_mul_I (ε x : ℝ) : |x| ≤ ‖(ε : ℂ) + x * Complex.I‖ := by
  have h1 := Complex.abs_im_le_norm ((ε : ℂ) + x * Complex.I)
  simpa using h1

theorem le_norm_add_mul_I (ε x : ℝ) : ε ≤ ‖(ε : ℂ) + x * Complex.I‖ := by
  have h1 := (le_abs_self _).trans (Complex.abs_re_le_norm ((ε : ℂ) + x * Complex.I))
  simpa using h1

theorem integrable_div (hf : Integrable f) (hF : Continuous F) (hM : ∀ t, ‖F t‖ ≤ M) {ε : ℝ}
    (hε : 0 < ε) (c : ℝ) :
    Integrable fun t : ℝ ↦ (f t : ℂ) * F t / ((ε : ℂ) + (c * t : ℝ) * Complex.I) := by
  have h1 : Continuous fun t : ℝ ↦ ((ε : ℂ) + (c * t : ℝ) * Complex.I)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun t ↦ add_mul_I_ne_zero hε _
  refine ((integrable_mul_bounded hf hF hM).mul_bdd (c := ε⁻¹) h1.aestronglyMeasurable
    (.of_forall fun t ↦ ?_)).congr (.of_forall fun t ↦ (div_eq_mul_inv _ _).symm)
  rw [norm_inv]
  exact inv_anti₀ hε (le_norm_add_mul_I _ _)

/-- **A function without frequencies in a half line** has the integral zero against
`1/(ε + i c t)`. -/
theorem integral_div_eq_zero (hf : Integrable f) (hF : Continuous F) (hM : ∀ t, ‖F t‖ ≤ M)
    {c : ℝ} (h : ∀ r : ℝ, 0 ≤ r → ∫ t, (f t : ℂ) * F t * Complex.exp (-((c * t * r : ℝ) : ℂ) *
      Complex.I) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∫ t, (f t : ℂ) * F t / ((ε : ℂ) + (c * t : ℝ) * Complex.I) = 0 := by
  have h1 : ∀ t : ℝ, (f t : ℂ) * F t / ((ε : ℂ) + (c * t : ℝ) * Complex.I) =
      ∫ r in Set.Ioi (0 : ℝ), (f t : ℂ) * F t *
        Complex.exp (-((ε : ℂ) + (c * t : ℝ) * Complex.I) * r) := fun t ↦ by
    rw [integral_const_mul, integral_exp_mul_complex_Ioi (by simpa using hε)]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
    rw [mul_one_div]
  have hint : Integrable (Function.uncurry fun (t r : ℝ) ↦ (f t : ℂ) * F t *
      Complex.exp (-((ε : ℂ) + (c * t : ℝ) * Complex.I) * r))
        (volume.prod (volume.restrict (Set.Ioi 0))) := by
    have h2 : Integrable (fun r : ℝ ↦ Real.exp (-ε * r)) (volume.restrict (Set.Ioi 0)) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.2 hε) 0
    refine ((integrable_mul_bounded hf hF hM).mul_prod h2.ofReal ).norm.mono' ?_
      (.of_forall fun z ↦ ?_)
    · refine ((integrable_mul_bounded hf hF hM).aestronglyMeasurable.comp_fst).mul ?_
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · simp only [Function.uncurry, norm_mul]
      refine le_of_eq (congrArg (‖(f z.1 : ℂ)‖ * ‖F z.1‖ * ·) ?_)
      refine Eq.trans ?_ (RCLike.norm_ofReal (K := ℂ) _).symm
      rw [Complex.norm_exp, abs_of_pos (Real.exp_pos _)]
      simp
  simp only [h1]
  rw [integral_integral_swap hint]
  refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
  have h3 : ∀ t : ℝ, (f t : ℂ) * F t * Complex.exp (-((ε : ℂ) + (c * t : ℝ) * Complex.I) * r) =
      Complex.exp (-(ε * r)) * ((f t : ℂ) * F t * Complex.exp (-((c * t * r : ℝ) : ℂ) *
        Complex.I)) := fun t ↦ by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp only [h3]
  rw [integral_const_mul, h r (le_of_lt hr), mul_zero]

/-- **The Poisson kernel** `2ε/(ε² + t²)` tends to `2π δ(t)`. -/
theorem tendsto_poisson {g : ℝ → ℂ} (hg : Continuous g) (hM : ∀ t, ‖g t‖ ≤ M) :
    Tendsto (fun ε : ℝ ↦ ∫ t : ℝ, g t * (2 * ε / (ε ^ 2 + t ^ 2) : ℝ)) (𝓝[>] 0)
      (𝓝 (2 * Real.pi * g 0)) := by
  have h1 : ∀ ε : ℝ, 0 < ε → ∫ t : ℝ, g t * (2 * ε / (ε ^ 2 + t ^ 2) : ℝ) =
      ∫ x : ℝ, g (ε * x) * (2 * (1 + x ^ 2)⁻¹ : ℝ) := fun ε hε ↦ by
    have h2 := Measure.integral_comp_mul_left (fun t ↦ g t * (2 * ε / (ε ^ 2 + t ^ 2) : ℝ)) ε
    rw [abs_of_pos (inv_pos.2 hε), Complex.real_smul] at h2
    have h3 : ∫ t : ℝ, g t * (2 * ε / (ε ^ 2 + t ^ 2) : ℝ) =
        (ε : ℂ) * ∫ x : ℝ, g (ε * x) * (2 * ε / (ε ^ 2 + (ε * x) ^ 2) : ℝ) := by
      rw [h2, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hε.ne', Complex.ofReal_one,
        one_mul]
    rw [h3, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [mul_left_comm, ← Complex.ofReal_mul]
    congr 2
    have h4 : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
    field_simp
  have h2 : (2 * Real.pi * g 0 : ℂ) = ∫ x : ℝ, g 0 * (2 * (1 + x ^ 2)⁻¹ : ℝ) := by
    have h3 : ∫ x : ℝ, ((2 * (1 + x ^ 2)⁻¹ : ℝ) : ℂ) = ((∫ x : ℝ, 2 * (1 + x ^ 2)⁻¹ : ℝ) : ℂ) :=
      integral_ofReal
    rw [integral_const_mul, h3, integral_const_mul, integral_univ_inv_one_add_sq]
    push_cast
    ring
  rw [h2]
  have h3 : Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, g (ε * x) * (2 * (1 + x ^ 2)⁻¹ : ℝ)) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ, g 0 * (2 * (1 + x ^ 2)⁻¹ : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ M * (2 * (1 + x ^ 2)⁻¹)) (.of_forall fun ε ↦ ?_) (.of_forall fun ε ↦
        .of_forall fun x ↦ ?_) ((integrable_inv_one_add_sq.const_mul 2).const_mul M)
      (.of_forall fun x ↦ ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have h4 : Continuous fun x : ℝ ↦ (1 + x ^ 2)⁻¹ :=
        (show Continuous fun x : ℝ ↦ 1 + x ^ 2 by fun_prop).inv₀ fun x ↦ by positivity
      fun_prop
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
    · refine Tendsto.mul_const _ ?_
      have h5 : Tendsto (fun ε : ℝ ↦ g (ε * x)) (𝓝 0) (𝓝 (g (0 * x))) :=
        (hg.comp (continuous_id.mul continuous_const)).tendsto 0
      rw [zero_mul] at h5
      exact h5.mono_left nhdsWithin_le_nhds
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using (h1 ε hε).symm

/-- **The value at zero of a function with one-sided frequencies.** Let `f F` have no frequencies in
one half line and `f F₀` none in the other, and let `|F(t) + F₀(t)| ≤ |t| ψ(t)`. Then
`2π |f(0) F(0)| ≤ ∫ |f| ψ`. -/
theorem norm_mul_le_of_one_sided (hf : Integrable f) (hfc : Continuous f) {Mf : ℝ}
    (hMf : ∀ t, |f t| ≤ Mf) (hF : Continuous F) (hM : ∀ t, ‖F t‖ ≤ M) (hF₀ : Continuous F₀)
    (hM₀ : ∀ t, ‖F₀ t‖ ≤ M)
    (h : ∀ r : ℝ, 0 ≤ r → ∫ t, (f t : ℂ) * F t * Complex.exp (-((1 * t * r : ℝ) : ℂ) *
      Complex.I) = 0)
    (h₀ : ∀ r : ℝ, 0 ≤ r → ∫ t, (f t : ℂ) * F₀ t * Complex.exp (-((-1 * t * r : ℝ) : ℂ) *
      Complex.I) = 0)
    {ψ : ℝ → ℝ} (hψ : ∀ t, ‖F t + F₀ t‖ ≤ |t| * ψ t) (hψ0 : ∀ t, 0 ≤ ψ t)
    (hfψ : Integrable fun t ↦ |f t| * ψ t) :
    2 * Real.pi * |f 0| * ‖F 0‖ ≤ ∫ t, |f t| * ψ t := by
  have hlim := (tendsto_poisson (g := fun t ↦ (f t : ℂ) * F t) (M := Mf * M) (by fun_prop)
    fun t ↦ by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (hMf t) (hM t) (norm_nonneg _) ((abs_nonneg _).trans (hMf t))).norm
  have h1 : ‖(2 * Real.pi * ((f 0 : ℂ) * F 0) : ℂ)‖ = 2 * Real.pi * |f 0| * ‖F 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
    ring
  rw [h1] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (0 : ℝ) < ε := hε
  have e1 := integral_div_eq_zero hf hF hM h hε'
  have e2 := integral_div_eq_zero hf hF₀ hM₀ h₀ hε'
  have i1 := integrable_div hf hF hM hε' 1
  have i2 := integrable_div hf hF hM hε' (-1)
  have i3 := integrable_div hf hF₀ hM₀ hε' (-1)
  have h2 : ∫ t : ℝ, (f t : ℂ) * F t * (2 * ε / (ε ^ 2 + t ^ 2) : ℝ) =
      ∫ t : ℝ, (f t : ℂ) * (F t + F₀ t) / ((ε : ℂ) + (-1 * t : ℝ) * Complex.I) := by
    have h3 : ∀ t : ℝ, (f t : ℂ) * F t * (2 * ε / (ε ^ 2 + t ^ 2) : ℝ) =
        (f t : ℂ) * F t / ((ε : ℂ) + (1 * t : ℝ) * Complex.I) +
          (f t : ℂ) * F t / ((ε : ℂ) + (-1 * t : ℝ) * Complex.I) := fun t ↦ by
      have n1 := add_mul_I_ne_zero hε' (1 * t)
      have n2 := add_mul_I_ne_zero hε' (-1 * t)
      have n3 : ((ε : ℂ) ^ 2 + (t : ℂ) ^ 2) =
          ((ε : ℂ) + (1 * t : ℝ) * Complex.I) * ((ε : ℂ) + (-1 * t : ℝ) * Complex.I) := by
        push_cast
        linear_combination (t : ℂ) ^ 2 * Complex.I_sq
      push_cast at n1 n2 n3 ⊢
      rw [n3, div_add_div _ _ n1 n2, mul_div_assoc']
      congr 1
      ring
    have h4 : ∀ t : ℝ, (f t : ℂ) * (F t + F₀ t) / ((ε : ℂ) + (-1 * t : ℝ) * Complex.I) =
        (f t : ℂ) * F t / ((ε : ℂ) + (-1 * t : ℝ) * Complex.I) +
          (f t : ℂ) * F₀ t / ((ε : ℂ) + (-1 * t : ℝ) * Complex.I) := fun t ↦ by ring
    simp only [h3, h4]
    rw [integral_add i1 i2, integral_add i2 i3, e1, e2, zero_add, add_zero]
  rw [h2]
  refine norm_integral_le_of_norm_le hfψ (.of_forall fun t ↦ ?_)
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [div_le_iff₀ (hε'.trans_le (le_norm_add_mul_I _ _)), mul_comm (ψ t)]
  refine (hψ t).trans (mul_le_mul_of_nonneg_right ?_ (hψ0 t))
  have h5 := abs_le_norm_add_mul_I ε (-1 * t)
  rwa [abs_mul, abs_neg, abs_one, one_mul] at h5

/-- The filter does not vanish at zero. -/
theorem spectralKernel_zero_pos {p : ℕ} (hp : 1 ≤ p) {s : ℝ} (hs : 0 < s) :
    0 < spectralKernel p s 0 := by
  have h1 : 0 < ∫ ω, spectralCutoff p s ω := by
    refine (continuous_spectralCutoff hp hs).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hasCompactSupport_spectralCutoff p s) (spectralCutoff_nonneg p s) (x := 0) ?_
    rw [spectralCutoff_zero p hs]
    exact one_ne_zero
  simp only [spectralKernel, zero_mul, Real.cos_zero, mul_one]
  positivity

end SpectralFilter

end

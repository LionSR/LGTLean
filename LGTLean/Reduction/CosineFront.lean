/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ComplexDispersion

/-!
# The cubic correction of a perturbed cosine at imaginary momentum

Let `E` be a real function on the torus `𝕋²` of momenta with the angular derivative `v` in the
direction `j`, and let `A t (i s)` be its analytic continuation to the imaginary shift `s` of `k_j`.
For `E = -2h cos k_j + const` one has `Im A t (i s) - s v(t) = 2h sin k_j (sinh s - s)`, which is of
the order `s³`, with the sign of `s v`. This file proves that two cubic bounds persist for `h ≥ 0`
and `E` close to the cosine: if the analytic continuation of the remainder `E + 2h cos k_j` has
increments of at most `J / 16` in the disc of radius `1/32`, `|v - 2h sin k_j| ≤ J` and
`8192 J ≤ h / 32`, then for `|s| < 1/64`

    Im A t (i s) - s v(t) ≤ h |s|³,
    Im A t (i s) - s v(t) ≥ (3h / 32) |s|³    if s v(t) ≥ (3h / 2) |s|.

The first bound controls the probability of a packet outside its light cone from above, and the
second from below. The remainder is estimated by Schwarz's lemma.

## Main definitions

* `LGT.HasCubicBounds`: the two inequalities.

## Main results

* `LGT.HasCosineShift.exists_cubic_bounds`.
-/

open Filter ManyBody MeasureTheory Metric Set Topology UnitAddTorus

noncomputable section

namespace LGT

private theorem abs_exp_sub_cubic {x : ℝ} (hx : |x| < 1 / 64) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)| ≤ 2 * |x| ^ 4 := by
  have h₁ : Real.exp |x| ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (abs_nonneg _) (by linarith)).trans
      ((div_le_iff₀ (by linarith : 0 < 1 - |x|)).mpr (by linarith))
  have h₂ := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 4
  have he : (∑ m ∈ Finset.range 4, (x : ℂ) ^ m / m.factorial) =
      ((1 + x + x ^ 2 / 2 + x ^ 3 / 6 : ℝ) : ℂ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [he, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs] at h₂
  exact h₂.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq (mul_comm _ _))

private theorem sinh_sub_eq {s : ℝ} (hs : |s| < 1 / 64) :
    ∃ a ∈ Set.Icc (1 / 8 : ℝ) (1 / 4), Real.sinh s - s = a * s ^ 3 := by
  by_cases hs₀ : s = 0
  · exact ⟨1 / 8, ⟨le_rfl, by norm_num⟩, by simp [hs₀]⟩
  have h₁ := abs_le.mp (abs_exp_sub_cubic hs)
  have h₂ := abs_le.mp (abs_exp_sub_cubic (x := -s) (by rwa [abs_neg]))
  rw [abs_neg] at h₂
  have h₃ : |Real.sinh s - s - s ^ 3 / 6| ≤ 2 * |s| ^ 4 := by
    rw [Real.sinh_eq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let a := (Real.sinh s - s - s ^ 3 / 6) / s ^ 3
  have h₄ : |a| ≤ 1 / 32 := by
    dsimp [a]
    rw [abs_div, abs_pow, div_le_iff₀ (by positivity)]
    exact h₃.trans (by
      rw [show 2 * |s| ^ 4 = 2 * |s| * |s| ^ 3 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  refine ⟨a + 1 / 6, ⟨by linarith [(abs_le.mp h₄).1], by linarith [(abs_le.mp h₄).2]⟩, ?_⟩
  dsimp [a]
  field_simp
  ring

private theorem im_add_cosine (k h s : ℝ) (a : ℂ) :
    (a + 2 * h * Complex.cos (k + s * Complex.I)).im =
      a.im - 2 * h * Real.sin k * Real.sinh s := by
  rw [Complex.cos_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh]
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.sub_im, Complex.sub_re,
    Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, Complex.re_ofNat,
    Complex.im_ofNat]
  ring

/-- Isolate the hyperbolic sine in the analytically continued dispersion.
The cubic correction of the remainder is bounded by repeated Schwarz estimates. -/
private theorem cosine_correction {a : ℂ → ℂ} {k h v J s : ℝ}
    (hd : DifferentiableOn ℂ a (ball 0 (1 / 32)))
    (hr : ∀ x : ℝ, (a x).im = 0) (hv : (deriv a 0).re = v)
    (hb : ∀ z ∈ ball (0 : ℂ) (1 / 32),
      ‖(a z + 2 * h * Complex.cos (k + z)) - (a 0 + 2 * h * Complex.cos k)‖ ≤ J / 16)
    (hs : |s| < 1 / 64) :
    |(a (s * Complex.I)).im - s * v - 2 * h * Real.sin k * (Real.sinh s - s)| ≤
      (8192 * J) * |s| ^ 3 := by
  let f := fun z : ℂ ↦ a z + 2 * h * Complex.cos (k + z)
  have hf : DifferentiableOn ℂ f (ball 0 (1 / 32)) := hd.add (by fun_prop)
  have h₀ : ∀ x : ℝ, (f x).im = 0 := by
    intro x
    simp [f, hr x, ← Complex.ofReal_add, ← Complex.ofReal_cos]
  have h₁ : (deriv f 0).re = v - 2 * h * Real.sin k := by
    have he := (hd.differentiableAt (ball_mem_nhds _ (by norm_num))).hasDerivAt.add
      (((hasDerivAt_id' (0 : ℂ)).const_add (k : ℂ)).ccos.const_mul (2 * (h : ℂ)))
    rw [show deriv f 0 = _ from he.deriv]
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_im, Complex.ofReal_re, Complex.re_ofNat, Complex.im_ofNat, add_zero,
      ← Complex.ofReal_sin, hv, mul_one]
    ring
  have he := abs_im_sub_le_cube (by norm_num : (0 : ℝ) < 1 / 32) hf
    (B := J / 16) (fun z hz ↦ by simpa only [f, add_zero] using hb z hz) h₀
    (s := s) (by linarith)
  rw [h₁, show f (s * Complex.I) = a (s * Complex.I) +
    2 * h * Complex.cos (k + s * Complex.I) from rfl, im_add_cosine] at he
  convert he using 1
  · congr 1; ring
  · ring

/-- For all `t` and `|s| < 1/64`, `Im A t (i s) - s v(t)` is at most `h |s|³`, and it is at least
`(3h/32) |s|³` if `s v(t) ≥ (3h/2) |s|`, that is, if the velocity has the sign of `s` and a modulus
of at least `3h/2`. -/
def HasCubicBounds {D : ℕ} (v : UnitAddTorus (Fin D) → ℝ)
    (A : UnitAddTorus (Fin D) → ℂ → ℂ) (h : ℝ) : Prop :=
  ∀ t, ∀ s : ℝ, |s| < 1 / 64 →
    (A t (s * Complex.I)).im - s * v t ≤ h * |s| ^ 3 ∧
    (3 * h / 2 * |s| ≤ s * v t →
      3 * h / 32 * |s| ^ 3 ≤ (A t (s * Complex.I)).im - s * v t)

private theorem cubic_bounds_of_sinh {h J v k s d : ℝ} (hh : 0 ≤ h) (hJ : 8192 * J ≤ h / 32)
    (hv : |v - 2 * h * Real.sin k| ≤ J) (hs : |s| < 1 / 64)
    (he : |d - 2 * h * Real.sin k * (Real.sinh s - s)| ≤ (8192 * J) * |s| ^ 3) :
    d ≤ h * |s| ^ 3 ∧ (3 * h / 2 * |s| ≤ s * v → 3 * h / 32 * |s| ^ 3 ≤ d) := by
  obtain ⟨a, ⟨ha, ha'⟩, heq⟩ := sinh_sub_eq hs
  have ha₀ : 0 ≤ a := by linarith
  rw [heq] at he
  have h₁ := abs_le.mp (he.trans (mul_le_mul_of_nonneg_right hJ (by positivity)))
  constructor
  · have ht : |2 * h * Real.sin k * (a * s ^ 3)| ≤ 2 * h * 1 * (1 / 4 * |s| ^ 3) := by
      rw [abs_mul, abs_mul, abs_mul a, abs_pow, abs_of_nonneg ha₀, abs_of_nonneg (by positivity :
        0 ≤ 2 * h)]
      gcongr
      exact Real.abs_sin_le_one _
    linarith [(le_abs_self _).trans ht, show 0 ≤ h * |s| ^ 3 by positivity]
  · intro ht
    have h₂ : s * (v - 2 * h * Real.sin k) ≤ |s| * J := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
    have h₃ : h * |s| ≤ s * (2 * h * Real.sin k) := by
      linarith [mul_le_mul_of_nonneg_left (show J ≤ h / 2 by linarith) (abs_nonneg s)]
    have h₄ : h * |s| * (1 / 8 * |s| ^ 2) ≤ 2 * h * Real.sin k * (a * s ^ 3) := by
      calc
        _ ≤ s * (2 * h * Real.sin k) * (a * |s| ^ 2) := by
          have : 0 ≤ s * (2 * h * Real.sin k) := (by positivity : 0 ≤ h * |s|).trans h₃
          gcongr
        _ = _ := by rw [sq_abs]; ring
    linarith

/-- **Cubic bounds for a perturbed cosine.** Let `E + 2h cos k_j` have an analytic continuation in
`k_j` to the disc of radius `1/32` with increments at most `J / 16`, and let the velocity satisfy
`|v - 2h sin k_j| ≤ J`, where `h ≥ 0` and `8192 J ≤ h / 32`. Then the continuation of `E` satisfies
`HasCubicBounds` with the constant `h`. -/
theorem HasCosineShift.exists_cubic_bounds {E v : UnitAddTorus (Fin 2) → ℝ} {j : Fin 2}
    {h J : ℝ} (hc : HasCosineShift E j h (J / 16)) (hh : 0 ≤ h) (hJ : 8192 * J ≤ h / 32)
    (hv : IsGroupVelocity E j v) (he : ∀ t, |v t - 2 * h * Real.sin (physicalMomentum t j)| ≤ J) :
    ∃ B A, IsAnalyticShift E j (1 / 32) B A ∧ HasCubicBounds v A h := by
  obtain ⟨B, A, ha, hA⟩ := hc
  refine ⟨B, A, ha, fun t s hs ↦ ?_⟩
  exact cubic_bounds_of_sinh hh hJ (he t) hs (cosine_correction (ha.diff t)
    (fun x ↦ by rw [ha.real, Complex.ofReal_im]) (ha.re_deriv hv t) (hA t) hs)

end LGT

end

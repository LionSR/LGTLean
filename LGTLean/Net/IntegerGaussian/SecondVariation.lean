/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Comparing variances by a symmetric pair of exponential tilts

Let `w` be a positive weight on a set `α` and `X` a real function on `α`, such that
`∑_k w_k exp (t X_k)` converges for all real `t`. Write `Z_w(t)` for this sum. All its derivatives
can be taken term by term, and the second derivative of `log Z_w` at `t` is the variance of `X`
under the weight `w_k exp (t X_k)`. We prove the following comparison of two positive weights `w`
and `v`: if for all real `t`

`Z_w(0)² · Z_v(t) Z_v(-t) ≤ Z_v(0)² · Z_w(t) Z_w(-t)`,

then the variance of `X` under `v` is at most its variance under `w`. Indeed the difference of the
logarithms of the two sides is minimal at `t = 0`, where it vanishes, and its second derivative
there is twice the difference of the variances.

This is a scalar form of the argument in Regev and Stephens-Davidowitz, arXiv:1502.04796v3,
lines 555–603. The statements mention no gauge field; they are kept here while their interface is
unsettled.

## Main definitions

* `ManyBody.IntegerGaussian.tiltedMoment`, `ManyBody.IntegerGaussian.tiltedVariance`: the moments
  and the variance under the tilted weight.
* `ManyBody.IntegerGaussian.HasExponentialMoments`: convergence for all `t`.

## Main results

* `ManyBody.IntegerGaussian.HasExponentialMoments.derivative`: differentiation term by term.
* `ManyBody.IntegerGaussian.tiltedVariance_le_of_mul`: the comparison of variances.
-/

open Filter
open scoped Topology

noncomputable section

namespace ManyBody.IntegerGaussian

section Exponential

variable {α : Type*} {w X : α → ℝ}

/-- The unnormalized moment `∑_k X_k^n w_k exp (t X_k)` of order `n` under the weight tilted by
`t`. -/
def tiltedMoment (w X : α → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑' k, X k ^ n * (w k * Real.exp (t * X k))

/-- The series `∑_k w_k exp (t X_k)` converges absolutely for every real `t`. -/
def HasExponentialMoments (w X : α → ℝ) : Prop :=
  ∀ t : ℝ, Summable fun k ↦ w k * Real.exp (t * X k)

private theorem abs_pow_exp_le (x t : ℝ) (n : ℕ) :
    |x| ^ n * Real.exp (t * x) ≤ Real.exp (((n : ℝ) + |t|) * |x|) := by
  rw [add_mul, Real.exp_add, Real.exp_natCast_mul]
  have h := (le_add_of_nonneg_right (a := |x|) zero_le_one).trans (Real.add_one_le_exp _)
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h n)
    (Real.exp_le_exp.mpr (by rw [← abs_mul]; exact le_abs_self _))
      (Real.exp_pos _).le (by positivity)

private def expBound (w X : α → ℝ) (s : ℝ) (k : α) : ℝ :=
  ‖w k * Real.exp (s * X k)‖ + ‖w k * Real.exp (-s * X k)‖

private theorem tiltedMoment_bound (w X : α → ℝ) (n : ℕ) (k : α) {t s : ℝ}
    (hs : (n : ℝ) + |t| ≤ s) :
    ‖X k ^ n * (w k * Real.exp (t * X k))‖ ≤ expBound w X s k := by
  unfold expBound
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  rw [mul_left_comm, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_pow_exp_le _ _ _).trans ((Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hs (abs_nonneg _))).trans ?_)
  have hn : 0 ≤ s := (by positivity : 0 ≤ (n : ℝ) + |t|).trans hs
  rw [show s * |X k| = |s * X k| by rw [abs_mul, abs_of_nonneg hn], neg_mul]
  exact Real.exp_abs_le _

/-- If all exponential moments exist, the series defining every tilted moment converges. -/
theorem HasExponentialMoments.summable (h : HasExponentialMoments w X) (n : ℕ) (t : ℝ) :
    Summable fun k ↦ X k ^ n * (w k * Real.exp (t * X k)) := by
  let s := (n : ℝ) + |t|
  exact Summable.of_norm_bounded ((h s).norm.add (h (-s)).norm)
    fun k ↦ tiltedMoment_bound w X n k le_rfl

/-- If all exponential moments exist, the derivative in `t` of the tilted moment of order `n` is
the tilted moment of order `n + 1`. -/
theorem HasExponentialMoments.derivative (h : HasExponentialMoments w X) (n : ℕ) (t : ℝ) :
    HasDerivAt (tiltedMoment w X n) (tiltedMoment w X (n + 1) t) t := by
  let s := (n : ℝ) + 2 + |t|
  refine hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ)
    (u := expBound w X s) (t := Metric.ball t 1) (y₀ := t)
    (g := fun k y ↦ X k ^ n * (w k * Real.exp (y * X k)))
    (g' := fun k y ↦ X k ^ (n + 1) * (w k * Real.exp (y * X k)))
    ((h s).norm.add (h (-s)).norm) Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun k y _ ↦ ?_) (fun k y hy ↦ ?_) (Metric.mem_ball_self one_pos) (h.summable n t)
    (Metric.mem_ball_self one_pos)
  · convert (((hasDerivAt_mul_const (X k)).exp.const_mul (w k)).const_mul (X k ^ n))
      using 1
    ring
  · rw [Metric.mem_ball, Real.dist_eq] at hy
    refine tiltedMoment_bound w X (n + 1) k ?_
    dsimp only [s]
    push_cast
    linarith [abs_sub_abs_le_abs_sub y t]

/-- For a positive weight the normalization `∑_k w_k exp (t X_k)` is positive. -/
theorem HasExponentialMoments.positive [Nonempty α]
    (h : HasExponentialMoments w X) (hw : ∀ k, 0 < w k) (t : ℝ) :
    0 < tiltedMoment w X 0 t := by
  obtain ⟨k⟩ := ‹Nonempty α›
  exact (h.summable 0 t).tsum_pos (fun i ↦ by
    rw [pow_zero, one_mul]
    exact (mul_pos (hw i) (Real.exp_pos _)).le) k (by
      rw [pow_zero, one_mul]
      exact mul_pos (hw k) (Real.exp_pos _))

/-- The variance of `X` under the normalized weight proportional to `w_k exp (t X_k)`. -/
def tiltedVariance (w X : α → ℝ) (t : ℝ) : ℝ :=
  tiltedMoment w X 2 t / tiltedMoment w X 0 t -
    (tiltedMoment w X 1 t / tiltedMoment w X 0 t) ^ 2

/-- The derivative in `t` of the mean of `X` under the tilted weight is its variance. -/
theorem HasExponentialMoments.derivative_mean [Nonempty α]
    (h : HasExponentialMoments w X) (hw : ∀ k, 0 < w k) (t : ℝ) :
    HasDerivAt (fun y ↦ tiltedMoment w X 1 y / tiltedMoment w X 0 y)
      (tiltedVariance w X t) t := by
  have hp := h.positive hw t
  convert (h.derivative 1 t).fun_div (h.derivative 0 t) hp.ne' using 1
  unfold tiltedVariance
  norm_num
  field_simp

/-- If `f` is minimal at zero and is differentiable with derivative `f'`, and `f'` has the
derivative `a` at zero, then `0 ≤ a`. -/
theorem secondVariation_nonneg_of_min {f f' : ℝ → ℝ} {a : ℝ}
    (h : ∀ t, f 0 ≤ f t) (hd : ∀ t, HasDerivAt f (f' t) t)
    (hd' : HasDerivAt f' a 0) : 0 ≤ a := by
  have h0 : IsLocalMin f 0 := Eventually.of_forall h
  have hz : f' 0 = 0 := (hd 0).deriv.symm.trans h0.deriv_eq_zero
  by_contra! hneg
  have hg := eventually_nhdsWithin_sign_eq_of_deriv_neg
    (show deriv f' 0 < 0 by rwa [hd'.deriv]) hz
  obtain ⟨ε, hε, hsign⟩ := Metric.eventually_nhds_iff.mp hg
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  obtain ⟨u, hu, he⟩ :=
    exists_hasDerivAt_eq_slope f f' hε hc.continuousOn (fun x _ ↦ hd x)
  have he' : f' u < 0 := by
    have hu' := hsign (y := u) (by simpa [Real.dist_eq, abs_of_pos hu.1] using hu.2)
    rw [← sign_eq_neg_one_iff, hu', sign_eq_neg_one_iff, sub_neg]
    exact hu.1
  exact he'.not_ge (he.symm ▸ div_nonneg (sub_nonneg.mpr (h ε)) (sub_nonneg.mpr hε.le))

private theorem variance_mono_of_symmetric {f g f' g' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hg : ∀ y, HasDerivAt g (g' y) y)
    (hf' : HasDerivAt f' a 0) (hg' : HasDerivAt g' b 0)
    (h : ∀ y, f 0 + f 0 - (g 0 + g 0) ≤ f y + f (-y) - (g y + g (-y))) :
    b ≤ a := by
  have he (y : ℝ) : HasDerivAt (fun t ↦ f t + f (-t) - (g t + g (-t)))
      (f' y + f' (-y) * -1 - (g' y + g' (-y) * -1)) y :=
    ((hf y).fun_add ((hf (-y)).comp y (hasDerivAt_id' y).neg)).fun_sub
      ((hg y).fun_add ((hg (-y)).comp y (hasDerivAt_id' y).neg))
  have hs : HasDerivAt (fun t : ℝ ↦ -t) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).neg
  have hf0 : HasDerivAt f' a (-0) := by simpa using hf'
  have hg0 : HasDerivAt g' b (-0) := by simpa using hg'
  have hv := secondVariation_nonneg_of_min (fun t ↦ by simpa only [neg_zero] using h t) he
    ((hf'.fun_add ((hf0.comp 0 hs).mul_const (-1))).fun_sub
      (hg'.fun_add ((hg0.comp 0 hs).mul_const (-1))))
  linarith

/-- Let `Z_w(t) = ∑_k w_k exp (t X_k)`, and similarly for `v`, with positive weights and all
exponential moments. If `Z_w(0)² Z_v(t) Z_v(-t) ≤ Z_v(0)² Z_w(t) Z_w(-t)` for all `t`, the
variance of `X` under `v` is at most that under `w`. This is the one-dimensional comparison used
in the proof of arXiv:1502.04796v3, lines 555–603. -/
theorem tiltedVariance_le_of_mul [Nonempty α] {v : α → ℝ}
    (hw : HasExponentialMoments w X) (hv : HasExponentialMoments v X)
    (pw : ∀ k, 0 < w k) (pv : ∀ k, 0 < v k)
    (h : ∀ t, tiltedMoment w X 0 0 ^ 2 * (tiltedMoment v X 0 t * tiltedMoment v X 0 (-t)) ≤
      tiltedMoment v X 0 0 ^ 2 * (tiltedMoment w X 0 t * tiltedMoment w X 0 (-t))) :
    tiltedVariance v X 0 ≤ tiltedVariance w X 0 := by
  apply variance_mono_of_symmetric
    (fun t ↦ (hw.derivative 0 t).log (hw.positive pw t).ne')
    (fun t ↦ (hv.derivative 0 t).log (hv.positive pv t).ne')
    (hw.derivative_mean pw 0) (hv.derivative_mean pv 0)
  intro t
  have hp := hw.positive pw
  have hq := hv.positive pv
  have hl := Real.log_le_log
    (mul_pos (pow_pos (hp 0) _) (mul_pos (hq t) (hq (-t)))) (h t)
  rw [Real.log_mul (pow_pos (hp 0) _).ne' (mul_pos (hq t) (hq (-t))).ne',
    Real.log_mul (pow_pos (hq 0) _).ne' (mul_pos (hp t) (hp (-t))).ne',
    Real.log_mul (hp t).ne' (hp (-t)).ne', Real.log_mul (hq t).ne' (hq (-t)).ne',
    Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  linarith

end Exponential

end ManyBody.IntegerGaussian

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Differentiation of exponential sums in their parameters

Let `W ≥ 0` be a function on a set `X` such that `e^{-r W}` is summable for all `r > 0`, and let
`w_c`, `c ∈ ι`, and `u` be functions bounded by polynomials in `W`. If, for all complex parameters
near `y`, the function `|e^{-Σ_c y_c w_c}|` is bounded by a multiple of `e^{-r W}` for some `r > 0`
(`ManyBody.ExpFamily.IsAdmissible`), then the sum `Σ_x u(x) e^{-Σ_c y_c w_c(x)} e_x`, with bounded
vectors `e_x` of a Banach space, may be differentiated term by term in `y`
(`ManyBody.ExpFamily.hasFDerivAt_sum`, and along curves `ManyBody.ExpFamily.hasDerivAt_sum`). It is
a smooth function of `y` (`ManyBody.ExpFamily.contDiffAt_sum`).

There are two cases of use. For the unit vectors `e_x` of `ℓ²(X, ℂ)` this is the derivative of the
vector `x ↦ u(x) e^{-Σ_c y_c w_c(x)}` in the norm of `ℓ²` (`ManyBody.ExpFamily.hasDerivAt_vec`). For
`e_x = 1` it is the derivative of a partition function or of the numerator of an average. If `X` is
a lattice and the `w_c` are quadratic and linear functions, these are Gaussian vectors and theta
functions.

The file states no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.ExpFamily.IsPolyBounded` — bounded by a polynomial in `W`.
* `ManyBody.ExpFamily.IsAdmissible` — the parameters for which the sums converge.
* `ManyBody.ExpFamily.vec` — the vector of `ℓ²`.
-/

open Filter Topology Complex Finset
open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace ManyBody

namespace ExpFamily

variable {X ι : Type*} {W : X → ℝ}

/-- The function `u` is bounded by a polynomial in `W`. -/
def IsPolyBounded (W : X → ℝ) (u : X → ℂ) : Prop :=
  ∃ (C : ℝ) (n : ℕ), ∀ x, ‖u x‖ ≤ C * (1 + W x) ^ n

theorem isPolyBounded_of_norm_le {u : X → ℂ} {C : ℝ} (h : ∀ x, ‖u x‖ ≤ C) : IsPolyBounded W u :=
  ⟨C, 0, fun x ↦ by simpa using h x⟩

theorem isPolyBounded_ofReal {f : X → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C * (1 + W x)) :
    IsPolyBounded W fun x ↦ (f x : ℂ) :=
  ⟨C, 1, fun x ↦ by simpa using h x⟩

theorem IsPolyBounded.mul {u v : X → ℂ} (hu : IsPolyBounded W u)
    (hv : IsPolyBounded W v) : IsPolyBounded W fun x ↦ u x * v x := by
  obtain ⟨C, n, h⟩ := hu
  obtain ⟨C', n', h'⟩ := hv
  refine ⟨C * C', n + n', fun x ↦ ?_⟩
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h x) (h' x) (norm_nonneg _) ((norm_nonneg _).trans (h x))

theorem summable_norm_mul_exp (hW : ∀ x, 0 ≤ W x)
    (hs : ∀ r : ℝ, 0 < r → Summable fun x ↦ Real.exp (-(r * W x))) {u : X → ℂ}
    (hu : IsPolyBounded W u) {r : ℝ} (hr : 0 < r) :
    Summable fun x ↦ ‖u x‖ * Real.exp (-(r * W x)) := by
  obtain ⟨C, n, h⟩ := hu
  refine .of_nonneg_of_le (fun x ↦ by positivity) (fun x ↦ ?_)
    ((hs (r / 2) (half_pos hr)).mul_left (C * (n.factorial / (r / 2) ^ n * Real.exp (r / 2))))
  have hs0 := hW x
  have hp : 0 < (1 + W x) ^ n := by positivity
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h x)) hp
  have h1 : (1 + W x) ^ n ≤ n.factorial / (r / 2) ^ n * Real.exp (r / 2 * (1 + W x)) := by
    have h2 := Real.pow_div_factorial_le_exp (r / 2 * (1 + W x)) (by positivity) n
    rw [mul_pow, div_le_iff₀ (by positivity)] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  calc ‖u x‖ * Real.exp (-(r * W x))
      ≤ C * (n.factorial / (r / 2) ^ n * Real.exp (r / 2 * (1 + W x))) * Real.exp (-(r * W x)) :=
        mul_le_mul_of_nonneg_right ((h x).trans (mul_le_mul_of_nonneg_left h1 hC))
          (Real.exp_pos _).le
    _ = _ := by
        have h3 : Real.exp (r / 2 * (1 + W x)) * Real.exp (-(r * W x)) =
            Real.exp (r / 2) * Real.exp (-(r / 2 * W x)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        linear_combination C * (n.factorial / (r / 2) ^ n) * h3

variable [Fintype ι] {w : ι → X → ℝ}

/-- The exponential `e^{-Σ_c y_c w_c(x)}`. -/
def amp (w : ι → X → ℝ) (y : ι → ℂ) (x : X) : ℂ :=
  cexp (-∑ c, y c * w c x)

theorem norm_amp (y : ι → ℂ) (x : X) :
    ‖amp w y x‖ = Real.exp (-∑ c, (y c).re * w c x) := by
  rw [amp, norm_exp, neg_re, re_sum]
  simp only [re_mul_ofReal]

/-- The parameters `y` with a uniform bound `|e^{-Σ_c y'_c w_c}| ≤ e^{C - r W}`, `r > 0`, for all
`y'` near `y`. -/
def IsAdmissible (W : X → ℝ) (w : ι → X → ℝ) (y : ι → ℂ) : Prop :=
  ∃ δ > 0, ∃ r > 0, ∃ C : ℝ, ∀ y' ∈ Metric.ball y δ, ∀ x,
    -∑ c, (y' c).re * w c x ≤ C - r * W x

/-- For nonnegative functions `w_c` and `W = Σ_c w_c` the parameters with positive real parts are
admissible. -/
theorem isAdmissible_of_pos (hw : ∀ c x, 0 ≤ w c x) {y : ι → ℂ} (hy : ∀ c, 0 < (y c).re) :
    IsAdmissible (fun x ↦ ∑ c, w c x) w y := by
  obtain ⟨r, hr, h⟩ : ∃ r : ℝ, 0 < r ∧ ∀ c, 2 * r ≤ (y c).re := by
    cases isEmpty_or_nonempty ι
    · exact ⟨1, one_pos, fun c ↦ isEmptyElim c⟩
    · obtain ⟨c, hc⟩ := Finite.exists_min fun c ↦ (y c).re
      exact ⟨(y c).re / 2, half_pos (hy c), fun d ↦ by
        rw [mul_div_cancel₀ _ two_ne_zero]
        exact hc d⟩
  refine ⟨r, hr, r, hr, 0, fun y' hy' x ↦ ?_⟩
  rw [zero_sub, neg_le_neg_iff, mul_sum]
  refine sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right ?_ (hw c x)
  have h1 : ‖y' c - y c‖ < r :=
    (norm_le_pi_norm (y' - y) c).trans_lt (mem_ball_iff_norm.mp hy')
  have h2 := (abs_le.mp ((abs_re_le_norm (y' c - y c)).trans h1.le)).1
  rw [sub_re] at h2
  linarith [h c]

/-- **Linear forms may be added to a positive quadratic form**: if `W = Σ_c w_c` with nonnegative
`w_c`, `Re y_c > 0`, and `ℓ_j² ≤ B W`, then all coefficients of the `ℓ_j` are admissible. -/
theorem isAdmissible_sum {κ : Type*} [Fintype κ] (hw : ∀ c x, 0 ≤ w c x) {ℓ : κ → X → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hℓ : ∀ j x, ℓ j x ^ 2 ≤ B * ∑ c, w c x) {y : ι ⊕ κ → ℂ}
    (hy : ∀ c, 0 < (y (.inl c)).re) :
    IsAdmissible (fun x ↦ ∑ c, w c x) (Sum.elim w ℓ) y := by
  obtain ⟨δ, hδ, r, hr, C, h⟩ := isAdmissible_of_pos hw (y := fun c ↦ y (.inl c)) hy
  set R : ℝ := ‖y‖ + δ
  have hR : 0 ≤ R := by positivity
  set η : ℝ := r / (2 * (Fintype.card κ * B + 1))
  have hd : 0 < 2 * (Fintype.card κ * B + 1) := by positivity
  have hη : 0 < η := div_pos hr hd
  refine ⟨δ, hδ, r / 2, half_pos hr, C + Fintype.card κ * (R ^ 2 / (4 * η)), fun y' hy' x ↦ ?_⟩
  set s := ∑ c, w c x
  have hs : 0 ≤ s := sum_nonneg fun c _ ↦ hw c x
  have h1 := h (fun c ↦ y' (.inl c)) (by
    rw [mem_ball_iff_norm] at hy' ⊢
    exact ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun c ↦
      norm_le_pi_norm (y' - y) (.inl c)).trans_lt hy') x
  have h2 : ∀ j, -((y' (.inr j)).re * ℓ j x) ≤ η * (B * s) + R ^ 2 / (4 * η) := fun j ↦ by
    have h3 : |(y' (.inr j)).re| ≤ R := by
      refine (abs_re_le_norm _).trans ((norm_le_pi_norm y' _).trans ?_)
      have := norm_add_le y (y' - y)
      rw [add_sub_cancel] at this
      exact this.trans (by linarith [(mem_ball_iff_norm.mp hy').le])
    have h4 : -((y' (.inr j)).re * ℓ j x) ≤ R * |ℓ j x| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    have h5 : R * |ℓ j x| ≤ η * ℓ j x ^ 2 + R ^ 2 / (4 * η) := by
      have h6 : η * ℓ j x ^ 2 + R ^ 2 / (4 * η) - R * |ℓ j x| =
          (2 * η * |ℓ j x| - R) ^ 2 / (4 * η) := by
        rw [← sq_abs (ℓ j x)]
        field_simp
        ring
      have h7 : 0 ≤ (2 * η * |ℓ j x| - R) ^ 2 / (4 * η) := by positivity
      linarith
    exact h4.trans (h5.trans (by gcongr; exact hℓ j x))
  have h3 := sum_le_sum fun j (_ : j ∈ univ) ↦ h2 j
  rw [sum_const, card_univ, nsmul_eq_mul, sum_neg_distrib] at h3
  have h4 : Fintype.card κ * (η * (B * s)) ≤ r / 2 * s := by
    have h5 : η * (Fintype.card κ * B) ≤ r / 2 := by
      have h6 : η * (2 * (Fintype.card κ * B + 1)) = r := div_mul_cancel₀ _ hd.ne'
      nlinarith
    calc _ = η * (Fintype.card κ * B) * s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 hs
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  linarith

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {e : X → E}
  (hW : ∀ x, 0 ≤ W x) (hs : ∀ r : ℝ, 0 < r → Summable fun x ↦ Real.exp (-(r * W x)))
  (he : ∀ x, ‖e x‖ ≤ 1)
include hW hs

omit [CompleteSpace E] in
theorem summable_norm_coeff {u : X → ℂ} (hu : IsPolyBounded W u) {y : ι → ℂ}
    (hy : IsAdmissible W w y) : Summable fun x ↦ ‖u x * amp w y x‖ := by
  obtain ⟨δ, hδ, r, hr, C, h⟩ := hy
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
    ((summable_norm_mul_exp hW hs hu hr).mul_left (Real.exp C))
  rw [norm_mul, norm_amp, mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    ((h y (Metric.mem_ball_self hδ) x).trans (by linarith))) (norm_nonneg _)

include he

theorem summable_smul {u : X → ℂ} (hu : IsPolyBounded W u) {y : ι → ℂ}
    (hy : IsAdmissible W w y) : Summable fun x ↦ (u x * amp w y x) • e x :=
  .of_norm_bounded (summable_norm_coeff hW hs hu hy) fun x ↦ by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (he x)

omit [CompleteSpace E] hW hs he in
/-- The admissible parameters form an open set. -/
theorem IsAdmissible.eventually {y : ι → ℂ} (hy : IsAdmissible W w y) :
    ∀ᶠ y' in 𝓝 y, IsAdmissible W w y' := by
  obtain ⟨δ, hδ, r, hr, C, h⟩ := hy
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds y (half_pos hδ)) fun y' hy' ↦
    ⟨δ / 2, half_pos hδ, r, hr, C, fun z hz ↦ h z ?_⟩
  exact Metric.ball_subset (by linarith [Metric.mem_ball.mp hy']) hz

/-- **Differentiation of an exponential sum** in its complex parameters, with the derivative in the
norm of the space of values. -/
theorem hasFDerivAt_sum (hw : ∀ c, IsPolyBounded W fun x ↦ (w c x : ℂ)) {u : X → ℂ}
    (hu : IsPolyBounded W u) {y : ι → ℂ} (hy : IsAdmissible W w y) :
    HasFDerivAt (fun y ↦ ∑' x, (u x * amp w y x) • e x)
      (-∑ c, (ContinuousLinearMap.proj c : (ι → ℂ) →L[ℂ] ℂ).smulRight
        (∑' x, (u x * w c x * amp w y x) • e x)) y := by
  obtain ⟨δ, hδ, r, hr, C, h⟩ := id hy
  let l : X → (ι → ℂ) →L[ℂ] ℂ := fun x ↦ -∑ c, (w c x : ℂ) • ContinuousLinearMap.proj c
  have hl : ∀ x b, l x b = -∑ c, b c * w c x := fun x b ↦ by
    simp [l, mul_comm]
  have hln : ∀ x, ‖l x‖ ≤ ∑ c, ‖(w c x : ℂ)‖ := fun x ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (sum_nonneg fun c _ ↦ norm_nonneg _) fun b ↦ ?_
    rw [hl, norm_neg, sum_mul]
    refine norm_sum_le_of_le _ fun c _ ↦ ?_
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm b c) (norm_nonneg _)
  let f' : X → (ι → ℂ) → (ι → ℂ) →L[ℂ] E := fun x y ↦ ((u x * amp w y x) • l x).smulRight (e x)
  have hf : ∀ x y, HasFDerivAt (fun y ↦ (u x * amp w y x) • e x) (f' x y) y := by
    intro x y
    have h1 : HasFDerivAt (fun y ↦ amp w y x) (amp w y x • l x) y := by
      have h3 := HasFDerivAt.cexp ((l x).hasFDerivAt (x := y))
      simp only [hl] at h3
      exact h3
    have h2 := (h1.const_mul (u x)).smul_const (e x)
    rwa [smul_smul] at h2
  have hu1 : Summable fun x ↦ Real.exp C *
      (‖u x‖ * (∑ c, ‖(w c x : ℂ)‖) * Real.exp (-(r * W x))) := by
    have h1 := summable_sum fun c (_ : c ∈ univ) ↦
      summable_norm_mul_exp hW hs (hu.mul (hw c)) hr
    refine (h1.congr fun x ↦ ?_).mul_left _
    simp only [norm_mul]
    rw [← sum_mul, ← mul_sum]
  have hf' : ∀ x, ∀ y' ∈ Metric.ball y δ, ‖f' x y'‖ ≤
      Real.exp C * (‖u x‖ * (∑ c, ‖(w c x : ℂ)‖) * Real.exp (-(r * W x))) := by
    intro x y' hy'
    have h1 : ‖amp w y' x‖ ≤ Real.exp C * Real.exp (-(r * W x)) := by
      rw [norm_amp, ← Real.exp_add, Real.exp_le_exp]
      linarith [h y' hy' x]
    calc ‖f' x y'‖ ≤ ‖(u x * amp w y' x) • l x‖ := by
          rw [ContinuousLinearMap.norm_smulRight_apply]
          exact mul_le_of_le_one_right (norm_nonneg _) (he x)
      _ = ‖u x‖ * (‖amp w y' x‖ * ‖l x‖) := by rw [norm_smul, norm_mul, mul_assoc]
      _ ≤ ‖u x‖ * (Real.exp C * Real.exp (-(r * W x)) * ∑ c, ‖(w c x : ℂ)‖) := by
          gcongr
          exact hln x
      _ = _ := by ring
  have hm := Metric.mem_ball_self (x := y) hδ
  have key := hasFDerivAt_tsum_of_isPreconnected hu1 Metric.isOpen_ball
    (convex_ball y δ).isPreconnected (fun x y _ ↦ hf x y) hf' hm
    (summable_smul hW hs he hu hy) hm
  refine key.congr_fderiv (ContinuousLinearMap.ext fun a ↦ ?_)
  have hsf : Summable fun x ↦ f' x y := .of_norm_bounded hu1 fun x ↦ hf' x y hm
  have h1 := hsf.hasSum.mapL (ContinuousLinearMap.apply ℂ E a)
  refine h1.unique ?_
  have h2 := (hasSum_sum fun c (_ : c ∈ univ) ↦
    (summable_smul hW hs he (hu.mul (hw c)) hy).hasSum.const_smul (a c)).neg
  have h4 : (-∑ c, (ContinuousLinearMap.proj c : (ι → ℂ) →L[ℂ] ℂ).smulRight
      (∑' x, (u x * w c x * amp w y x) • e x)) a =
        -∑ c, a c • ∑' x, (u x * w c x * amp w y x) • e x := by
    simp
  rw [h4]
  refine h2.congr_fun fun x ↦ ?_
  have h3 : f' x y a = (u x * amp w y x * l x a) • e x := rfl
  rw [ContinuousLinearMap.apply_apply, h3, hl, ← sum_neg_distrib, mul_sum, sum_smul,
    ← sum_neg_distrib]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [smul_smul, ← neg_smul]
  congr 1
  ring

/-- **Differentiation of an exponential sum** along a curve `y(t)` of parameters, with the
derivative in the norm of the space of values. -/
theorem hasDerivAt_sum (hw : ∀ c, IsPolyBounded W fun x ↦ (w c x : ℂ)) {u : X → ℂ}
    (hu : IsPolyBounded W u) {y : ℝ → ι → ℂ} {a : ι → ℂ} {t : ℝ}
    (hy : IsAdmissible W w (y t)) (hya : ∀ c, HasDerivAt (fun s ↦ y s c) (a c) t) :
    HasDerivAt (fun s ↦ ∑' x, (u x * amp w (y s) x) • e x)
      (-∑ c, a c • ∑' x, (u x * w c x * amp w (y t) x) • e x) t :=
  (((hasFDerivAt_sum hW hs he hw hu hy).restrictScalars ℝ).comp_hasDerivAt t
    (hasDerivAt_pi.mpr hya)).congr_deriv (by simp)

/-- **An exponential sum is a smooth function of its complex parameters.** -/
theorem contDiffAt_sum (hw : ∀ c, IsPolyBounded W fun x ↦ (w c x : ℂ)) (n : ℕ) : ∀ {u : X → ℂ},
    IsPolyBounded W u → ∀ {y : ι → ℂ}, IsAdmissible W w y →
      ContDiffAt ℂ n (fun y ↦ ∑' x, (u x * amp w y x) • e x) y := by
  induction n with
  | zero =>
    intro u hu y hy
    exact contDiffAt_zero.mpr ⟨_, hy.eventually, fun y' hy' ↦
      (hasFDerivAt_sum hW hs he hw hu hy').continuousAt.continuousWithinAt⟩
  | succ n ih =>
    intro u hu y hy
    refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_, ⟨_, hy.eventually, fun y' hy' ↦
      hasFDerivAt_sum hW hs he hw hu hy'⟩, ?_⟩
    exact ContDiffAt.neg
      (ContDiffAt.sum fun c _ ↦ contDiffAt_const.smulRight (ih (hu.mul (hw c)) hy))

end Banach

/-! ### Vectors of `ℓ²` -/

open Classical in
/-- **The vector** `x ↦ u(x) e^{-Σ_c y_c w_c(x)}` of `ℓ²(X, ℂ)`, as a sum over the points of `X`. -/
def vec (w : ι → X → ℝ) (u : X → ℂ) (y : ι → ℂ) : ℓ²(X, ℂ) :=
  ∑' x, (u x * amp w y x) • lp.single 2 x (1 : ℂ)

/-- The coordinate at a point as a continuous functional. -/
def evalAt (x : X) : ℓ²(X, ℂ) →L[ℂ] ℂ :=
  lp.evalCLM ℂ (fun _ : X ↦ ℂ) 2 x

theorem evalAt_apply (x : X) (v : ℓ²(X, ℂ)) : evalAt x v = v x :=
  rfl

open Classical in
theorem evalAt_single (x x' : X) :
    evalAt x (lp.single 2 x' (1 : ℂ)) = if x' = x then 1 else 0 := by
  rw [evalAt_apply]
  by_cases h : x' = x
  · subst h
    simp
  · rw [lp.single_apply_ne 2 _ _ (Ne.symm h), ite_eq_right h]

variable (hW : ∀ x, 0 ≤ W x) (hs : ∀ r : ℝ, 0 < r → Summable fun x ↦ Real.exp (-(r * W x)))
include hW hs

open Classical in
omit hW hs in
theorem norm_single_le (x : X) : ‖lp.single (E := fun _ : X ↦ ℂ) 2 x (1 : ℂ)‖ ≤ 1 := by
  rw [lp.norm_single (by norm_num), norm_one]

/-- The coordinates of the vector. -/
theorem vec_apply {u : X → ℂ} (hu : IsPolyBounded W u) {y : ι → ℂ} (hy : IsAdmissible W w y)
    (x : X) : vec w u y x = u x * amp w y x := by
  classical
  have h1 := (summable_smul hW hs norm_single_le hu hy).hasSum.mapL (evalAt x)
  have h2 : HasSum (fun x' ↦ if x' = x then u x * amp w y x else 0) (u x * amp w y x) :=
    hasSum_ite_eq x (u x * amp w y x)
  refine h1.unique (h2.congr_fun fun x' ↦ ?_)
  rw [map_smul, evalAt_single]
  by_cases h : x' = x
  · simp [h]
  · simp [h]

/-- **The derivative of the vector** along a curve of parameters, in the norm of `ℓ²`. -/
theorem hasDerivAt_vec (hw : ∀ c, IsPolyBounded W fun x ↦ (w c x : ℂ)) {u : X → ℂ}
    (hu : IsPolyBounded W u) {y : ℝ → ι → ℂ} {a : ι → ℂ} {t : ℝ}
    (hy : IsAdmissible W w (y t)) (hya : ∀ c, HasDerivAt (fun s ↦ y s c) (a c) t) :
    HasDerivAt (fun s ↦ vec w u (y s)) (-∑ c, a c • vec w (fun x ↦ u x * w c x) (y t)) t := by
  classical
  exact hasDerivAt_sum hW hs norm_single_le hw hu hy hya

/-- **The vector is a smooth function of the complex parameters**, in the norm of `ℓ²`. -/
theorem contDiffAt_vec (hw : ∀ c, IsPolyBounded W fun x ↦ (w c x : ℂ)) {u : X → ℂ}
    (hu : IsPolyBounded W u) {y : ι → ℂ} (hy : IsAdmissible W w y) (n : ℕ) :
    ContDiffAt ℂ n (vec w u) y := by
  classical
  exact contDiffAt_sum hW hs norm_single_le hw n hu hy

/-- **The derivative of a scalar sum** along a curve of parameters. -/
theorem hasDerivAt_tsum (hw : ∀ c, IsPolyBounded W fun x ↦ (w c x : ℂ)) {u : X → ℂ}
    (hu : IsPolyBounded W u) {y : ℝ → ι → ℂ} {a : ι → ℂ} {t : ℝ}
    (hy : IsAdmissible W w (y t)) (hya : ∀ c, HasDerivAt (fun s ↦ y s c) (a c) t) :
    HasDerivAt (fun s ↦ ∑' x, u x * amp w (y s) x)
      (-∑ c, a c * ∑' x, u x * w c x * amp w (y t) x) t := by
  simpa using hasDerivAt_sum (e := fun _ ↦ (1 : ℂ)) hW hs (fun _ ↦ by simp) hw hu hy hya

/-- The scalar product of two vectors with the same exponentials. -/
theorem inner_vec {u v : X → ℂ} (hu : IsPolyBounded W u) (hv : IsPolyBounded W v) {y : ι → ℂ}
    (hy : IsAdmissible W w y) : ⟪vec w u y, vec w v y⟫_ℂ =
      ∑' x, starRingEnd ℂ (u x) * v x * (Real.exp (-∑ c, (2 * (y c).re) * w c x) : ℝ) := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  rw [vec_apply hW hs hu hy, vec_apply hW hs hv hy, RCLike.inner_apply, map_mul]
  have h1 : amp w y x * starRingEnd ℂ (amp w y x) =
      (Real.exp (-∑ c, (2 * (y c).re) * w c x) : ℝ) := by
    rw [mul_conj, normSq_eq_norm_sq, norm_amp, ← Real.exp_natCast_mul]
    congr 2
    rw [Nat.cast_ofNat, mul_neg, mul_sum]
    simp only [mul_assoc]
  rw [← h1]
  ring

end ExpFamily

end ManyBody

end

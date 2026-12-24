/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Holomorphic families of exponential vectors in `ℓ²`

Let `X` be a set with nonnegative functions `w_c`, `c ∈ ι`, on it, such that `e^{-r Σ_c w_c}` is
summable for all `r > 0`. For complex `y` with `Re y_c > 0` and a function `u` that is bounded by a
polynomial in `Σ_c w_c`, the function `x ↦ u(x) e^{-Σ_c y_c w_c(x)}` is a vector of `ℓ²(X, ℂ)`
(`ManyBody.ExpFamily.vec`). It depends on `y` holomorphically in the norm of `ℓ²`, with the
derivative `-w_c u e^{-Σ y w}` in the variable `y_c`
(`ManyBody.ExpFamily.hasDerivAt_vec`). For `X` a lattice and `w_c` quadratic these are the Gaussian
wave functions on the lattice.

The file states no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.ExpFamily.IsPolyBounded` — the admissible prefactors.
* `ManyBody.ExpFamily.vec` — the vector.
-/

open Filter Topology Complex Finset
open scoped InnerProductSpace lp ENNReal Classical

noncomputable section

namespace ManyBody

namespace ExpFamily

variable {X ι : Type*} [Fintype ι] {w : ι → X → ℝ}

/-- The function `u` is bounded by a polynomial in `Σ_c w_c`. -/
def IsPolyBounded (w : ι → X → ℝ) (u : X → ℂ) : Prop :=
  ∃ (C : ℝ) (n : ℕ), ∀ x, ‖u x‖ ≤ C * (1 + ∑ c, w c x) ^ n

/-- The exponential `e^{-Σ_c y_c w_c(x)}`. -/
def amp (w : ι → X → ℝ) (y : ι → ℂ) (x : X) : ℂ :=
  cexp (-∑ c, y c * w c x)

/-- **The vector** `x ↦ u(x) e^{-Σ_c y_c w_c(x)}` of `ℓ²(X, ℂ)`, as a sum over the points of `X`. -/
def vec (w : ι → X → ℝ) (u : X → ℂ) (y : ι → ℂ) : ℓ²(X, ℂ) :=
  ∑' x, (u x * amp w y x) • lp.single 2 x (1 : ℂ)

/-- The coordinate at a point as a continuous functional. -/
def evalAt (x : X) : ℓ²(X, ℂ) →L[ℂ] ℂ :=
  lp.evalCLM ℂ (fun _ : X ↦ ℂ) 2 x

theorem evalAt_apply (x : X) (v : ℓ²(X, ℂ)) : evalAt x v = v x :=
  rfl

theorem evalAt_single (x x' : X) :
    evalAt x (lp.single 2 x' (1 : ℂ)) = if x' = x then 1 else 0 := by
  rw [evalAt_apply]
  by_cases h : x' = x
  · subst h
    simp
  · rw [lp.single_apply_ne 2 _ _ (Ne.symm h), ite_eq_right h]

theorem isPolyBounded_one : IsPolyBounded w fun _ ↦ 1 :=
  ⟨1, 0, fun x ↦ by simp⟩

theorem IsPolyBounded.mul_weight (hw : ∀ c x, 0 ≤ w c x) {u : X → ℂ} (hu : IsPolyBounded w u)
    (c : ι) : IsPolyBounded w fun x ↦ u x * w c x := by
  obtain ⟨C, n, h⟩ := hu
  refine ⟨C, n + 1, fun x ↦ ?_⟩
  have h1 : w c x ≤ 1 + ∑ c, w c x :=
    (single_le_sum (f := fun c ↦ w c x) (fun c _ ↦ hw c x) (mem_univ c)).trans (by simp)
  rw [norm_mul, norm_real, Real.norm_of_nonneg (hw c x), pow_succ, ← mul_assoc]
  exact mul_le_mul (h x) h1 (hw c x) ((norm_nonneg _).trans (h x))

theorem norm_amp_le (hw : ∀ c x, 0 ≤ w c x) {r : ℝ} {y : ι → ℂ} (hy : ∀ c, r ≤ (y c).re) (x : X) :
    ‖amp w y x‖ ≤ Real.exp (-(r * ∑ c, w c x)) := by
  rw [amp, norm_exp, neg_re, re_sum, Real.exp_le_exp, neg_le_neg_iff, mul_sum]
  exact sum_le_sum fun c _ ↦ by
    rw [re_mul_ofReal]
    exact mul_le_mul_of_nonneg_right (hy c) (hw c x)

variable (hw : ∀ c x, 0 ≤ w c x) (hs : ∀ r : ℝ, 0 < r → Summable fun x ↦ Real.exp (-(r * ∑ c, w c x)))
include hw hs

/-- The majorant of the coefficients. -/
theorem summable_norm_mul_exp {u : X → ℂ} (hu : IsPolyBounded w u) {r : ℝ} (hr : 0 < r) :
    Summable fun x ↦ ‖u x‖ * Real.exp (-(r * ∑ c, w c x)) := by
  obtain ⟨C, n, h⟩ := hu
  have hC : 0 ≤ C ∨ IsEmpty X := by
    by_cases hX : IsEmpty X
    · exact .inr hX
    · rw [not_isEmpty_iff] at hX
      obtain ⟨x⟩ := hX
      have h1 : (0 : ℝ) < 1 + ∑ c, w c x :=
        add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun c _ ↦ hw c x)
      exact .inl (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h x)) (pow_pos h1 n))
  rcases hC with hC | hX
  swap
  · exact .of_finite
  set K : ℝ := C * (n.factorial / (r / 2) ^ n * Real.exp (r / 2)) with hK
  refine .of_nonneg_of_le (fun x ↦ by positivity) (fun x ↦ ?_)
    ((hs (r / 2) (half_pos hr)).mul_left K)
  set s := ∑ c, w c x
  have hs0 : 0 ≤ s := sum_nonneg fun c _ ↦ hw c x
  have h1 : (1 + s) ^ n ≤ n.factorial / (r / 2) ^ n * Real.exp (r / 2 * (1 + s)) := by
    have h2 := Real.pow_div_factorial_le_exp (r / 2 * (1 + s)) (by positivity) n
    rw [mul_pow, div_le_iff₀ (by positivity)] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  calc ‖u x‖ * Real.exp (-(r * s))
      ≤ C * (n.factorial / (r / 2) ^ n * Real.exp (r / 2 * (1 + s))) * Real.exp (-(r * s)) :=
        mul_le_mul_of_nonneg_right ((h x).trans (mul_le_mul_of_nonneg_left h1 hC))
          (Real.exp_pos _).le
    _ = K * Real.exp (-(r / 2 * s)) := by
        have h3 : Real.exp (r / 2 * (1 + s)) * Real.exp (-(r * s)) =
            Real.exp (r / 2) * Real.exp (-(r / 2 * s)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        rw [hK]
        linear_combination C * (n.factorial / (r / 2) ^ n) * h3

omit hs hw [Fintype ι] in
theorem exists_pos_lt [Finite ι] {y : ι → ℂ} (hy : ∀ c, 0 < (y c).re) :
    ∃ r : ℝ, 0 < r ∧ ∀ c, r < (y c).re := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, fun c ↦ isEmptyElim c⟩
  · obtain ⟨c, hc⟩ := Finite.exists_min fun c ↦ (y c).re
    exact ⟨(y c).re / 2, half_pos (hy c), fun d ↦ (half_lt_self (hy c)).trans_le (hc d)⟩

theorem summable_coeff_norm {u : X → ℂ} (hu : IsPolyBounded w u) {y : ι → ℂ}
    (hy : ∀ c, 0 < (y c).re) : Summable fun x ↦ ‖u x * amp w y x‖ := by
  obtain ⟨r, hr, h⟩ := exists_pos_lt hy
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) (summable_norm_mul_exp hw hs hu hr)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_amp_le hw (fun c ↦ (h c).le) x) (norm_nonneg _)

theorem summable_vec {u : X → ℂ} (hu : IsPolyBounded w u) {y : ι → ℂ} (hy : ∀ c, 0 < (y c).re) :
    Summable fun x ↦ (u x * amp w y x) • lp.single (E := fun _ : X ↦ ℂ) 2 x (1 : ℂ) :=
  .of_norm (by simpa [norm_smul, lp.norm_single] using summable_coeff_norm hw hs hu hy)

/-- The coordinates of the vector. -/
theorem vec_apply {u : X → ℂ} (hu : IsPolyBounded w u) {y : ι → ℂ} (hy : ∀ c, 0 < (y c).re)
    (x : X) : vec w u y x = u x * amp w y x := by
  have h1 := (summable_vec hw hs hu hy).hasSum.mapL (evalAt x)
  have h2 : HasSum (fun x' ↦ if x' = x then u x * amp w y x else 0) (u x * amp w y x) :=
    hasSum_ite_eq x (u x * amp w y x)
  refine h1.unique (h2.congr_fun fun x' ↦ ?_)
  rw [map_smul, evalAt_single]
  by_cases h : x' = x
  · simp [h]
  · simp [h]

/-- **The derivative of the vector** along a curve `y(t)` of parameters, in the norm of `ℓ²`. -/
theorem hasDerivAt_vec {u : X → ℂ} (hu : IsPolyBounded w u) {y : ℝ → ι → ℂ} {a : ι → ℂ} {t : ℝ}
    (hy : ∀ c, 0 < (y t c).re) (hya : HasDerivAt y a t) :
    HasDerivAt (fun s ↦ vec w u (y s)) (-∑ c, a c • vec w (fun x ↦ u x * w c x) (y t)) t := by
  obtain ⟨r, hr, h⟩ := exists_pos_lt hy
  let S : Set (ι → ℂ) := {y | ∀ c, r < (y c).re}
  have hSe : S = ⋂ c, {y | r < (y c).re} := by ext; simp [S]
  have hSo : IsOpen S := by
    rw [hSe]
    exact isOpen_iInter_of_finite fun c ↦
      isOpen_lt continuous_const (continuous_re.comp (continuous_apply c))
  have hSc : IsPreconnected S := by
    refine Convex.isPreconnected ?_
    rw [hSe]
    exact convex_iInter fun c ↦ (convex_halfSpace_re_gt r).is_linear_preimage
      (f := fun y : ι → ℂ ↦ y c) ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  let l : X → (ι → ℂ) →L[ℂ] ℂ := fun x ↦ -∑ c, (w c x : ℂ) • ContinuousLinearMap.proj c
  have hl : ∀ x b, l x b = -∑ c, b c * w c x := fun x b ↦ by
    simp [l, mul_comm]
  have hln : ∀ x, ‖l x‖ ≤ ∑ c, w c x := fun x ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (sum_nonneg fun c _ ↦ hw c x) fun b ↦ ?_
    rw [hl, norm_neg, sum_mul]
    refine norm_sum_le_of_le _ fun c _ ↦ ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg (hw c x), mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm b c) (hw c x)
  let f' : X → (ι → ℂ) → (ι → ℂ) →L[ℂ] ℓ²(X, ℂ) := fun x y ↦
    ((u x * amp w y x) • l x).smulRight (lp.single 2 x (1 : ℂ))
  have hf : ∀ x y, HasFDerivAt
      (fun y ↦ (u x * amp w y x) • lp.single (E := fun _ : X ↦ ℂ) 2 x (1 : ℂ)) (f' x y) y := by
    intro x y
    have h1 : HasFDerivAt (fun y ↦ amp w y x) (amp w y x • l x) y := by
      have h2 := (l x).hasFDerivAt (x := y)
      have h3 := HasFDerivAt.cexp h2
      simp only [hl] at h3
      exact h3
    have h2 := (h1.const_mul (u x)).smul_const (lp.single (E := fun _ : X ↦ ℂ) 2 x (1 : ℂ))
    rwa [smul_smul] at h2
  have hu1 : Summable fun x ↦ ‖u x‖ * (∑ c, w c x) * Real.exp (-(r * ∑ c, w c x)) := by
    have h1 := summable_sum fun c (_ : c ∈ univ) ↦
      summable_norm_mul_exp hw hs (hu.mul_weight hw c) hr
    refine h1.congr fun x ↦ ?_
    simp only [norm_mul, norm_real, Real.norm_of_nonneg (hw _ x)]
    rw [← sum_mul, ← mul_sum]
  have hf' : ∀ x, ∀ y ∈ S, ‖f' x y‖ ≤ ‖u x‖ * (∑ c, w c x) * Real.exp (-(r * ∑ c, w c x)) := by
    intro x y hy
    rw [ContinuousLinearMap.norm_smulRight_apply, lp.norm_single (by norm_num), norm_one, mul_one,
      norm_smul, norm_mul, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [mul_comm]
    exact mul_le_mul (hln x) (norm_amp_le hw (fun c ↦ (hy c).le) x) (norm_nonneg _)
      (sum_nonneg fun c _ ↦ hw c x)
  have key := hasFDerivAt_tsum_of_isPreconnected hu1 hSo hSc (fun x y _ ↦ hf x y) hf'
    (x₀ := y t) (fun c ↦ h c) (summable_vec hw hs hu hy) (x := y t) fun c ↦ h c
  have key1 := (key.restrictScalars ℝ).comp_hasDerivAt t hya
  refine key1.congr_deriv ?_
  have hsf : Summable fun x ↦ f' x (y t) :=
    .of_norm_bounded hu1 fun x ↦ hf' x (y t) fun c ↦ h c
  have h1 : ∀ x₀, HasSum (fun x ↦ evalAt x₀ (f' x (y t) a)) (evalAt x₀ ((∑' x, f' x (y t)) a)) :=
    fun x₀ ↦ (hsf.hasSum.mapL (ContinuousLinearMap.apply ℂ ℓ²(X, ℂ) a)).mapL (evalAt x₀)
  refine lp.ext (funext fun x₀ ↦ (h1 x₀).unique ?_)
  rw [← evalAt_apply]
  have h2 : evalAt x₀ (-∑ c, a c • vec w (fun x ↦ u x * w c x) (y t)) =
      u x₀ * amp w (y t) x₀ * l x₀ a := by
    rw [map_neg, map_sum, hl, mul_neg, mul_sum]
    refine congrArg _ (sum_congr rfl fun c _ ↦ ?_)
    rw [map_smul, evalAt_apply, vec_apply hw hs (hu.mul_weight hw c) hy, smul_eq_mul]
    ring
  rw [h2]
  refine (hasSum_ite_eq x₀ (u x₀ * amp w (y t) x₀ * l x₀ a)).congr_fun fun x ↦ ?_
  have h3 : f' x (y t) a = (u x * amp w (y t) x * l x a) • lp.single 2 x (1 : ℂ) := rfl
  rw [h3, map_smul, evalAt_single]
  by_cases hx : x = x₀
  · simp [hx]
  · simp [hx]

end ExpFamily

end ManyBody

end

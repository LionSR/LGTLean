/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.PinnedOffset

/-!
# Two cosines are positively correlated under the integer Gaussian

Let `A` be a positive definite real matrix on `ℝ^ι`, `ι` finite, and let `mean A f` be the mean of
`f` under the law on `ℤ^ι` proportional to `exp (-π k·Ak)`. For `x ∈ ℝ^ι` put
`cosProbe x k = cos (2π k·x)` and `sinProbe x k = sin (2π k·x)`. We prove for all real vectors `x`
and `y`

`E[cos_x]² E[cos_y]² ≤ E[cos_x cos_y]² - E[sin_x sin_y]²`, and hence
`E[cos_x] E[cos_y] ≤ E[cos_x cos_y]`.

By Poisson summation `E[cos_x]` is the quotient `f(x)` of the Gaussian sums with precision `A⁻¹`
displaced by `x` and centred; in particular it is positive. The first inequality is
`f(x)² f(y)² ≤ f(x+y) f(x-y)` (`ManyBody.IntegerGaussian.subgroupRatio_mul_sq_le`), combined with
the addition formulas for the cosine.

These are equations (4d) and (4e) of Regev and Stephens-Davidowitz, arXiv:1502.04796v3, Corollary
2.2. The statements mention no gauge field; they are kept here while the choice of real or complex
character means is unsettled.

## Main definitions

* `ManyBody.IntegerGaussian.mean`: the mean under the integer Gaussian.

## Main results

* `ManyBody.IntegerGaussian.mean_cosProbe`: the mean of a cosine as a quotient of Gaussian sums.
* `ManyBody.IntegerGaussian.mean_cosProbe_mul_sq_le`,
  `ManyBody.IntegerGaussian.mean_cosProbe_mul_le`: the two inequalities.
-/

open Matrix
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

/-- The mean of a real function `f` on `ℤ^ι` under the integer Gaussian with weight
`exp (-π k·Ak)`. -/
def mean (A : Matrix ι ι ℝ) (f : (ι → ℤ) → ℝ) : ℝ :=
  (∑' k, f k * wt A k) / mass A

/-- The function `k ↦ cos (2π k·x)`; see arXiv:1502.04796v3, lines 518–522. -/
def cosProbe (x : ι → ℝ) (k : ι → ℤ) := Real.cos (2 * π * (embed k ⬝ᵥ x))

/-- The function `k ↦ sin (2π k·x)`. -/
def sinProbe (x : ι → ℝ) (k : ι → ℤ) := Real.sin (2 * π * (embed k ⬝ᵥ x))

private theorem sum_cosProbe [DecidableEq ι] (hA : A.PosDef) (x : ι → ℝ) :
    (∑' k, cosProbe x k * wt A k) = (√A.det)⁻¹ * subgroupMass ⊤ A⁻¹ x := by
  have hs : Summable fun k ↦ (wt A k : ℂ) * mode x k := by
    refine Summable.of_norm_bounded (summable_wt hA) fun k ↦ ?_
    rw [norm_mul, mode, char_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (wt_pos _ _)]
  have he := congrArg Complex.re (poisson_center hA x)
  rw [Complex.re_tsum hs, Complex.ofReal_re, ← subgroupMass_top, subgroupMass_neg] at he
  refine Eq.trans (tsum_congr fun k ↦ ?_) he
  rw [mode, char_reduce, Complex.re_ofReal_mul]
  have hp : (2 * (π : ℂ) * Complex.I * ↑(embed k ⬝ᵥ x)) =
      ↑(2 * π * (embed k ⬝ᵥ x) : ℝ) * Complex.I := by push_cast; ring
  rw [hp, Complex.exp_ofReal_mul_I_re, cosProbe, mul_comm]

/-- The mean of `cos (2π k·x)` under the integer Gaussian of precision `A` is the quotient of the
Gaussian sums over `ℤ^ι` with precision `A⁻¹` and displacements `x` and `0`. Poisson summation in
the proof of arXiv:1502.04796v3, lines 527–536. -/
theorem mean_cosProbe [DecidableEq ι] (hA : A.PosDef) (x : ι → ℝ) :
    mean A (cosProbe x) = subgroupRatio ⊤ A⁻¹ x := by
  have h0 := sum_cosProbe hA 0
  simp only [cosProbe, dotProduct_zero, mul_zero, Real.cos_zero, one_mul] at h0
  rw [mean, sum_cosProbe hA, mass, h0, subgroupRatio]
  exact mul_div_mul_left _ _ (inv_pos.mpr (Real.sqrt_pos.mpr hA.det_pos)).ne'

private theorem summable_probe_pair (hA : A.PosDef) {f g : (ι → ℤ) → ℝ}
    (hf : ∀ k, |f k| ≤ 1) (hg : ∀ k, |g k| ≤ 1) :
    Summable fun k ↦ (f * g) k * wt A k := by
  refine Summable.of_norm_bounded (summable_wt hA) fun k ↦ ?_
  rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (wt_pos A k)]
  exact mul_le_of_le_one_left (wt_pos _ _).le
    ((mul_le_of_le_one_left (abs_nonneg _) (hf k)).trans (hg k))

/-- The addition formulas for `cos (2π k·(x ± y))`, averaged over the integer Gaussian; see
arXiv:1502.04796v3, lines 527–536. -/
theorem mean_cosProbe_add_sub (hA : A.PosDef) (x y : ι → ℝ) :
    mean A (cosProbe (x + y)) =
      mean A (cosProbe x * cosProbe y) - mean A (sinProbe x * sinProbe y) ∧
    mean A (cosProbe (x - y)) =
      mean A (cosProbe x * cosProbe y) + mean A (sinProbe x * sinProbe y) := by
  have hc := summable_probe_pair (f := cosProbe x) (g := cosProbe y) hA
    (fun _ ↦ Real.abs_cos_le_one _) (fun _ ↦ Real.abs_cos_le_one _)
  have hs := summable_probe_pair (f := sinProbe x) (g := sinProbe y) hA
    (fun _ ↦ Real.abs_sin_le_one _) (fun _ ↦ Real.abs_sin_le_one _)
  unfold mean
  constructor
  · rw [← sub_div, ← hc.tsum_sub hs]
    simp only [cosProbe, sinProbe, dotProduct_add, mul_add, Real.cos_add, sub_mul, Pi.mul_apply]
  · rw [← add_div, ← hc.tsum_add hs]
    simp only [cosProbe, sinProbe, dotProduct_sub, mul_sub, Real.cos_sub, add_mul, Pi.mul_apply]

/-- Equation (4d) of arXiv:1502.04796v3:
`E[cos_x]² E[cos_y]² ≤ E[cos_x cos_y]² - E[sin_x sin_y]²`. -/
theorem mean_cosProbe_mul_sq_le (hA : A.PosDef) (x y : ι → ℝ) :
    mean A (cosProbe x) ^ 2 * mean A (cosProbe y) ^ 2 ≤
      mean A (cosProbe x * cosProbe y) ^ 2 - mean A (sinProbe x * sinProbe y) ^ 2 := by
  classical
  have h := subgroupRatio_mul_sq_le ⊤ hA.inv x y
  simp only [← mean_cosProbe hA] at h
  obtain ⟨hp, hm⟩ := mean_cosProbe_add_sub hA x y
  rw [sq_sub_sq, ← hp, ← hm, mul_comm (mean A (cosProbe (x - y)))]
  exact h

/-- Equation (4e) of arXiv:1502.04796v3: `E[cos_x] E[cos_y] ≤ E[cos_x cos_y]` for all real vectors
`x`, `y` and every positive definite precision. -/
theorem mean_cosProbe_mul_le (hA : A.PosDef) (x y : ι → ℝ) :
    mean A (cosProbe x) * mean A (cosProbe y) ≤ mean A (cosProbe x * cosProbe y) := by
  classical
  have h := subgroupRatio_mul_le ⊤ hA.inv x y
  simp only [← mean_cosProbe hA] at h
  obtain ⟨hp, hm⟩ := mean_cosProbe_add_sub hA x y
  rw [hp, hm] at h
  exact h.trans_eq (by ring)

end ManyBody.IntegerGaussian

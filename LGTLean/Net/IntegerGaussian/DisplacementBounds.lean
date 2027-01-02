/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Trigonometric
import LGTLean.Net.IntegerGaussian.Translations

/-!
# Lower and upper bounds for the normalized displaced Gaussian sum

Let `A` be a positive definite real matrix on `ℝ^ι`, `ι` finite, `M` a subgroup of `ℤ^ι`, and
`subgroupRatio M A x` the quotient of `∑_{k ∈ M} exp (-π (k-x)·A(k-x))` by its value at `x = 0`.
This quotient increases with `M` (`ManyBody.IntegerGaussian.subgroupRatio_mono`). Comparing with
`M = 0` and with `M = ℤ^ι` we obtain

`exp (-π x·Ax) ≤ subgroupRatio M A x ≤ E[cos (2π k·x)] ≤ 1`,

where the mean is taken under the integer Gaussian on `ℤ^ι` with precision `A⁻¹`; the identity for
`M = ℤ^ι` is Poisson summation. The mean is strictly less than one unless `x` is an integer
vector.

See Regev and Stephens-Davidowitz, arXiv:1502.04796v3, lines 527–536 and 954–971.

## Main results

* `ManyBody.IntegerGaussian.exp_le_subgroupRatio`,
  `ManyBody.IntegerGaussian.subgroupRatio_le_mean`,
  `ManyBody.IntegerGaussian.subgroupRatio_le_one`: the three bounds.
* `ManyBody.IntegerGaussian.mean_cosProbe_lt_one`: the strict inequality.
-/

open Matrix
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (M : AddSubgroup (ι → ℤ))

/-- The normalized displaced sum over `M` is invariant under translations of the displacement by
`M`. -/
theorem subgroupRatio_add_embed (A : Matrix ι ι ℝ) (x : ι → ℝ) (a : M) :
    subgroupRatio M A (x + embed a.val) = subgroupRatio M A x := by
  apply congrArg (· / subgroupMass M A 0)
  unfold subgroupMass
  rw [← (Equiv.addRight a).tsum_eq (fun k : M ↦ offset A (x + embed a.val) k)]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.coe_addRight, AddSubgroup.coe_add, embed_add, offset, add_sub_add_right_eq_sub]

/-- For the trivial group the normalized displaced sum is `exp (-π x·Ax)`. -/
theorem subgroupRatio_bot (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    subgroupRatio ⊥ A x = Real.exp (-π * (x ⬝ᵥ A *ᵥ x)) := by
  have he (y : ι → ℝ) : subgroupMass ⊥ A y = offset A y 0 := by
    exact tsum_eq_single 0 fun k hk ↦ (hk (Subtype.ext (AddSubgroup.mem_bot.mp k.property))).elim
  have h0 : embed (0 : ι → ℤ) = 0 := by ext; simp [embed]
  simp only [subgroupRatio, he, offset, h0, zero_sub, mulVec_neg, neg_dotProduct,
    dotProduct_neg, neg_neg, zero_dotProduct, mul_zero, Real.exp_zero, div_one]

/-- For every subgroup `M`, `exp (-π x·Ax) ≤ subgroupRatio M A x`. Comparison with the trivial
group as in arXiv:1502.04796v3, lines 954–971. -/
theorem exp_le_subgroupRatio (hA : A.PosDef) (x : ι → ℝ) :
    Real.exp (-π * (x ⬝ᵥ A *ᵥ x)) ≤ subgroupRatio M A x := by
  rw [← subgroupRatio_bot]
  exact subgroupRatio_mono hA bot_le x

/-- For every subgroup `M`, `subgroupRatio M A x` is at most the mean of `cos (2π k·x)` under the
integer Gaussian on `ℤ^ι` with precision `A⁻¹`. -/
theorem subgroupRatio_le_mean [DecidableEq ι] (hA : A.PosDef) (x : ι → ℝ) :
    subgroupRatio M A x ≤ mean A⁻¹ (cosProbe x) := by
  rw [mean_cosProbe hA.inv, nonsing_inv_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]
  exact subgroupRatio_mono hA le_top x

private theorem summable_cosProbe (hA : A.PosDef) (x : ι → ℝ) :
    Summable fun k ↦ cosProbe x k * wt A k := by
  refine Summable.of_norm_bounded (summable_wt hA) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wt_pos _ _)]
  exact mul_le_of_le_one_left (wt_pos _ _).le (Real.abs_cos_le_one _)

/-- The mean of a cosine is at most one. -/
theorem mean_cosProbe_le_one (hA : A.PosDef) (x : ι → ℝ) : mean A (cosProbe x) ≤ 1 := by
  rw [mean, div_le_one (mass_pos hA)]
  exact (summable_cosProbe hA x).tsum_le_tsum (fun k ↦
    mul_le_of_le_one_left (wt_pos A k).le (Real.cos_le_one _)) (summable_wt hA)

/-- For every subgroup `M`, `subgroupRatio M A x ≤ 1`: the displaced sum is largest at zero
displacement. Compare the cosine average in arXiv:1502.04796v3, lines 527–536. -/
theorem subgroupRatio_le_one (hA : A.PosDef) (x : ι → ℝ) :
    subgroupRatio M A x ≤ 1 := by
  classical
  exact (subgroupRatio_le_mean M hA x).trans (mean_cosProbe_le_one hA.inv x)

/-- If some coordinate of `x` is not an integer, the mean of `cos (2π k·x)` under the integer
Gaussian is strictly less than one. -/
theorem mean_cosProbe_lt_one (hA : A.PosDef) {x : ι → ℝ}
    (hx : ∃ i, ∀ n : ℤ, (n : ℝ) ≠ x i) : mean A (cosProbe x) < 1 := by
  classical
  obtain ⟨i, hi⟩ := hx
  let k : ι → ℤ := Pi.single i 1
  have he : embed k = Pi.single i (1 : ℝ) := by
    ext j
    by_cases hj : j = i <;> simp [embed, k, hj]
  have hc : cosProbe x k < 1 := by
    rw [cosProbe, he, single_dotProduct, one_mul]
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h ↦ ?_
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp h
    rw [mul_comm (n : ℝ)] at hn
    exact hi n (mul_left_cancel₀ (by positivity : 2 * π ≠ 0) hn)
  rw [mean, div_lt_one (mass_pos hA)]
  exact (summable_cosProbe hA x).tsum_lt_tsum (i := k) (fun n ↦
    mul_le_of_le_one_left (wt_pos A n).le (Real.cos_le_one _))
    (mul_lt_of_lt_one_left (wt_pos A k) hc) (summable_wt hA)

end ManyBody.IntegerGaussian

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Trigonometric
import LGTLean.Net.IntegerGaussian.Translations

/-!
# Displaced partition sums between two elementary bounds

The smallest and largest groups of configurations give the two
comparisons. The first has a single term. The second is a cosine
average by Poisson summation. See Regev and Stephens-Davidowitz,
arXiv:1502.04796v3, lines 527–536 and 954–971.

This moves to QICLean with `Parity` once the unsettled interface
between constrained and unconstrained displacement sums is fixed.
-/

open Matrix
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (M : AddSubgroup (ι → ℤ))

theorem subgroupRatio_add_embed (A : Matrix ι ι ℝ) (x : ι → ℝ) (a : M) :
    subgroupRatio M A (x + embed a.val) = subgroupRatio M A x := by
  apply congrArg (· / subgroupMass M A 0)
  unfold subgroupMass
  rw [← (Equiv.addRight a).tsum_eq (fun k : M ↦ offset A (x + embed a.val) k)]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.coe_addRight, AddSubgroup.coe_add, embed_add, offset, add_sub_add_right_eq_sub]

theorem subgroupRatio_bot (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    subgroupRatio ⊥ A x = Real.exp (-π * (x ⬝ᵥ A *ᵥ x)) := by
  have he (y : ι → ℝ) : subgroupMass ⊥ A y = offset A y 0 := by
    exact tsum_eq_single 0 fun k hk ↦ (hk (Subtype.ext (AddSubgroup.mem_bot.mp k.property))).elim
  have h0 : embed (0 : ι → ℤ) = 0 := by ext; simp [embed]
  simp only [subgroupRatio, he, offset, h0, zero_sub, mulVec_neg, neg_dotProduct,
    dotProduct_neg, neg_neg, zero_dotProduct, mul_zero, Real.exp_zero, div_one]

/-- Comparison with the group consisting of zero alone.
See arXiv:1502.04796v3, lines 954–971. -/
theorem exp_le_subgroupRatio (hA : A.PosDef) (x : ι → ℝ) :
    Real.exp (-π * (x ⬝ᵥ A *ᵥ x)) ≤ subgroupRatio M A x := by
  rw [← subgroupRatio_bot]
  exact subgroupRatio_mono hA bot_le x

theorem subgroupRatio_le_mean [DecidableEq ι] (hA : A.PosDef) (x : ι → ℝ) :
    subgroupRatio M A x ≤ mean A⁻¹ (cosProbe x) := by
  rw [mean_cosProbe hA.inv, nonsing_inv_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]
  exact subgroupRatio_mono hA le_top x

private theorem summable_cosProbe (hA : A.PosDef) (x : ι → ℝ) :
    Summable fun k ↦ cosProbe x k * wt A k := by
  refine Summable.of_norm_bounded (summable_wt hA) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wt_pos _ _)]
  exact mul_le_of_le_one_left (wt_pos _ _).le (Real.abs_cos_le_one _)

theorem mean_cosProbe_le_one (hA : A.PosDef) (x : ι → ℝ) : mean A (cosProbe x) ≤ 1 := by
  rw [mean, div_le_one (mass_pos hA)]
  exact (summable_cosProbe hA x).tsum_le_tsum (fun k ↦
    mul_le_of_le_one_left (wt_pos A k).le (Real.cos_le_one _)) (summable_wt hA)

/-- Comparison with unrestricted integer fields, using the dual
cosine average in arXiv:1502.04796v3, lines 527–536. -/
theorem subgroupRatio_le_one (hA : A.PosDef) (x : ι → ℝ) :
    subgroupRatio M A x ≤ 1 := by
  classical
  exact (subgroupRatio_le_mean M hA x).trans (mean_cosProbe_le_one hA.inv x)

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

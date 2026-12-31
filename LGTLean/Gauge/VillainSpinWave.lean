/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.VillainWilson

/-!
# A spin-wave estimate from real link fields

For any real link field `y`, complete the square on the integer sheets
spanning a fixed Wilson current. The first factor is an explicit
exponential in `y`. The second is a normalized partition sum over the
closed sheets. Releasing the boundary constraint gives an upper bound
on this second factor by a cosine average over all integer face fields.

For the optimal test the first factor is the Gaussian spin-wave
expectation. Compare Garban and Sepúlveda, arXiv:2107.04021v2,
lines 1895–1901. We work in a finite complex and give the comparison
for every test field. No asymptotics of the four-dimensional Green
function or of the correction at low temperature are asserted.
-/

open Matrix ManyBody.IntegerGaussian
open scoped Real

noncomputable section

namespace LGT.Villain

variable {E F : Type*} [Fintype E] [Fintype F] (D : Matrix E F ℤ)
    {A : Matrix F F ℝ}

private theorem displaced_weight (hA : A.PosDef) (z : F → ℤ)
    {y : E → ℝ} {d : F → ℝ} (hd : A *ᵥ d = (realBoundary D)ᵀ *ᵥ y)
    (k : closedSheets D) :
    offset A (embed z) k =
      Real.exp (-π * (2 * (embed (D *ᵥ z) ⬝ᵥ y) - d ⬝ᵥ A *ᵥ d)) *
        offset A (embed z - d) k := by
  let v := embed k.val - embed z
  have he : v ⬝ᵥ A *ᵥ d = -(embed (D *ᵥ z) ⬝ᵥ y) := by
    have hz : embed (0 : E → ℤ) = 0 := by ext; simp [embed]
    rw [hd, dotProduct_mulVec, vecMul_transpose]
    unfold v
    rw [mulVec_sub, realBoundary_embed, realBoundary_embed,
      (mem_closedSheets D).mp k.property, hz, zero_sub, neg_dotProduct]
  rw [offset, offset, ← Real.exp_add, sub_sub_eq_add_sub, add_sub_right_comm]
  change Real.exp (-π * (v ⬝ᵥ A *ᵥ v)) =
    Real.exp (-π * (2 * (embed (D *ᵥ z) ⬝ᵥ y) - d ⬝ᵥ A *ᵥ d) +
      -π * ((v + d) ⬝ᵥ A *ᵥ (v + d)))
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, swap hA d v, he]
  congr 1
  ring

/-- Completion of the square before choosing the spin-wave
projection. The test condition says that `A d` is the curl of `y`.
Compare the decomposition in arXiv:2107.04021v2, lines 1895–1901. -/
theorem wilson_factor (hA : A.PosDef) (z : F → ℤ)
    {y : E → ℝ} {d : F → ℝ} (hd : A *ᵥ d = (realBoundary D)ᵀ *ᵥ y) :
    wilson D A (D *ᵥ z) =
      Real.exp (-π * (2 * (embed (D *ᵥ z) ⬝ᵥ y) - d ⬝ᵥ A *ᵥ d)) *
        subgroupRatio (closedSheets D) A (embed z - d) := by
  rw [wilson_boundary D hA]
  unfold subgroupRatio
  rw [← mul_div_assoc]
  apply congrArg (· / subgroupMass (closedSheets D) A 0)
  unfold subgroupMass
  simp_rw [displaced_weight D hA z hd, tsum_mul_left]

omit [Fintype E] in
private theorem ratio_le_cosine [DecidableEq F] (hA : A.PosDef) (z : F → ℤ) (d : F → ℝ) :
    subgroupRatio (closedSheets D) A (embed z - d) ≤ mean A⁻¹ (cosProbe d) := by
  refine (subgroupRatio_mono hA le_top _).trans ?_
  rw [sub_eq_neg_add, subgroupRatio_add_embed ⊤ A (-d) ⟨z, AddSubgroup.mem_top z⟩,
    subgroupRatio, subgroupMass_neg]
  exact subgroupRatio_le_mean ⊤ hA d

/-- A finite spin-wave bound retaining an explicit correction from
the integer nature of the sheets. For a test with a nonintegral face
coordinate this factor is strictly smaller than one. The comparison
uses arXiv:1502.04796v3, lines 527–536 and 954–971. -/
theorem wilson_le_exp_mul_cosine [DecidableEq F] (hA : A.PosDef) (J : E → ℤ)
    {y : E → ℝ} {d : F → ℝ} (hd : A *ᵥ d = (realBoundary D)ᵀ *ᵥ y) :
    wilson D A J ≤ Real.exp (-π * (2 * (embed J ⬝ᵥ y) - d ⬝ᵥ A *ᵥ d)) *
      mean A⁻¹ (cosProbe d) := by
  by_cases h : ∃ z, D *ᵥ z = J
  · obtain ⟨z, rfl⟩ := h
    rw [wilson_factor D hA z hd]
    exact mul_le_mul_of_nonneg_left (ratio_le_cosine D hA z d) (Real.exp_pos _).le
  · rw [wilson_eq_zero D hA h, mean_cosProbe hA.inv]
    exact (mul_pos (Real.exp_pos _) (subgroupRatio_pos _ hA.inv.inv _)).le

/-- The Gaussian bound for any real link field. When the current
is not an integral boundary the left hand side vanishes. -/
theorem wilson_le_exp (hA : A.PosDef) (J : E → ℤ)
    {y : E → ℝ} {d : F → ℝ} (hd : A *ᵥ d = (realBoundary D)ᵀ *ᵥ y) :
    wilson D A J ≤ Real.exp (-π * (2 * (embed J ⬝ᵥ y) - d ⬝ᵥ A *ᵥ d)) := by
  classical
  exact (wilson_le_exp_mul_cosine D hA J hd).trans
    (mul_le_of_le_one_right (Real.exp_pos _).le (mean_cosProbe_le_one hA.inv d))

theorem wilson_lt_exp (hA : A.PosDef) (J : E → ℤ)
    {y : E → ℝ} {d : F → ℝ} (hd : A *ᵥ d = (realBoundary D)ᵀ *ᵥ y)
    (h : ∃ i, ∀ n : ℤ, (n : ℝ) ≠ d i) :
    wilson D A J < Real.exp (-π * (2 * (embed J ⬝ᵥ y) - d ⬝ᵥ A *ᵥ d)) := by
  classical
  exact lt_of_le_of_lt (wilson_le_exp_mul_cosine D hA J hd)
    (mul_lt_of_lt_one_right (Real.exp_pos _) (mean_cosProbe_lt_one hA.inv h))

end LGT.Villain

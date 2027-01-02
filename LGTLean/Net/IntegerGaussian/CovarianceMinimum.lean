/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.SecondVariation
import LGTLean.Net.IntegerGaussian.Subgroups
import LGTLean.Net.IntegerGaussian.Translations

/-!
# The variance of a linear function is minimal for the centred integer Gaussian

Let `A` be a positive definite real matrix on `ℝ^ι`, `ι` finite, and `M` a subgroup of `ℤ^ι`. For
`x ∈ ℝ^ι` let `offsetMean M A x f` be the mean of `f` under the law on `M` proportional to
`exp (-π (k-x)·A(k-x))`. For every real vector `u` we prove

`E_0[(k·u)²] ≤ E_x[(k·u)²] - E_x[k·u]²`.

At `x = 0` the mean of `k·u` is zero, so that the left side is the variance at zero displacement.
Writing `u = 2π A y`, the tilt by `exp (t k·u)` changes the displacement `x` into `x + t y`, up to
a constant factor. The inequality `ρ(x)² ρ(ty)² ≤ ρ(0)² ρ(x+ty) ρ(x-ty)` for the displaced sums
`ρ` (`ManyBody.IntegerGaussian.subgroupMass_mul_sq_le`) is then the hypothesis of the comparison
of variances `ManyBody.IntegerGaussian.tiltedVariance_le_of_mul`.

This is the quadratic form version of Regev and Stephens-Davidowitz, arXiv:1502.04796v3, Corollary
3.2. The statements mention no gauge field; they are kept here while the interface for the tilt
and displacement is unsettled.

## Main definitions

* `ManyBody.IntegerGaussian.offsetMean`: the mean under the displaced Gaussian on a subgroup.

## Main results

* `ManyBody.IntegerGaussian.offsetMean_sq_le_variance`: the inequality above.
-/

open Matrix
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (M : AddSubgroup (ι → ℤ))

/-- For positive definite `A` every real vector `u` is of the form `2π A y`. -/
theorem exists_gaussian_direction (hA : A.PosDef) (u : ι → ℝ) :
    ∃ y : ι → ℝ, (2 * π) • (A *ᵥ y) = u := by
  classical
  refine ⟨A⁻¹ *ᵥ ((2 * π)⁻¹ • u), ?_⟩
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), one_mulVec,
    smul_inv_smul₀ (by positivity)]

/-- Completion of the square: multiplying the Gaussian weight displaced by `x` with
`exp (2πt k·Ay)` gives the weight displaced by `x + t y`, up to a factor that does not depend on
`k`. -/
theorem tilt_eq_offset (hA : A.PosDef) (x y : ι → ℝ) (t : ℝ) (k : ι → ℤ) :
    offset A x k * Real.exp (t * (embed k ⬝ᵥ ((2 * π) • (A *ᵥ y)))) =
      Real.exp (π * (t ^ 2 * (y ⬝ᵥ A *ᵥ y) + 2 * t * (x ⬝ᵥ A *ᵥ y))) *
        offset A (x + t • y) k := by
  rw [offset, offset, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, mulVec_sub,
    mulVec_add, mulVec_smul, dotProduct_add, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, swap hA y x, swap hA y (embed k), swap hA x (embed k)]
  ring

/-- Linear functions have exponential moments of every order under the displaced weight on a
subgroup; see arXiv:1502.04796v3, lines 555–603. -/
theorem hasExponentialMoments_offset (hA : A.PosDef) (x u : ι → ℝ) :
    HasExponentialMoments (fun k : M ↦ offset A x k) (fun k ↦ embed k.val ⬝ᵥ u) := by
  obtain ⟨y, rfl⟩ := exists_gaussian_direction hA u
  intro t
  simp_rw [tilt_eq_offset hA]
  exact (summable_subgroupOffset M hA _).mul_left _

private theorem tilt_pair (hA : A.PosDef) (x y : ι → ℝ) (t : ℝ) :
    let w := fun k : M ↦ offset A x k
    let X := fun k : M ↦ embed k.val ⬝ᵥ ((2 * π) • (A *ᵥ y))
    tiltedMoment w X 0 t * tiltedMoment w X 0 (-t) =
      Real.exp (2 * π * t ^ 2 * (y ⬝ᵥ A *ᵥ y)) *
        (subgroupMass M A (x + t • y) * subgroupMass M A (x - t • y)) := by
  dsimp only [tiltedMoment, subgroupMass]
  simp_rw [pow_zero, one_mul, tilt_eq_offset hA, tsum_mul_left]
  rw [mul_mul_mul_comm, ← Real.exp_add, neg_smul, ← sub_eq_add_neg]
  congr 2
  ring

private theorem tilt_at_zero (A : Matrix ι ι ℝ) (x : ι → ℝ) (X : M → ℝ) :
    tiltedMoment (fun k : M ↦ offset A x k) X 0 0 = subgroupMass M A x := by
  simp [tiltedMoment, subgroupMass]

/-- The variance of `k ↦ k·u` under the centred Gaussian on `M` is at most its variance under the
Gaussian displaced by `x`, in terms of `tiltedVariance`. See arXiv:1502.04796v3, lines 555–603. -/
theorem tiltedVariance_zero_le_offset (hA : A.PosDef) (x u : ι → ℝ) :
    let X := fun k : M ↦ embed k.val ⬝ᵥ u
    tiltedVariance (fun k : M ↦ offset A 0 k) X 0 ≤
      tiltedVariance (fun k : M ↦ offset A x k) X 0 := by
  obtain ⟨y, rfl⟩ := exists_gaussian_direction hA u
  apply tiltedVariance_le_of_mul (hasExponentialMoments_offset M hA x _)
    (hasExponentialMoments_offset M hA 0 _) (fun _ ↦ offset_pos _ _ _)
    (fun _ ↦ offset_pos _ _ _)
  intro t
  rw [tilt_at_zero, tilt_at_zero, tilt_pair M hA 0 y, tilt_pair M hA x y, zero_add,
    zero_sub, subgroupMass_neg]
  have h := mul_le_mul_of_nonneg_left (subgroupMass_mul_sq_le M hA x (t • y))
    (Real.exp_pos (2 * π * t ^ 2 * (y ⬝ᵥ A *ᵥ y))).le
  convert h using 1 <;> ring

/-- The mean of `f` under the law on the subgroup `M` proportional to `exp (-π (k-x)·A(k-x))`. -/
def offsetMean (A : Matrix ι ι ℝ) (x : ι → ℝ) (f : (ι → ℤ) → ℝ) : ℝ :=
  (∑' k : M, f k.val * offset A x k) / subgroupMass M A x

theorem offsetMean_top (A : Matrix ι ι ℝ) (x : ι → ℝ) (f : (ι → ℤ) → ℝ) :
    offsetMean ⊤ A x f = (∑' k, f k * offset A x k) / (∑' k, offset A x k) := by
  rw [offsetMean, subgroupMass_top]
  apply congrArg (· / ∑' k, offset A x k)
  exact tsum_subtype_eq_of_support_subset (s := (Set.univ : Set (ι → ℤ)))
    (f := fun k ↦ f k * offset A x k) (Set.subset_univ _)

theorem summable_pow_mul_offset (hA : A.PosDef) (x u : ι → ℝ) (n : ℕ) :
    Summable fun k : M ↦ (embed k.val ⬝ᵥ u) ^ n * offset A x k := by
  simpa only [zero_mul, Real.exp_zero, mul_one] using
    (hasExponentialMoments_offset M hA x u).summable n 0

/-- Linear functions have mean zero under the centred Gaussian on a subgroup. -/
theorem offsetMean_zero_linear (hA : A.PosDef) (u : ι → ℝ) :
    offsetMean M A 0 (fun k ↦ embed k ⬝ᵥ u) = 0 := by
  have hs : Summable fun k : M ↦ (embed k.val ⬝ᵥ u) * wt A k :=
    (summable_linear_wt hA u).subtype (· ∈ M)
  have he := (Equiv.neg M).hasSum_iff.mpr hs.hasSum
  have hn := he.unique (hs.hasSum.neg.congr_fun (fun x ↦ by
    simp [Function.comp_apply, embed_neg, wt, neg_dotProduct, mulVec_neg]))
  unfold offsetMean
  rw [offset_zero]
  have hz : (∑' k : M, (embed k.val ⬝ᵥ u) * wt A k) = 0 := by linarith
  rw [hz, zero_div]

/-- Corollary 3.2 of Regev and Stephens-Davidowitz, arXiv:1502.04796v3, lines 589–603: for every
real vector `u`, the second moment of `k·u` at zero displacement is at most its variance at an
arbitrary displacement `x`. -/
theorem offsetMean_sq_le_variance (hA : A.PosDef) (x u : ι → ℝ) :
    offsetMean M A 0 (fun k ↦ (embed k ⬝ᵥ u) ^ 2) ≤
      offsetMean M A x (fun k ↦ (embed k ⬝ᵥ u) ^ 2) -
        offsetMean M A x (fun k ↦ embed k ⬝ᵥ u) ^ 2 := by
  have h := tiltedVariance_zero_le_offset M hA x u
  have h0 := offsetMean_zero_linear M hA u
  unfold offsetMean at h0 ⊢
  simp only [tiltedVariance, tilt_at_zero] at h
  simp only [tiltedMoment, pow_one, zero_mul, Real.exp_zero, mul_one] at h
  rwa [h0, zero_pow (by decide : 2 ≠ 0), sub_zero] at h

end ManyBody.IntegerGaussian

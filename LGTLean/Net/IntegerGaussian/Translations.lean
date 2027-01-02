/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Duality

/-!
# Bounds on second moments from translations of an integer Gaussian

Let `A` be a positive definite real matrix on `ℝ^ι`, `ι` finite, and let `wt A x = exp (-π x·Ax)`
be the weight of `x : ℤ^ι`, with sum `mass A`. For an integer vector `u` the ratio
`ratio A u x = wt A (x - u) / wt A x` has mean one under the normalized weight. Further, as the
weight is Gaussian,

`E[ratio A u · ratio A w] = exp (2π u·Aw)` and `E[(x·v) ratio A u x] = u·v`.

Consider a finite combination `estimate A u c = ∑_i c_i ratio A (u_i)`. Its second moment is the
finite sum `cost A u c = ∑_{i,j} c_i c_j exp (2π u_i·A u_j)`. Expanding the mean of the square
`(2π x·v - estimate)²`, which is nonnegative, and using the duality
`moment A v = v·A⁻¹v / (2π) - moment A⁻¹ (A⁻¹ v)` of `ManyBody.IntegerGaussian.dual_identity`, we
obtain: if `∑_i c_i u_i = v`, then

`(2π)² moment A v ≤ cost A⁻¹ u c - 2π v·A⁻¹v`,

where `moment A v` is the mean of `(x·v)²`. The right side contains no infinite sum, and every
choice of the translations `u_i` and the coefficients `c_i` gives a bound.

## Main results

* `ManyBody.IntegerGaussian.hasSum_product`: the mean of a product of two ratios.
* `ManyBody.IntegerGaussian.moment_le_translations`: the bound on the second moment.
-/

open Matrix Finset
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian

variable {ι : Type*}

theorem embed_add (x y : ι → ℤ) : embed (x + y) = embed x + embed y := by
  ext
  simp [embed]

theorem embed_sub (x y : ι → ℤ) : embed (x - y) = embed x - embed y := by
  ext
  simp [embed]

theorem embed_neg (x : ι → ℤ) : embed (-x) = -embed x := by
  ext
  simp [embed]

variable [Fintype ι] {A : Matrix ι ι ℝ}

/-- A positive definite real matrix is symmetric: `x·Ay = y·Ax`. -/
theorem swap (hA : A.PosDef) (x y : ι → ℝ) : x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  have h : x ᵥ* A = A *ᵥ x := by
    simpa only [hA.isHermitian.isSymm.eq] using A.vecMul_transpose x
  rw [dotProduct_mulVec, h, dotProduct_comm]

/-- The integer Gaussian is centred: `∑_x (x·v) wt A x = 0`. -/
theorem hasSum_first_zero (hA : A.PosDef) (v : ι → ℝ) :
    HasSum (fun x ↦ (embed x ⬝ᵥ v) * wt A x) 0 := by
  have hs := (summable_linear_wt hA v).hasSum
  have ht := (Equiv.neg (ι → ℤ)).hasSum_iff.mpr hs
  have hz := ht.unique (hs.neg.congr_fun (fun x ↦ by
    simp [Function.comp_apply, embed_neg, wt, neg_dotProduct, mulVec_neg]))
  have h0 : ∑' x, (embed x ⬝ᵥ v) * wt A x = 0 := by linarith
  exact h0 ▸ hs

/-- The ratio `wt A (x - u) / wt A x` of the weight translated by the integer vector `u` to the
original weight. -/
def ratio (A : Matrix ι ι ℝ) (u x : ι → ℤ) : ℝ := wt A (x - u) / wt A x

/-- The mean of `(x·v) ratio A u x` under the integer Gaussian is `u·v`; here stated for the
unnormalized sums. -/
theorem hasSum_mixed (hA : A.PosDef) (v : ι → ℝ) (u : ι → ℤ) :
    HasSum (fun x ↦ (embed x ⬝ᵥ v) * ratio A u x * wt A x)
      ((embed u ⬝ᵥ v) * mass A) := by
  have h := (hasSum_first_zero hA v).add ((summable_wt hA).hasSum.mul_left (embed u ⬝ᵥ v))
  rw [zero_add] at h
  refine ((Equiv.subRight u).hasSum_iff.mpr h).congr_fun fun x ↦ ?_
  simp only [Function.comp_apply, Equiv.subRight_apply, embed_sub, sub_dotProduct, ratio]
  field_simp [(wt_pos A x).ne']
  ring

/-- The product of two ratios and the weight is, up to the factor `exp (2π u·Aw)`, the weight
translated by `u + w`. -/
theorem ratio_product (hA : A.PosDef) (u w x : ι → ℤ) :
    ratio A u x * ratio A w x * wt A x =
      Real.exp (2 * π * (embed u ⬝ᵥ A *ᵥ embed w)) * wt A (x - (u + w)) := by
  simp only [ratio, wt, embed_sub, embed_add, mulVec_sub, mulVec_add,
    sub_dotProduct, add_dotProduct, dotProduct_add, dotProduct_sub, swap hA (embed w) (embed u),
    ← Real.exp_sub, ← Real.exp_add]
  congr 1
  ring

/-- The mean of `ratio A u · ratio A w` under the integer Gaussian is `exp (2π u·Aw)`; here stated
for the unnormalized sums. -/
theorem hasSum_product (hA : A.PosDef) (u w : ι → ℤ) :
    HasSum (fun x ↦ ratio A u x * ratio A w x * wt A x)
      (Real.exp (2 * π * (embed u ⬝ᵥ A *ᵥ embed w)) * mass A) := by
  refine ((Equiv.subRight (u + w)).hasSum_iff.mpr
    ((summable_wt hA).hasSum.mul_left _)).congr_fun fun x ↦ ?_
  exact ratio_product hA u w x

variable {σ : Type*} [Fintype σ]

/-- The linear combination `∑_i c_i ratio A (u_i)` of the ratios for finitely many translations
`u_i`. -/
def estimate (A : Matrix ι ι ℝ) (u : σ → ι → ℤ) (c : σ → ℝ) (x : ι → ℤ) : ℝ :=
  ∑ i, c i * ratio A (u i) x

/-- The finite sum `∑_{i,j} c_i c_j exp (2π u_i·A u_j)`, which is the second moment of
`estimate A u c` (`hasSum_estimate_square`). -/
def cost (A : Matrix ι ι ℝ) (u : σ → ι → ℤ) (c : σ → ℝ) : ℝ :=
  ∑ i, ∑ j, c i * c j * Real.exp (2 * π * (embed (u i) ⬝ᵥ A *ᵥ embed (u j)))

/-- The mean of `(x·v) estimate A u c x` is `∑_i c_i (u_i·v)`; stated for the unnormalized sums. -/
theorem hasSum_estimate_mixed (hA : A.PosDef) (u : σ → ι → ℤ) (c : σ → ℝ) (v : ι → ℝ) :
    HasSum (fun x ↦ (embed x ⬝ᵥ v) * estimate A u c x * wt A x)
      ((∑ i, c i * (embed (u i) ⬝ᵥ v)) * mass A) := by
  have H := hasSum_sum (s := univ) (fun i _ ↦ (hasSum_mixed hA v (u i)).mul_left (c i))
  simp only [← mul_assoc, ← sum_mul] at H
  refine H.congr_fun fun x ↦ ?_
  simp only [estimate, mul_sum, sum_mul]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- The mean of `(estimate A u c)²` is `cost A u c`; stated for the unnormalized sums. -/
theorem hasSum_estimate_square (hA : A.PosDef) (u : σ → ι → ℤ) (c : σ → ℝ) :
    HasSum (fun x ↦ estimate A u c x ^ 2 * wt A x) (cost A u c * mass A) := by
  have H := hasSum_sum (s := univ) (fun i _ ↦ hasSum_sum (s := univ) (fun j _ ↦
    (hasSum_product hA (u i) (u j)).mul_left (c i * c j)))
  simp only [← mul_assoc, ← sum_mul] at H
  refine H.congr_fun fun x ↦ ?_
  rw [estimate, sq, sum_mul_sum]
  simp only [sum_mul]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- The mean of the square of `2π x·v - estimate A u c x` is nonnegative:
`0 ≤ (2π)² moment A v - 4π ∑_i c_i (u_i·v) + cost A u c`. -/
theorem variational (hA : A.PosDef) (u : σ → ι → ℤ) (c : σ → ℝ) (v : ι → ℝ) :
    0 ≤ (2 * π) ^ 2 * moment A v -
      2 * (2 * π) * (∑ i, c i * (embed (u i) ⬝ᵥ v)) + cost A u c := by
  have H := ((((summable_square_wt hA v).hasSum.mul_left ((2 * π) ^ 2)).sub
    ((hasSum_estimate_mixed hA u c v).mul_left (2 * (2 * π)))).add
    (hasSum_estimate_square hA u c)).nonneg fun x ↦ by
      convert mul_nonneg (sq_nonneg (2 * π * (embed x ⬝ᵥ v) - estimate A u c x))
        (wt_pos A x).le using 1
      ring
  apply nonneg_of_mul_nonneg_left _ (mass_pos hA)
  rw [moment]
  field_simp [(mass_pos hA).ne']
  linarith

/-- If the integer vectors `u_i` and the real coefficients `c_i` satisfy `∑_i c_i u_i = v`, then
`(2π)² moment A v ≤ cost A⁻¹ u c - 2π v·A⁻¹v`. The subtracted quadratic form cancels the linear
terms of the exponentials in `cost`. -/
theorem moment_le_translations [DecidableEq ι] (hA : A.PosDef) (v : ι → ℝ)
    (u : σ → ι → ℤ) (c : σ → ℝ)
    (hu : ∀ w : ι → ℝ, ∑ i, c i * (embed (u i) ⬝ᵥ w) = v ⬝ᵥ w) :
    (2 * π) ^ 2 * moment A v ≤ cost A⁻¹ u c - 2 * π * (v ⬝ᵥ A⁻¹ *ᵥ v) := by
  have H := variational hA.inv u c (A⁻¹ *ᵥ v)
  rw [hu] at H
  rw [dual_identity hA v]
  have hp := Real.pi_pos
  field_simp
  linarith

end ManyBody.IntegerGaussian

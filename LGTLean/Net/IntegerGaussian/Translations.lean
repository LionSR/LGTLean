/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Duality

/-!
# Translations of an integer Gaussian

For every integer shift `u`, the ratio of the translated weight to the
original weight has mean one. Products of such ratios have explicit
means as well. This gives a variational family of upper bounds on
second moments, using translations on the dual lattice.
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

theorem swap (hA : A.PosDef) (x y : ι → ℝ) : x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  have h : x ᵥ* A = A *ᵥ x := by
    simpa only [hA.isHermitian.isSymm.eq] using A.vecMul_transpose x
  rw [dotProduct_mulVec, h, dotProduct_comm]

theorem hasSum_first_zero (hA : A.PosDef) (v : ι → ℝ) :
    HasSum (fun x ↦ (embed x ⬝ᵥ v) * wt A x) 0 := by
  have hs := (summable_linear_wt hA v).hasSum
  have ht := (Equiv.neg (ι → ℤ)).hasSum_iff.mpr hs
  have hz := ht.unique (hs.neg.congr_fun (fun x ↦ by
    simp [Function.comp_apply, embed_neg, wt, neg_dotProduct, mulVec_neg]))
  have h0 : ∑' x, (embed x ⬝ᵥ v) * wt A x = 0 := by linarith
  exact h0 ▸ hs

/-- Ratio of translated and original weights. -/
def ratio (A : Matrix ι ι ℝ) (u x : ι → ℤ) : ℝ := wt A (x - u) / wt A x

theorem hasSum_mixed (hA : A.PosDef) (v : ι → ℝ) (u : ι → ℤ) :
    HasSum (fun x ↦ (embed x ⬝ᵥ v) * ratio A u x * wt A x)
      ((embed u ⬝ᵥ v) * mass A) := by
  have h := (hasSum_first_zero hA v).add ((summable_wt hA).hasSum.mul_left (embed u ⬝ᵥ v))
  rw [zero_add] at h
  refine ((Equiv.subRight u).hasSum_iff.mpr h).congr_fun fun x ↦ ?_
  simp only [Function.comp_apply, Equiv.subRight_apply, embed_sub, sub_dotProduct, ratio]
  field_simp [(wt_pos A x).ne']
  ring

theorem ratio_product (hA : A.PosDef) (u w x : ι → ℤ) :
    ratio A u x * ratio A w x * wt A x =
      Real.exp (2 * π * (embed u ⬝ᵥ A *ᵥ embed w)) * wt A (x - (u + w)) := by
  simp only [ratio, wt, embed_sub, embed_add, mulVec_sub, mulVec_add,
    sub_dotProduct, add_dotProduct, dotProduct_add, dotProduct_sub, swap hA (embed w) (embed u),
    ← Real.exp_sub, ← Real.exp_add]
  congr 1
  ring

theorem hasSum_product (hA : A.PosDef) (u w : ι → ℤ) :
    HasSum (fun x ↦ ratio A u x * ratio A w x * wt A x)
      (Real.exp (2 * π * (embed u ⬝ᵥ A *ᵥ embed w)) * mass A) := by
  refine ((Equiv.subRight (u + w)).hasSum_iff.mpr
    ((summable_wt hA).hasSum.mul_left _)).congr_fun fun x ↦ ?_
  exact ratio_product hA u w x

variable {σ : Type*} [Fintype σ]

/-- Linear combination of translated density ratios. -/
def estimate (A : Matrix ι ι ℝ) (u : σ → ι → ℤ) (c : σ → ℝ) (x : ι → ℤ) : ℝ :=
  ∑ i, c i * ratio A (u i) x

/-- The second moment of the estimator, evaluated without an infinite sum. -/
def cost (A : Matrix ι ι ℝ) (u : σ → ι → ℤ) (c : σ → ℝ) : ℝ :=
  ∑ i, ∑ j, c i * c j * Real.exp (2 * π * (embed (u i) ⬝ᵥ A *ᵥ embed (u j)))

theorem hasSum_estimate_mixed (hA : A.PosDef) (u : σ → ι → ℤ) (c : σ → ℝ) (v : ι → ℝ) :
    HasSum (fun x ↦ (embed x ⬝ᵥ v) * estimate A u c x * wt A x)
      ((∑ i, c i * (embed (u i) ⬝ᵥ v)) * mass A) := by
  have H := hasSum_sum (s := univ) (fun i _ ↦ (hasSum_mixed hA v (u i)).mul_left (c i))
  simp only [← mul_assoc, ← sum_mul] at H
  refine H.congr_fun fun x ↦ ?_
  simp only [estimate, mul_sum, sum_mul]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem hasSum_estimate_square (hA : A.PosDef) (u : σ → ι → ℤ) (c : σ → ℝ) :
    HasSum (fun x ↦ estimate A u c x ^ 2 * wt A x) (cost A u c * mass A) := by
  have H := hasSum_sum (s := univ) (fun i _ ↦ hasSum_sum (s := univ) (fun j _ ↦
    (hasSum_product hA (u i) (u j)).mul_left (c i * c j)))
  simp only [← mul_assoc, ← sum_mul] at H
  refine H.congr_fun fun x ↦ ?_
  rw [estimate, sq, sum_mul_sum]
  simp only [sum_mul]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Completion of a square on the lattice of charges. -/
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

/-- Any finite signed family of integer translations representing the probe
`v` gives a bound for its second moment. The subtracted quadratic form
cancels the linear term in the exponentials defining `cost`. -/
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

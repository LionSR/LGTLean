/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingTwoTimes

/-!
# An infrared bound across one bond of a cycle

Let `K(x, y) = ∑_u κ(x, u) κ(y, u) ≥ 0` be a factorized kernel on a finite set `S`.
`LGT.IsLinearKernel K κ φ ζ Λ` says that, for the weights `κ(x, u) κ(y, u)` on `u`, the function
`ζ(u)` has the mean `φ(x) + φ(y)` and a variance at most `Λ`. For Ising spins this describes a bond
variable whose mean is determined by the spins at the two ends of the bond.

If `R` is a positive semidefinite matrix with nonnegative entries, then
`∑_{x,y} K(x, y) R(x, y) (φ(x) − φ(y))² ≤ Λ ∑_{x,y} K(x, y) R(x, y)`. Here `R` represents the rest
of a cycle after one bond has been cut. It is positive semidefinite for every length of the cycle,
so the length need not be even. The property is preserved by products of independent copies with the
statistic `∑_i β_i φ(x_i)`.

## Main results

* `LGT.IsLinearKernel.weighted_product`: products of independent copies.
* `LGT.IsLinearKernel.cut_bound`: the inequality above.
-/

open Matrix Finset

noncomputable section

namespace LGT.IsLinearKernel

variable {S U : Type*} [Fintype U]
  {K : S → S → ℝ} {κ : S → U → ℝ} {φ : S → ℝ} {ζ : U → ℝ} {Λ : ℝ}
  (hK : IsLinearKernel K κ φ ζ Λ)

include hK

/-- The product kernel `∏_i K(x_i, y_i)` is linear for the statistic `∑_i β_i φ(x_i)`, with the
bound `(∑_i β_i²) Λ` on the variance, for arbitrary real coefficients `β`. -/
theorem weighted_product {I : Type*} [Fintype I] [DecidableEq I] (β : I → ℝ) :
    IsLinearKernel (fun x y : I → S ↦ ∏ i, K (x i) (y i))
      (fun (x : I → S) (u : I → U) ↦ ∏ i, κ (x i) (u i))
      (fun x ↦ ∑ i, β i * φ (x i)) (fun u ↦ ∑ i, β i * ζ (u i)) ((∑ i, β i ^ 2) * Λ) := by
  let p (x y : I → S) i u := κ (x i) u * κ (y i) u
  have he (x y : I → S) (u : I → U) :
      (∏ i, κ (x i) (u i)) * ∏ i, κ (y i) (u i) = ∏ i, p x y i (u i) :=
    prod_mul_distrib.symm
  have hk (x y : I → S) (i) : ∑ u, p x y i u = K (x i) (y i) := hK.factor _ _
  have hm (x y : I → S) (i) :
      ∑ u, p x y i u * ζ u = (φ (x i) + φ (y i)) * K (x i) (y i) := hK.mean _ _
  refine ⟨fun _ _ ↦ prod_nonneg fun _ _ ↦ hK.nonneg _ _, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simp only [he]
    exact sum_prod_eq (hk x y)
  · simp only [he]
    rw [sum_prod_mul_linear (hk x y) (ζ := fun _ ↦ ζ) (hm x y)]
    simp only [mul_add, sum_add_distrib]
  · choose v hv hv' using fun i ↦ hK.second (x i) (y i)
    refine ⟨∑ i, β i ^ 2 * v i, ?_, ?_⟩
    · rw [sum_mul]
      exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hv i) (sq_nonneg _)
    · simp only [he]
      rw [sum_prod_mul_sq (hk x y) (ζ := fun _ ↦ ζ) (hm x y) hv']
      simp only [mul_add, sum_add_distrib]

variable [Fintype S] {R : Matrix S S ℝ}

/-- For a positive semidefinite matrix `R` with nonnegative entries, the average of `(φ(x) − φ(y))²`
with the weights `K(x, y) R(x, y)` is at most `Λ`. The bound is stated without division by the total
weight. -/
theorem cut_bound (hr : R.PosSemidef) (hr' : ∀ x y, 0 ≤ R x y) :
    ∑ x, ∑ y, K x y * R x y * (φ x - φ y) ^ 2 ≤ Λ * ∑ x, ∑ y, K x y * R x y := by
  let f (u : U) (x : S) := κ x u * (2 * φ x - ζ u)
  have hc : 0 ≤ ∑ x, ∑ y, ∑ u, f u x * R x y * f u y := by
    rw [sum_congr rfl fun x _ ↦ sum_comm, sum_comm]
    refine sum_nonneg fun u _ ↦ ?_
    have hh := hr.dotProduct_mulVec_nonneg (f u)
    simpa only [star_trivial, dotProduct, mulVec, mul_sum, ← mul_assoc] using hh
  have hh (x y) : ∑ u, f u x * R x y * f u y ≤
      Λ * (K x y * R x y) - K x y * R x y * (φ x - φ y) ^ 2 := by
    obtain ⟨v, hv, hv'⟩ := hK.second x y
    have he (u) : f u x * R x y * f u y = R x y *
        (4 * φ x * φ y * (κ x u * κ y u) - 2 * (φ x + φ y) * (κ x u * κ y u * ζ u) +
         κ x u * κ y u * ζ u ^ 2) := by unfold f; ring
    simp only [he, ← mul_sum, sum_add_distrib, sum_sub_distrib, hK.factor, hK.mean, hv']
    linarith only [mul_le_mul_of_nonneg_right hv (mul_nonneg (hK.nonneg x y) (hr' x y))]
  rw [← sub_nonneg]
  simp only [mul_sum, ← sum_sub_distrib]
  exact hc.trans (sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ hh x y)

end LGT.IsLinearKernel

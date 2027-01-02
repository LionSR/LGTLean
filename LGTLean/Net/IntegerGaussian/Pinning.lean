/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Ferromagnetic

/-!
# Correlations of an integer field decrease when heights are pinned to zero

Let `A` be a positive definite real matrix on a finite set `ι`, and consider the integer field
`x : ι → ℤ` with law proportional to `wt A x = exp (-π x·Ax)`. As `x ↦ -x` preserves the law, its
mean is zero, and `covariance A i j` is the mean of `x_i x_j`. If `A i j ≤ 0` for `i ≠ j`, then
for every set `D` of sites

`E[x_i x_j | x = 0 on D] ≤ E[x_i x_j]` and `0 ≤ E[x_i x_j]`.

The second inequality is the case `D = ι` of the first. The difference of the two means is a sum
over pairs `(x, y)` of fields, and its summands have a nonnegative sum over the orbits of the sign
changes of `x + y` and `x - y` (`ManyBody.IntegerGaussian.sum_pinTest_nonneg`); all series
converge absolutely.

## Main definitions

* `ManyBody.IntegerGaussian.covariance`: the two-point function.

## Main results

* `ManyBody.IntegerGaussian.pinned_covariance_le`: pinning decreases the two-point function.
* `ManyBody.IntegerGaussian.covariance_nonneg`: the two-point function is nonnegative.
* `ManyBody.IntegerGaussian.moment_le_of_rows`: the variance of a linear function is bounded by
  the largest row sum of the covariance.
-/

open Finset Matrix LGT.Ising

noncomputable section

namespace ManyBody.IntegerGaussian

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

/-- The mean of `x_i x_j` under the integer Gaussian of precision `A`. The law is symmetric under
`x ↦ -x`, so that this is the covariance of the heights `x_i` and `x_j`. -/
def covariance (A : Matrix ι ι ℝ) (i j : ι) : ℝ :=
  (∑' x, heightPair i j x * wt A x) / mass A

theorem summable_heightPair (hA : A.PosDef) (i j : ι) :
    Summable fun x ↦ heightPair i j x * wt A x := by
  classical
  refine Summable.of_norm_bounded
    ((summable_square_wt hA (Pi.single i 1)).add (summable_square_wt hA (Pi.single j 1))) ?_
  intro x
  simp only [dotProduct_single, mul_one, heightPair, Real.norm_eq_abs, abs_mul,
    abs_of_pos (wt_pos A x), ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (wt_pos A x).le
  nlinarith [sq_nonneg (|embed x i| - |embed x j|), sq_abs (embed x i), sq_abs (embed x j)]

theorem covariance_comm (A : Matrix ι ι ℝ) (i j : ι) :
    covariance A i j = covariance A j i := by
  simp only [covariance, heightPair, mul_comm (embed _ i) (embed _ j)]

/-- The second moment of `x ↦ x·v` is `∑_{i,j} v_i v_j covariance A i j`. -/
theorem moment_eq_covariance (hA : A.PosDef) (v : ι → ℝ) :
    moment A v = ∑ i, ∑ j, v i * v j * covariance A i j := by
  have H := hasSum_sum (s := univ) (fun i _ ↦ hasSum_sum (s := univ) (fun j _ ↦
    (summable_heightPair hA i j).hasSum.mul_left (v i * v j)))
  have he : HasSum (fun x ↦ (embed x ⬝ᵥ v) ^ 2 * wt A x)
      (∑ i, ∑ j, v i * v j * ∑' x, heightPair i j x * wt A x) := by
    refine H.congr_fun fun x ↦ ?_
    rw [sq, dotProduct, sum_mul_sum]
    simp only [sum_mul, heightPair]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  simp only [moment, he.tsum_eq, covariance, ← mul_div_assoc, ← sum_div]

/-- If the covariances are nonnegative and `∑_j covariance A i j ≤ C` for every `i`, then
`moment A v ≤ C ∑_i v_i²` for every real vector `v`. -/
theorem moment_le_of_rows (hA : A.PosDef) (hn : ∀ i j, 0 ≤ covariance A i j)
    {C : ℝ} (hC : ∀ i, ∑ j, covariance A i j ≤ C) (v : ι → ℝ) :
    moment A v ≤ C * ∑ i, v i ^ 2 := by
  have hh : (∑ i, ∑ j, v i ^ 2 * covariance A i j) ≤ C * ∑ i, v i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [← mul_sum, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC i) (sq_nonneg _)
  have he : (∑ i, ∑ j, v j ^ 2 * covariance A i j) =
      ∑ i, ∑ j, v i ^ 2 * covariance A i j := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by rw [covariance_comm]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
  rw [moment_eq_covariance hA, two_mul (C * _)]
  refine le_trans ?_ (add_le_add hh (he.trans_le hh))
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (v i - v j)]) (hn i j)

variable [DecidableEq ι] (D : Finset ι)

theorem pinnedWeight_nonneg (A : Matrix ι ι ℝ) (x : ι → ℤ) :
    0 ≤ pinnedWeight D A x := by
  rw [pinnedWeight]
  split
  · exact (wt_pos _ _).le
  exact le_rfl

theorem summable_pinnedWeight (hA : A.PosDef) : Summable (pinnedWeight D A) := by
  refine Summable.of_nonneg_of_le (pinnedWeight_nonneg D A) ?_ (summable_wt hA)
  intro x
  rw [pinnedWeight]
  split
  · exact le_rfl
  exact (wt_pos _ _).le

theorem sum_pinnedWeight_pos (hA : A.PosDef) : 0 < ∑' x, pinnedWeight D A x := by
  refine (summable_pinnedWeight D hA).tsum_pos (pinnedWeight_nonneg D A) 0 ?_
  simpa [pinnedWeight] using wt_pos A 0

theorem summable_pinnedPair (hA : A.PosDef) (i j : ι) :
    Summable fun x ↦ heightPair i j x * pinnedWeight D A x := by
  refine Summable.of_norm_bounded (summable_heightPair hA i j).norm ?_
  intro x
  rw [pinnedWeight]
  split
  · exact le_rfl
  rw [mul_zero, norm_zero]
  exact norm_nonneg _

private theorem compare_sums {X V : Type*} [Fintype V] [Nonempty V] {u v : X → ℝ}
    (hu : Summable u) (hv : Summable v) (e : V → Equiv.Perm X)
    (he : ∀ p, 0 ≤ ∑ s, (u (e s p) - v (e s p))) : ∑' x, v x ≤ ∑' x, u x := by
  rw [← sub_nonneg, ← hu.tsum_sub hv]
  exact tsum_nonneg_of_sum_perm (hu.sub hv) e he

private theorem product_summable {X : Type*} {u v : X → ℝ}
    (hu : Summable u) (hv : Summable v) :
    Summable (fun p : X × X ↦ u p.1 * v p.2) :=
  summable_mul_of_summable_norm (f := u) (g := v) hu.norm hv.norm

private theorem product_eq {X : Type*} {u v : X → ℝ}
    (hu : Summable u) (hv : Summable v) :
    (∑' x, u x) * (∑' x, v x) = ∑' p : X × X, u p.1 * v p.2 := by
  rw [(product_summable hu hv).tsum_prod]
  simp only [tsum_mul_left, tsum_mul_right]

private theorem means_le {X V : Type*} [Fintype V] [Nonempty V] {u v : X → ℝ}
    (hu : Summable u) (hv : Summable v) (hu' : 0 < ∑' x, u x) (hv' : 0 < ∑' x, v x)
    {w : X → ℝ} (hwu : Summable fun x ↦ w x * u x) (hwv : Summable fun x ↦ w x * v x)
    (e : V → Equiv.Perm (X × X))
    (he : ∀ p, 0 ≤ ∑ s, (w (e s p).1 - w (e s p).2) * (u (e s p).1 * v (e s p).2)) :
    (∑' x, w x * v x) / (∑' x, v x) ≤ (∑' x, w x * u x) / (∑' x, u x) := by
  have H := compare_sums (product_summable hwu hv) (product_summable hu hwv) e
  have hh : ∀ p : X × X, 0 ≤ ∑ s, (w (e s p).1 * u (e s p).1 * v (e s p).2 -
      u (e s p).1 * (w (e s p).2 * v (e s p).2)) := by
    intro p
    refine (he p).trans_eq (sum_congr rfl fun s _ ↦ ?_)
    ring
  exact (div_le_div_iff₀ hv' hu').mpr <|
    (mul_comm _ _).trans_le ((product_eq hu hwv).trans_le
      ((H hh).trans_eq (product_eq hwu hv).symm))

/-- If `A` is positive definite with nonpositive off-diagonal entries, the mean of `x_i x_j`
conditioned on `x = 0` on `D` is at most the unconditioned mean. -/
theorem pinned_covariance_le (hA : A.PosDef) (hF : ∀ i j, i ≠ j → A i j ≤ 0) (i j : ι) :
    (∑' x, heightPair i j x * pinnedWeight D A x) / (∑' x, pinnedWeight D A x) ≤
      covariance A i j := by
  exact means_le (summable_wt hA) (summable_pinnedWeight D hA) (mass_pos hA)
    (sum_pinnedWeight_pos D hA) (summable_heightPair hA i j) (summable_pinnedPair D hA i j)
    (signPerm D) (sum_pinTest_nonneg D hF i j)

/-- If `A` is positive definite with nonpositive off-diagonal entries, all covariances are
nonnegative. -/
omit [DecidableEq ι] in
theorem covariance_nonneg (hA : A.PosDef) (hF : ∀ i j, i ≠ j → A i j ≤ 0) (i j : ι) :
    0 ≤ covariance A i j := by
  classical
  have hz (x : ι → ℤ) : heightPair i j x * pinnedWeight univ A x = 0 := by
    rw [pinnedWeight]
    split_ifs with h
    · simp [heightPair, embed, h i (mem_univ i)]
    exact mul_zero _
  simpa only [hz, tsum_zero, zero_div] using pinned_covariance_le univ hA hF i j

end ManyBody.IntegerGaussian

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BasisL2
import Mathlib.Algebra.Order.Chebyshev

/-!
# The sum of the absolute values of the coefficients in a basis

For a basis `b` of a complex vector space the norm `Σ_x |y_x|` of a vector is the sum of the
absolute values of its coefficients (`ManyBody.normOne`). An operator `A` has norm at most `c` for
it if and only if the sums of the absolute values of the entries in its columns are at most `c`
(`ManyBody.IsColumnBounded`). Such bounds add up in sums and multiply in products. A column with at
most `m` entries of an operator with norm at most `c` for the inner product has sum at most
`√m c` (`ManyBody.normOne_le_of_card`).

This file mentions no gauge theory and belongs in QICLean. It moves there with
`ManyBody.basisInner` (`LGTLean/Net/BasisInner.lean`).

## Main definitions

* `ManyBody.normOne`, `ManyBody.IsColumnBounded`.

## Main results

* `ManyBody.IsColumnBounded.mul`, `ManyBody.IsColumnBounded.sum`.
* `ManyBody.IsColumnBounded.isBoundedBy` — the Schur test for symmetric operators.
* `ManyBody.normOne_le_of_card`.
-/

noncomputable section

namespace ManyBody

variable {X M : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis X ℂ M)

/-- **The sum of the absolute values of the coefficients** in the basis `b`. -/
def normOne (y : M) : ℝ := ∑ x ∈ (b.repr y).support, ‖b.repr y x‖

variable {b}

theorem normOne_eq_sum {y : M} {s : Finset X} (hs : (b.repr y).support ⊆ s) :
    normOne b y = ∑ x ∈ s, ‖b.repr y x‖ :=
  Finset.sum_subset hs fun x _ hx ↦ by simp [Finsupp.notMem_support_iff.1 hx]

theorem normOne_nonneg (y : M) : 0 ≤ normOne b y := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Every finite sum of absolute values of coefficients is at most the norm. -/
theorem sum_le_normOne (y : M) (s : Finset X) : ∑ x ∈ s, ‖b.repr y x‖ ≤ normOne b y := by
  classical
  rw [normOne_eq_sum (s := (b.repr y).support ∪ s) Finset.subset_union_left]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ ↦ norm_nonneg _

theorem normOne_zero : normOne b (0 : M) = 0 := by simp [normOne]

theorem normOne_basis (x : X) : normOne b (b x) = 1 := by
  classical
  rw [normOne_eq_sum (s := {x}) (by rw [b.repr_self]; exact Finsupp.support_single_subset)]
  simp

theorem normOne_add_le (y y' : M) : normOne b (y + y') ≤ normOne b y + normOne b y' := by
  classical
  rw [normOne_eq_sum (y := y) (s := (b.repr y).support ∪ (b.repr y').support)
      Finset.subset_union_left, normOne_eq_sum (y := y') (s := (b.repr y).support ∪
      (b.repr y').support) Finset.subset_union_right, normOne_eq_sum (y := y + y')
      (s := (b.repr y).support ∪ (b.repr y').support)
      (by rw [map_add]; exact Finsupp.support_add), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [map_add, Finsupp.add_apply]
  exact norm_add_le _ _

theorem normOne_smul (c : ℂ) (y : M) : normOne b (c • y) = ‖c‖ * normOne b y := by
  rw [normOne_eq_sum (s := (b.repr y).support) (by rw [map_smul]; exact Finsupp.support_smul),
    normOne, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, Finsupp.smul_apply, norm_smul]

theorem normOne_sum_le {ι : Type*} (s : Finset ι) (y : ι → M) :
    normOne b (∑ i ∈ s, y i) ≤ ∑ i ∈ s, normOne b (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normOne_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (normOne_add_le _ _).trans (by gcongr)

variable (b) in
/-- **The sums of the absolute values of the entries in the columns** of the matrix of `A` are at
most `c`. -/
def IsColumnBounded (A : Module.End ℂ M) (c : ℝ) : Prop := ∀ x, normOne b (A (b x)) ≤ c

namespace IsColumnBounded

variable {A B : Module.End ℂ M} {c c' : ℝ}

theorem apply_le (h : IsColumnBounded b A c) (y : M) : normOne b (A y) ≤ c * normOne b y := by
  conv_lhs => rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum]
  refine (normOne_sum_le _ _).trans ?_
  rw [normOne, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [map_smul, normOne_smul, mul_comm c]
  exact mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)

theorem mono (h : IsColumnBounded b A c) (hc : c ≤ c') : IsColumnBounded b A c' :=
  fun x ↦ (h x).trans hc

theorem zero : IsColumnBounded b (0 : Module.End ℂ M) 0 := fun x ↦ by
  rw [LinearMap.zero_apply, normOne_zero]

theorem one : IsColumnBounded b (1 : Module.End ℂ M) 1 := fun x ↦ (normOne_basis x).le

theorem mul (hc : 0 ≤ c) (hA : IsColumnBounded b A c) (hB : IsColumnBounded b B c') :
    IsColumnBounded b (A * B) (c * c') := fun x ↦
  (hA.apply_le _).trans (mul_le_mul_of_nonneg_left (hB x) hc)

theorem smul (z : ℂ) (hA : IsColumnBounded b A c) : IsColumnBounded b (z • A) (‖z‖ * c) :=
  fun x ↦ by
    rw [LinearMap.smul_apply, normOne_smul]
    exact mul_le_mul_of_nonneg_left (hA x) (norm_nonneg _)

theorem add (hA : IsColumnBounded b A c) (hB : IsColumnBounded b B c') :
    IsColumnBounded b (A + B) (c + c') := fun x ↦
  (normOne_add_le _ _).trans (add_le_add (hA x) (hB x))

theorem sum {ι : Type*} (s : Finset ι) {A : ι → Module.End ℂ M} {c : ι → ℝ}
    (hA : ∀ i ∈ s, IsColumnBounded b (A i) (c i)) :
    IsColumnBounded b (∑ i ∈ s, A i) (∑ i ∈ s, c i) := fun x ↦ by
  rw [LinearMap.sum_apply]
  exact (normOne_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ hA i hi x)

end IsColumnBounded

/-- **The Schur test**: a symmetric operator whose columns have sums of absolute values at most `c`
is bounded by `c`. -/
theorem IsColumnBounded.isBoundedBy {A : Module.End ℂ M} {c : ℝ} (hc : 0 ≤ c)
    (h : IsColumnBounded b A c) (hA : IsAdjoint b A A) : IsBoundedBy b A c := fun y ↦ by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq_toL2, norm_sq_toL2, re_basisInner_self, re_basisInner_self]
  set s := (b.repr y).support with hs
  set t := (b.repr (A y)).support with ht
  -- the rows are the conjugates of the columns
  have hrow : ∀ x, ∑ x' ∈ s, ‖b.repr (A (b x')) x‖ ≤ c := fun x ↦ by
    refine le_trans (le_of_eq ?_) ((sum_le_normOne (b := b) (A (b x)) s).trans (h x))
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [← isAdjoint_iff_repr.1 hA x x', norm_star]
  have hy : ∀ x, ‖b.repr (A y) x‖ ^ 2 ≤
      c * ∑ x' ∈ s, ‖b.repr (A (b x')) x‖ * ‖b.repr y x'‖ ^ 2 := fun x ↦ by
    have h1 : b.repr (A y) x = ∑ x' ∈ s, b.repr y x' * b.repr (A (b x')) x := by
      conv_lhs => rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum,
        map_sum, map_sum, Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl fun x' _ ↦ by
        rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have h2 : ‖b.repr (A y) x‖ ≤ ∑ x' ∈ s, ‖b.repr (A (b x')) x‖ * ‖b.repr y x'‖ := by
      rw [h1]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x' _ ↦ ?_))
      rw [norm_mul, mul_comm]
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun _ _ ↦ norm_nonneg _)
      (fun x' _ ↦ by positivity) fun x' _ ↦ ?_).trans
      (mul_le_mul_of_nonneg_right (hrow x) (Finset.sum_nonneg fun _ _ ↦ by positivity))
    exact le_of_eq (by ring)
  refine (Finset.sum_le_sum fun x _ ↦ hy x).trans ?_
  rw [← Finset.mul_sum, sq c, mul_assoc, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x' _ ↦ ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((sum_le_normOne _ _).trans (h x')) (by positivity)

/-- **A vector with at most `m` coefficients** has `Σ_x |y_x| ≤ √m ‖y‖`. -/
theorem normOne_le_of_card {y : M} {m : ℕ} (hm : (b.repr y).support.card ≤ m) :
    normOne b y ≤ √m * ‖toL2 b y‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), norm_sq_toL2, re_basisInner_self, normOne]
  refine (sq_sum_le_card_mul_sum_sq).trans ?_
  gcongr

end ManyBody

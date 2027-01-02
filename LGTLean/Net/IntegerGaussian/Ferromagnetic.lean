/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.SignChanges

/-!
# Comparing a field with a pinned copy

With nonpositive off-diagonal entries in the precision matrix the
weight of two independent copies is a ferromagnetic Ising weight in
the signs of their sums and differences. The same holds for the
difference between the two pair observables, even at a pinned site.
-/

open scoped Real
open Finset LGT.Ising

noncomputable section

namespace ManyBody.IntegerGaussian

variable {ι : Type*}

/-- Product of two heights, possibly at the same site. -/
def heightPair (i j : ι) (x : ι → ℤ) := embed x i * embed x j

theorem heightPair_add (i j : ι) (p : Copies ι) :
    heightPair i j p.1 + heightPair i j p.2 =
      1 / 2 * (sumDiff p i false * sumDiff p j false + sumDiff p i true * sumDiff p j true) := by
  simp only [heightPair, sumDiff, Bool.false_eq_true, ite_false, ite_true]
  ring

theorem heightPair_sub (i j : ι) (p : Copies ι) :
    heightPair i j p.1 - heightPair i j p.2 =
      1 / 2 * (sumDiff p i false * sumDiff p j true + sumDiff p i true * sumDiff p j false) := by
  simp only [heightPair, sumDiff, Bool.false_eq_true, ite_false, ite_true]
  ring

variable [DecidableEq ι] [Fintype ι] {A : Matrix ι ι ℝ} (D : Finset ι) {p : Copies ι}

local notation "X" => fun σ ↦ signPerm D (orient p * σ) p

omit [Fintype ι] in
theorem heightPair_diag (σ : ι × Bool → ℤˣ) (p : Copies ι) (i : ι) :
    heightPair i i (signPerm D σ p).1 + heightPair i i (signPerm D σ p).2 =
      heightPair i i p.1 + heightPair i i p.2 := by
  rw [heightPair_add, heightPair_add]
  simp only [sumDiff_signPerm, mul_mul_mul_comm (_ : ℝ) (sumDiff _ _ _) _ (sumDiff _ _ _),
    unit_sq, one_mul]

theorem isPositive_heightPair_add (hp : Pinned D p.2) (i j : ι) :
    IsPositive fun σ ↦ heightPair i j ((X) σ).1 + heightPair i j ((X) σ).2 := by
  simp only [heightPair_add]
  exact (((isPositive_sumDiff D hp i false).mul (isPositive_sumDiff D hp j false)).add
    ((isPositive_sumDiff D hp i true).mul (isPositive_sumDiff D hp j true))).smul (by norm_num)

theorem isPositive_heightPair_sub (hp : Pinned D p.2) (i j : ι) :
    IsPositive fun σ ↦ heightPair i j ((X) σ).1 - heightPair i j ((X) σ).2 := by
  simp only [heightPair_sub]
  exact (((isPositive_sumDiff D hp i false).mul (isPositive_sumDiff D hp j true)).add
    ((isPositive_sumDiff D hp i true).mul (isPositive_sumDiff D hp j false))).smul (by norm_num)

omit [DecidableEq ι] in
theorem wt_mul_wt (A : Matrix ι ι ℝ) (p : Copies ι) :
    wt A p.1 * wt A p.2 =
      ∏ i, ∏ j, Real.exp ((-π * A i j) * (heightPair i j p.1 + heightPair i j p.2)) := by
  simp only [wt, ← Real.exp_sum, ← Real.exp_add, dotProduct, Matrix.mulVec, mul_sum,
    ← sum_add_distrib, heightPair]
  congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  ring

theorem isPositive_copies (hA : ∀ i j, i ≠ j → A i j ≤ 0) (hp : Pinned D p.2) :
    IsPositive fun σ ↦ wt A ((X) σ).1 * wt A ((X) σ).2 := by
  simp only [wt_mul_wt]
  refine IsPositive.prod _ fun i _ ↦ IsPositive.prod _ fun j _ ↦ ?_
  by_cases h : i = j
  · subst j
    simp only [heightPair_diag]
    exact IsPositive.const (Real.exp_pos _).le
  exact ((isPositive_heightPair_add D hp i j).smul (mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr Real.pi_pos.le) (hA i j h))).exp

/-- Weight with the sites in `D` pinned to zero. -/
def pinnedWeight (D : Finset ι) (A : Matrix ι ι ℝ) (x : ι → ℤ) :=
  if ∀ i ∈ D, x i = 0 then wt A x else 0

/-- Unnormalized difference of the two correlations on a pair of configurations. -/
def pinTest (D : Finset ι) (A : Matrix ι ι ℝ) (i j : ι) (p : Copies ι) :=
  (heightPair i j p.1 - heightPair i j p.2) * (wt A p.1 * pinnedWeight D A p.2)

theorem sum_pinTest_nonneg (hA : ∀ i j, i ≠ j → A i j ≤ 0)
    (i j : ι) (p : Copies ι) :
    0 ≤ ∑ σ, pinTest D A i j (signPerm D σ p) := by
  classical
  by_cases hp : Pinned D p.2
  · rw [← Equiv.sum_comp (Equiv.mulLeft (orient p)) (fun σ ↦ pinTest D A i j (signPerm D σ p))]
    have he (σ) : pinnedWeight D A (signPerm D σ p).2 = wt A (signPerm D σ p).2 :=
      ite_eq_left ((pinned_signPerm D σ p).mpr hp)
    simp only [pinTest, he]
    exact ((isPositive_heightPair_sub D hp i j).mul (isPositive_copies D hA hp)).sum_nonneg
  have he (σ) : pinnedWeight D A (signPerm D σ p).2 = 0 :=
    ite_eq_right (mt (pinned_signPerm D σ p).mp hp)
  simp [pinTest, he]

end ManyBody.IntegerGaussian

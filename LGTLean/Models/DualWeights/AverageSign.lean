/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.WeightPacking

/-!
# Exponential sign loss after contracting all the link labels

At `t = β / (2N)`, the absolute partition function here takes an absolute value **after**
the link integrals of arXiv:1811.02817, equation `Yang_exp`. The numerator is the Wilson
integral by `hasSum_weight`. The denominator is finite. The general estimate applies
to both unitary groups. It concerns reweighting this particular dual ensemble.
-/

open Finset

noncomputable section

namespace LGT.DualWeights

variable {N d L : ℕ} [NeZero L]

/-- Sum of absolute weights after the whole link tensor network has been contracted. -/
def absolutePartition (N d L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  ∑' n : Occupations d L,
    ‖(taylor t n : ℂ) * weight N (fun p ↦ n (p, true)) (fun p ↦ n (p, false))‖

/-- Average sign (or phase) in the ensemble of occupations. -/
def averageSign (N d L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  partition N t (∅ : Finset (Plaquette d L)) / absolutePartition N d L t

theorem partition_le_absolutePartition (N d L : ℕ) [NeZero L] (t : ℝ) :
    partition N t (∅ : Finset (Plaquette d L)) ≤ absolutePartition N d L t := by
  have h := hasSum_weight N d L t
  simpa only [Complex.norm_real, Real.norm_of_nonneg (partition_pos _ _ _).le, absolutePartition]
    using h.norm_le_of_bounded h.summable.norm.hasSum fun _ ↦ le_rfl

theorem averageSign_pos (N d L : ℕ) [NeZero L] (t : ℝ) : 0 < averageSign N d L t :=
  div_pos (partition_pos _ _ _) ((partition_pos _ _ _).trans_le
    (partition_le_absolutePartition N d L t))

/-- **A negative occupation of bounded support forces exponential sign loss.**
For a charge projection the inserted copies must preserve charge. -/
theorem WilsonSeries.contracted_bound {t a : ℝ} {K : ℕ} (A : WilsonSeries N d L t)
    (ht : 0 ≤ t) (ha : 0 < a) (hK : 0 < K) (m : Occupations d L)
    (hk : #(occupiedLinks m) ≤ K)
    (hm : (taylor t m : ℂ) * weight N (fun p ↦ m (p, true)) (fun p ↦ m (p, false)) = -(a : ℂ))
    (hA : ∀ i n, A.factor (moveOccupation i m + n) = A.factor n) :
    A.Z ∅ / (∑' n, ‖(taylor t n : ℂ) *
      (A.factor n * weight N (fun p ↦ n (p, true)) (fun p ↦ n (p, false)))‖) ≤
        Real.exp (-(signRate N d K t a * (L : ℝ) ^ d)) := by
  have hw : activity N t ∅ m = -(a : ℂ) := by rw [activity, splitWeight_empty, hm]
  have hs := (A.expansion ∅).summable.norm
  have H (n : Occupations d L) : Prescribed ∅ 0 n := fun _ h ↦ (notMem_empty _ h).elim
  simp only [H, ite_true] at hs
  have h := sign_test_translates (B := fun _ ↦ Unit) A ht ha hK m ∅ (empty_subset _) hk hw hA
    (fun n _ ↦ weight N (fun p ↦ n (p, true)) (fun p ↦ n (p, false))) (fun _ _ _ ↦ True)
    (by simpa only [Fintype.sum_unique] using hs)
    (by
      intro T n _
      have he : T.biUnion (fun i ↦ moveSet i ∅) = ∅ := by ext e; simp [moveSet]
      rw [he, splitWeight_empty]
      simp)
  simpa only [Fintype.sum_unique] using h.2

/-- Any negative occupation gives an explicit rate for the `SU(N)` ensemble. -/
theorem averageSign_le_of_negative {t a : ℝ} {K : ℕ} (ht : 0 ≤ t) (ha : 0 < a)
    (hK : 0 < K) (m : Occupations d L) (hk : #(occupiedLinks m) ≤ K)
    (hm : (taylor t m : ℂ) * weight N (fun p ↦ m (p, true)) (fun p ↦ m (p, false)) = -(a : ℂ)) :
    averageSign N d L t ≤ Real.exp (-(signRate N d K t a * (L : ℝ) ^ d)) := by
  simpa only [averageSign, absolutePartition, fullSeries_factor, fullSeries_Z, one_mul] using
    (fullSeries N d L t).contracted_bound ht ha hK m hk hm (fun _ _ ↦ rfl)

end LGT.DualWeights

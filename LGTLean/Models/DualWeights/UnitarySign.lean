/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.AbsoluteResolution
import LGTLean.Models.DualWeights.UnitaryBalance

/-!
# Average signs of the `U(N)` Wilson expansion

The two independent orientations sum to the standard Wilson weight.
Projection to zero charge only decreases the absolute partition function,
giving the same rank-uniform reverse bound as for `SU(N)`.
-/

open Finset MeasureTheory

noncomputable section

namespace LGT.DualWeights

variable {N d L : ℕ} [NeZero L]

theorem Balanced.move {m : Occupations d L} (hm : Balanced m) (x : TorusSite d L) :
    Balanced (moveOccupation x m) := by
  intro z
  rw [← hm (z ∘ moveLink x), charge_prod, charge_prod, ← Equiv.prod_comp (moveFace x)]
  refine prod_congr rfl fun q _ ↦ ?_
  simp only [moveOccupation_apply, faceTrace, side_moveFace, Function.comp_apply]
  rfl

/-- The `U(N)` Wilson partition function, with `t = β/(2N)`. -/
def unitaryPartition (N d L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  ∫ U, boltzmann t (∅ : Finset (Plaquette d L)) (unitaryTrace U) ∂unitaryLinkMeasure N _

/-- Absolute partition function after contracting all labels. -/
def unitaryAbsolutePartition (N d L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  ∑' n : Occupations d L,
    ‖(taylor t n : ℂ) * unitaryWeight N (fun p ↦ n (p, true)) (fun p ↦ n (p, false))‖

def unitaryAverageSign (N d L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  unitaryPartition N d L t / unitaryAbsolutePartition N d L t

theorem hasSum_unitaryWeight (hN : 2 ≤ N) (d L : ℕ) [NeZero L] (t : ℝ) :
    HasSum (fun n : Occupations d L ↦ (taylor t n : ℂ) *
      unitaryWeight N (fun p ↦ n (p, true)) (fun p ↦ n (p, false)))
      (unitaryPartition N d L t : ℂ) := by
  refine ((unitarySeries hN d L t).expansion ∅).congr_fun fun n ↦ ?_
  rw [ite_eq_left (show Prescribed ∅ 0 n from fun _ h ↦ (notMem_empty _ h).elim),
    unitaryWeight_eq hN]
  rfl

theorem unitaryPartition_le_absolute (hN : 2 ≤ N) (d L : ℕ) [NeZero L] (t : ℝ) :
    unitaryPartition N d L t ≤ unitaryAbsolutePartition N d L t := by
  have hp : 0 < unitaryPartition N d L t := (unitarySeries hN d L t).pos _
  rw [← Real.norm_of_nonneg hp.le, ← Complex.norm_real]
  have h := hasSum_unitaryWeight hN d L t
  exact h.norm_le_of_bounded h.summable.norm.hasSum fun _ ↦ le_rfl

theorem unitaryAbsolutePartition_le (hN : 2 ≤ N) (d L : ℕ) [NeZero L] (t : ℝ) :
    unitaryAbsolutePartition N d L t ≤ absolutePartition N d L t := by
  refine Summable.tsum_le_tsum ?_ (hasSum_unitaryWeight hN d L t).summable.norm
    (hasSum_weight N d L t).summable.norm
  intro n
  rw [unitaryWeight_eq hN, mul_left_comm, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_neutral_le _)

/-- Sum of absolute values after all link integrations, before summing labels. -/
def unitaryResolvedAbsolutePartition (N d L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  ∑' n : Occupations d L, ∑ r, ‖(taylor t n : ℂ) * unitaryResolved N n r‖

def unitaryResolvedAverageSign (N d L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  unitaryPartition N d L t / unitaryResolvedAbsolutePartition N d L t

theorem hasSum_unitaryResolved (hN : 2 ≤ N) (d L : ℕ) [NeZero L] (t : ℝ) :
    HasSum (fun n : Occupations d L ↦ ∑ r, (taylor t n : ℂ) * unitaryResolved N n r)
      (unitaryPartition N d L t : ℂ) := by
  refine (hasSum_unitaryWeight hN d L t).congr_fun fun n ↦ ?_
  rw [← mul_sum, sum_unitaryResolved hN]

theorem unitary_sum_le (hN : 2 ≤ N) (t : ℝ) (n : Occupations d L) :
    ∑ r, ‖(taylor t n : ℂ) * unitaryResolved N n r‖ ≤
      ∑ r, ‖(taylor t n : ℂ) * resolved N n r‖ := by
  refine sum_le_sum fun r _ ↦ ?_
  rw [unitaryResolved_eq hN, mul_left_comm, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_neutral_le _)

theorem summable_norm_unitaryResolved (hN : 2 ≤ N) (d L : ℕ) [NeZero L] (t : ℝ) :
    Summable (fun n : Occupations d L ↦ ∑ r, ‖(taylor t n : ℂ) * unitaryResolved N n r‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)
    (unitary_sum_le hN t) (summable_norm_resolved _ _ _ _)

theorem unitaryPartition_le (hN : 2 ≤ N) (d L : ℕ) [NeZero L] (t : ℝ) :
    unitaryPartition N d L t ≤ unitaryResolvedAbsolutePartition N d L t := by
  have hp : 0 < unitaryPartition N d L t := (unitarySeries hN d L t).pos _
  rw [← Real.norm_of_nonneg hp.le, ← Complex.norm_real]
  exact (hasSum_unitaryResolved hN d L t).norm_le_of_bounded
    (summable_norm_unitaryResolved hN d L t).hasSum fun _ ↦ norm_sum_le _ _

theorem unitaryResolvedAverageSign_pos (hN : 2 ≤ N) (d L : ℕ) [NeZero L] (t : ℝ) :
    0 < unitaryResolvedAverageSign N d L t :=
  have hp : 0 < unitaryPartition N d L t := (unitarySeries hN d L t).pos ∅
  div_pos hp (hp.trans_le (unitaryPartition_le hN d L t))

theorem one_le_unitaryPartition (hN : 2 ≤ N) (d : ℕ) (hL : 2 ≤ L) (t : ℝ) :
    1 ≤ unitaryPartition N d L t := by
  refine one_le_boltzmann (unitaryLinkMeasure N _) unitaryTrace unitaryTrace_cont ?_ t
  intro p
  let n : Occupations d L := fun q ↦ if q = (p, true) then 1 else 0
  have hu (U : Link d L → UN N) :
      (∏ q, unitaryTrace U q ^ n q) = unitaryTrace U (p, true) := by
    simp [n]
  have hw : weight N (fun p ↦ n (p, true)) (fun p ↦ n (p, false)) = 0 := by
    rw [weight, ← integral_plaquette_zero hN hL p]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only
    simp [n]
  have h := unitary_moment hN n
  simpa only [hu, hw, mul_zero] using h

theorem exp_le_unitaryAverageSign (hN : 2 ≤ N) (d : ℕ) (hL : 2 ≤ L)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-(2 * t * N)) ^ Fintype.card (Plaquette d L) ≤ unitaryAverageSign N d L t := by
  have hp := one_le_unitaryPartition hN d hL t
  have hu := (unitaryAbsolutePartition_le hN d L t).trans (absolutePartition_le N d L ht)
  rw [unitaryAverageSign, le_div_iff₀ (zero_lt_one.trans_le
    (hp.trans (unitaryPartition_le_absolute hN d L t)))]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  rw [← mul_pow, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_pow]
  exact hp

theorem exp_le_unitaryResolvedAverageSign (hN : 2 ≤ N) (d : ℕ) (hL : 2 ≤ L)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-(4 * t * N)) ^ Fintype.card (Plaquette d L) ≤
      unitaryResolvedAverageSign N d L t := by
  have hp := one_le_unitaryPartition hN d hL t
  have hu := (Summable.tsum_le_tsum (unitary_sum_le hN t)
    (summable_norm_unitaryResolved hN d L t) (summable_norm_resolved N d L t)).trans
      (resolvedAbsolutePartition_le N d L ht)
  rw [unitaryResolvedAverageSign,
    le_div_iff₀ (zero_lt_one.trans_le (hp.trans (unitaryPartition_le hN d L t)))]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  rw [← mul_pow, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_pow]
  exact hp

end LGT.DualWeights

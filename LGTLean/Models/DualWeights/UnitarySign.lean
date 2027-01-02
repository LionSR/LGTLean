/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.AbsoluteResolution
import LGTLean.Models.DualWeights.UnitaryBalance

/-!
# The average sign of the Wilson expansion for the gauge group `U(N)`

Setting: `SU(N)` lattice gauge theory on the torus `(ℤ/L)^d`, with `U_p` the product of the link
variables around the plaquette `p`. In the expansion of the Wilson weight in powers of `tr U_p`
and `tr U_p†`, the occupation numbers `n_p`, `n̄_p` have the weight
`W(n, n̄) = ∫ ∏_p (tr U_p)^{n_p} (tr U_p†)^{n̄_p} dU` (`weight`), with the normalized Haar measure
on the links; here the gauge group is `U(N)`, with the weight `unitaryWeight`. The partition
function is `Z = ∫ ∏_p exp(2 t Re tr U_p) dU` with `t = β/(2N)`. The average sign is the quotient
of `Z` and the sum of the absolute values of the terms of its expansion. Two expansions are
considered: the sum over the occupations (`unitaryAverageSign`), and the sum over the occupations
and the representation labels of the links (`unitaryResolvedAverageSign`).

For `N ≥ 2`, `L ≥ 2` and `t ≥ 0`, with `P` the number of plaquettes, the two quotients are at
least `exp(-2 t N P)` and `exp(-4 t N P)`.

*Idea of the proof.* `Z ≥ 1`, since the traces have mean zero. The terms for `U(N)` are those for
`SU(N)` or zero, so the sums of absolute values are at most those for `SU(N)`.

## Main definitions

* `LGT.DualWeights.unitaryPartition`, `LGT.DualWeights.unitaryAverageSign`,
  `LGT.DualWeights.unitaryResolvedAverageSign`

## Main results

* `LGT.DualWeights.exp_le_unitaryAverageSign`, `LGT.DualWeights.exp_le_unitaryResolvedAverageSign`
-/

open Finset MeasureTheory

noncomputable section

namespace LGT.DualWeights

variable {N d L : ℕ} [NeZero L]

/-- A translate of a balanced occupation is balanced. -/
theorem Balanced.move {m : Occupations d L} (hm : Balanced m) (x : TorusSite d L) :
    Balanced (moveOccupation x m) := by
  intro z
  rw [← hm (z ∘ moveLink x), charge_prod, charge_prod, ← Equiv.prod_comp (moveFace x)]
  refine prod_congr rfl fun q _ ↦ ?_
  simp only [moveOccupation_apply, faceTrace, side_moveFace, Function.comp_apply]
  rfl

/-- The `U(N)` Wilson partition function `∫ ∏_p exp(2 t Re tr U_p) dU`, with `t = β/(2N)`. -/
def unitaryPartition (N d L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  ∫ U, boltzmann t (∅ : Finset (Plaquette d L)) (unitaryTrace U) ∂unitaryLinkMeasure N _

/-- The sum over the occupations `n` of the absolute values of `∏_q t^{n_q} / n_q!` times the
`U(N)` weight. -/
def unitaryAbsolutePartition (N d L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  ∑' n : Occupations d L,
    ‖(taylor t n : ℂ) * unitaryWeight N (fun p ↦ n (p, true)) (fun p ↦ n (p, false))‖

/-- The average sign of the expansion in occupations for `U(N)`: the partition function divided by
the sum of the absolute values of its terms. -/
def unitaryAverageSign (N d L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  unitaryPartition N d L t / unitaryAbsolutePartition N d L t

/-- The expansion of the `U(N)` partition function in occupations, for `N ≥ 2`. -/
theorem hasSum_unitaryWeight (hN : 2 ≤ N) (d L : ℕ) [NeZero L] (t : ℝ) :
    HasSum (fun n : Occupations d L ↦ (taylor t n : ℂ) *
      unitaryWeight N (fun p ↦ n (p, true)) (fun p ↦ n (p, false)))
      (unitaryPartition N d L t : ℂ) := by
  refine ((unitarySeries hN d L t).expansion ∅).congr_fun fun n ↦ ?_
  rw [ite_eq_left (show Prescribed ∅ 0 n from fun _ h ↦ (notMem_empty _ h).elim),
    unitaryWeight_eq hN]
  rfl

/-- The `U(N)` partition function is at most the sum of the absolute values of the terms of its
expansion in occupations. -/
theorem unitaryPartition_le_absolute (hN : 2 ≤ N) (d L : ℕ) [NeZero L] (t : ℝ) :
    unitaryPartition N d L t ≤ unitaryAbsolutePartition N d L t := by
  have hp : 0 < unitaryPartition N d L t := (unitarySeries hN d L t).pos _
  rw [← Real.norm_of_nonneg hp.le, ← Complex.norm_real]
  have h := hasSum_unitaryWeight hN d L t
  exact h.norm_le_of_bounded h.summable.norm.hasSum fun _ ↦ le_rfl

/-- The sum of the absolute values for `U(N)` is at most that for `SU(N)`, for `N ≥ 2`. -/
theorem unitaryAbsolutePartition_le (hN : 2 ≤ N) (d L : ℕ) [NeZero L] (t : ℝ) :
    unitaryAbsolutePartition N d L t ≤ absolutePartition N d L t := by
  refine Summable.tsum_le_tsum ?_ (hasSum_unitaryWeight hN d L t).summable.norm
    (hasSum_weight N d L t).summable.norm
  intro n
  rw [unitaryWeight_eq hN, mul_left_comm, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_neutral_le _)

/-- The sum over the occupations and the representation labels of the links of the absolute values
of the `U(N)` terms. -/
def unitaryResolvedAbsolutePartition (N d L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  ∑' n : Occupations d L, ∑ r, ‖(taylor t n : ℂ) * unitaryResolved N n r‖

/-- The average sign of the expansion in occupations and representation labels for `U(N)`: the
partition function divided by the sum of the absolute values of its terms. -/
def unitaryResolvedAverageSign (N d L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  unitaryPartition N d L t / unitaryResolvedAbsolutePartition N d L t

/-- The expansion of the `U(N)` partition function in occupations and representation labels, for
`N ≥ 2`. -/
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

/-- The `U(N)` partition function is at most the sum of the absolute values of the terms with
representation labels. -/
theorem unitaryPartition_le (hN : 2 ≤ N) (d L : ℕ) [NeZero L] (t : ℝ) :
    unitaryPartition N d L t ≤ unitaryResolvedAbsolutePartition N d L t := by
  have hp : 0 < unitaryPartition N d L t := (unitarySeries hN d L t).pos _
  rw [← Real.norm_of_nonneg hp.le, ← Complex.norm_real]
  exact (hasSum_unitaryResolved hN d L t).norm_le_of_bounded
    (summable_norm_unitaryResolved hN d L t).hasSum fun _ ↦ norm_sum_le _ _

/-- The average sign with representation labels is positive, for `N ≥ 2`. -/
theorem unitaryResolvedAverageSign_pos (hN : 2 ≤ N) (d L : ℕ) [NeZero L] (t : ℝ) :
    0 < unitaryResolvedAverageSign N d L t :=
  have hp : 0 < unitaryPartition N d L t := (unitarySeries hN d L t).pos ∅
  div_pos hp (hp.trans_le (unitaryPartition_le hN d L t))

/-- The `U(N)` partition function is at least `1`, for `N ≥ 2` and `L ≥ 2`. -/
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

/-- **Lower bound on the average sign for `U(N)`**: at least `e^{-2tN}` to the power of the number
of plaquettes, for `N ≥ 2`, `L ≥ 2` and `t ≥ 0`. -/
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

/-- **Lower bound on the average sign with representation labels for `U(N)`**: at least `e^{-4tN}`
to the power of the number of plaquettes, for `N ≥ 2`, `L ≥ 2` and `t ≥ 0`. -/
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

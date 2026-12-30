/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.PinchCancellation
import LGTLean.Models.DualWeights.UnitarySign

/-!
# Exponential sign loss with the representation labels

The sign test only has to inspect the label at one link of the five-cube
occupation. Its negative coefficient is at order 22 in every rank. By
packing isolated copies, one obtains exponential decay of the average sign
in the lattice volume for `SU(N)` and `U(N)` in all `d ≥ 3`. The question after
summing all labels in dimension three remains open.
-/

open Finset

noncomputable section

namespace LGT.DualWeights

variable {N d L : ℕ} [NeZero L]

/-- Magnitude of the negative term including its Taylor coefficient. -/
def pinchActivity (N : ℕ) (t : ℝ) : ℝ := t ^ 22 * (pairDimension N * (N : ℝ)⁻¹ ^ 21)

theorem pinchActivity_pos (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) : 0 < pinchActivity N t := by
  have : 0 < N := by omega
  have := pairDimension_pos hN
  unfold pinchActivity
  positivity

private theorem series_le_exp (hN : 2 ≤ N) (hd : 3 ≤ d) (hL : 3 ≤ L)
    {t : ℝ} (ht : 0 < t) (A : WilsonSeries N d L t)
    (hs : Summable fun n ↦ ∑ r, ‖(taylor t n : ℂ) * (A.factor n * resolved N n r)‖)
    (hA : ∀ i n, A.factor (moveOccupation i (Pinch.occupation hd L) + n) = A.factor n) :
    A.Z ∅ / (∑' n, ∑ r, ‖(taylor t n : ℂ) * (A.factor n * resolved N n r)‖) ≤
      Real.exp (-(signRate N d 43 t (pinchActivity N t) * (L : ℝ) ^ d)) := by
  refine A.resolvedSign_bound hN hs ht.le (pinchActivity_pos hN ht) (by decide)
    (Pinch.occupation hd L) (Pinch.selected hd L) (Pinch.card_occupied hd L)
    (Pinch.admissible N hd hL) ?_ hA
  rw [activity, Pinch.taylor_occupation hd hL, ← Pinch.resolved_eq_split hN hd hL,
    Pinch.resolved_occupation hN hd hL, pinchActivity]
  push_cast
  ring

/-- **Exponential decay in volume for the block weights of `SU(N)`.**
For `t = β/(2N) > 0` the rate is positive in three or more dimensions. -/
theorem resolvedAverageSign_le_exp (hN : 2 ≤ N) (hd : 3 ≤ d) (hL : 3 ≤ L)
    {t : ℝ} (ht : 0 < t) :
    resolvedAverageSign N d L t ≤ Real.exp
      (-(signRate N d 43 t (pinchActivity N t) * (L : ℝ) ^ d)) := by
  simpa only [fullSeries_Z, fullSeries_factor, one_mul, resolvedAverageSign,
    resolvedAbsolutePartition] using
    series_le_exp hN hd hL ht (fullSeries N d L t)
      (by simpa only [fullSeries_factor, one_mul] using summable_norm_resolved N d L t)
      (fun _ _ ↦ rfl)

/-- **Exponential decay for the `U(N)` block weights** of arXiv:1811.02817,
equation `final_form`, with the same upper bound as for `SU(N)`. -/
theorem unitaryResolvedAverageSign_le_exp (hN : 2 ≤ N) (hd : 3 ≤ d) (hL : 3 ≤ L)
    {t : ℝ} (ht : 0 < t) :
    unitaryResolvedAverageSign N d L t ≤ Real.exp
      (-(signRate N d 43 t (pinchActivity N t) * (L : ℝ) ^ d)) := by
  have hs := summable_norm_unitaryResolved hN d L t
  simp only [unitaryResolved_eq hN] at hs
  simp only [unitaryResolvedAverageSign, unitaryResolvedAbsolutePartition, unitaryResolved_eq hN]
  exact series_le_exp hN hd hL ht (unitarySeries hN d L t) hs
    fun i ↦ ((Pinch.balanced hd L).move i).neutral_add

/-- One strictly positive rate works for both groups and every period. -/
theorem exists_resolvedAverageSign_rate (hN : 2 ≤ N) (hd : 3 ≤ d) {t : ℝ} (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L], 3 ≤ L →
      max (resolvedAverageSign N d L t) (unitaryResolvedAverageSign N d L t) ≤
        Real.exp (-(c * (L : ℝ) ^ d)) :=
  ⟨_, signRate_pos (N := N) (d := d) (K := 43) (t := t) (by decide)
    (pinchActivity_pos hN ht), fun L _ hL ↦
      max_le (resolvedAverageSign_le_exp hN hd hL ht)
        (unitaryResolvedAverageSign_le_exp hN hd hL ht)⟩

end LGT.DualWeights

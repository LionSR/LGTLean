/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.OrderedChain

/-!
# A tail certificate for the loop matrices

A jump over the penultimate site can be bounded by the shorter
jump starting there. This explains why the weak-column region
only has to start one site before the cut.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

variable {i j k l : Fin (n + 1)} {σ C : ℝ}

theorem tail_budget (pf : PerronFor (Fin (n + 1))) (hc : 0 ≤ C)
    (hk : i.val + 1 = k.val)
    (hf : ∀ j, i ≤ j → Q.columnAt s n t j ≤ C) :
    TailBudget (Q.mat s n t) k C := by
  have ha := (Q.first_band s n t pf).toColumnZ
  have hn (j) (hj : i ≤ j) : ∑ z, |Q.mat s n t z j| ≤ C :=
    (Q.abs_col s n t pf j).trans (hf j hj)
  refine ⟨hc, fun j hj ↦ (beyond_le _ k j).trans (hn j (by omega)), ?_⟩
  intro j hj
  rcases hj with hj | hj
  · exact ha.exit_cost (hn j (by omega)) (by omega)
  · have hb := ha.off_cost (hn i le_rfl) (show k ≠ i by omega)
    rw [Q.left_one s n t k i hk, abs_neg, abs_of_nonneg (firstEntry_nonneg _ _ _ _)] at hb
    rw [ha.exit_two hj, Q.left_two _ _ _ _ _ hj, abs_neg, abs_of_nonneg (secondSize_nonneg _)]
    have he := Q.back_two s n t j k hj
    rw [show k.val - 1 = i.val by omega] at he
    exact he.trans hb

theorem weak_volume (pf : PerronFor (Fin (n + 1))) (hq : Q.Arranged)
    (hr : σ ≤ Q.stepScale n t ^ 2) (h : i.val + 1 = j.val)
    (hc : Q.columnAt s n t j ≤ 9 * σ / 20) :
    15 * Q.volumeAt n j ≤ 2 * Q.stepScale n t := by
  have ha := Q.first_band s n t pf
  have hm := ha.off_cost ((Q.abs_col s n t pf j).trans hc) (show i ≠ j by omega)
  rw [ha.one _ _ h, abs_neg] at hm
  have hv := ha.pos j (show 0 < j.val by omega)
  have hp := Q.rate_margin s n t hq j
  apply le_of_mul_le_mul_right _ (Q.stepScale_pos n t)
  linarith only [mul_lt_mul_of_pos_right hp hv,
    (le_abs_self _).trans hm, hr, sq_nonneg (Q.stepScale n t)]

theorem end_cut (pf : PerronFor (Fin (n + 1))) (hq : Q.Arranged)
    (hs : 0 < σ) (hr : σ ≤ Q.stepScale n t ^ 2)
    (hi : 1 ≤ i.val) (hj : i.val + 1 = j.val) (hl : j.val + 1 = l.val)
    (hf : ∀ b k, i ≤ k → Q.columnAt b n t k ≤ 9 * σ / 20) :
    EndCut (Q.mat s n t) (Q.mat (!s) n t) (Q.volumeAt n) (Q.stepScale n t) σ j :=
  Or.inr ⟨by omega, l, hl, Q.weak_volume s n t pf hq hr hj (hf _ _ (by omega)),
    Q.weak_volume s n t pf hq hr hl (hf _ _ (by omega)),
    Q.tail_budget s n t pf (by positivity) hj (hf _),
    Q.tail_budget (!s) n t pf (by positivity) hj (hf _)⟩

end LGT.SU3Vertex.LoopChart.LoopChain

end

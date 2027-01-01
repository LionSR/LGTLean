/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ExteriorFlux.Forests

/-!
# An energy bound for reducing a flux network to a forest

Given any network of irreducible labels, there is a forest of exterior
labels on a subset of its links with the same central divergence.
Discarding each link saves at least its weight times `linkPrice N`
in the total comparison. To prove this, subtract that price from each
occupied link. The remaining Casimir cost still has nonpositive
second difference away from zero.

This is a deduction from the electric normalization in
arXiv:hep-lat/0107007v2, Appendix A.3, (56)–(59). No vertex
intertwiners are chosen in the reduction.
-/

open Finset

noncomputable section

namespace LGT.RepFunctions

variable {N : ℕ} [NeZero N] {V E : Type*} [DecidableEq V] [Fintype E]
  {Λ : Lattice V E} {w : E → ℝ}

/-- The price remaining after paying for one occupied link. -/
def adjustedCost (x : ZMod N) : ℝ :=
  fluxCost x - if x = 0 then 0 else linkPrice N

theorem adjustedCost_nonneg (hN : 2 ≤ N) (x : ZMod N) : 0 ≤ adjustedCost x := by
  by_cases hx : x = 0
  · simp [hx, adjustedCost, fluxCost_zero]
  have h := fluxCost_add_gap hx (neg_ne_zero.mpr hx)
  rw [add_neg_cancel, fluxCost_zero, zero_add, fluxCost_neg] at h
  have hh := two_mul_linkPrice_le hN
  rw [adjustedCost, ite_eq_right hx]
  linarith

theorem adjustedCost_concavity (hN : 2 ≤ N) (x : ZMod N) (hx : x ≠ 0) :
    adjustedCost (x + 1) + adjustedCost (x - 1) ≤ 2 * adjustedCost x := by
  have h := fluxCost_second_difference x hx
  have hp := (linkPrice_bounds hN).1
  have hl : linkPrice N ≤ ((N : ℝ) + 1) / N := by
    unfold linkPrice
    exact mul_le_of_le_one_right (by positivity) (by split_ifs <;> norm_num)
  simp only [adjustedCost, ite_eq_right hx]
  split_ifs with h₁ h₂
  · have hh : (2 : ZMod N) = 0 := by
      rw [← one_add_one_eq_two, ← sub_eq_zero.mp h₂]
      simpa only [sub_eq_zero.mp h₂] using h₁
    have hle := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 N).mp (by exact_mod_cast hh))
    have he : N = 2 := by omega
    have hz : 2 * linkPrice N = ((N : ℝ) + 1) / N := by norm_num [he, linkPrice]
    linarith only [h, hz]
  all_goals linarith only [h, hp, hl]

/-- At fixed divergence one can remove cycles without increasing
the adjusted cost or introducing a single new link. -/
theorem exists_subforest [DecidableEq E] (hN : 2 ≤ N) (hw : ∀ e, 0 < w e)
    (l : E → ZMod N) :
    ∃ k : E → ZMod N, Λ.divergence k = Λ.divergence l ∧ (∀ e, l e = 0 → k e = 0) ∧
      (Λ.sublattice (univ.filter fun e ↦ k e ≠ 0) id).IsForest ∧
      (∑ e, w e * adjustedCost (k e)) ≤ ∑ e, w e * adjustedCost (l e) := by
  refine Lattice.exists_subforest_of_concave (a := 1)
    (b := fun e y ↦ w e * adjustedCost y) (c := fun e y ↦ w e * fluxCost y)
    (δ := fun e ↦ w e * ((N : ℝ) + 1) / (2 * N)) ?_ (fluxCost_concavity w)
    (fun e ↦ by have := hw e; positivity) l
  intro e x hx
  rw [← mul_add, mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (adjustedCost_concavity hN x hx) (hw e).le

variable {ι : Type*} {C : ι → ℝ} {q : ι → ZMod N} {A : ZMod N → ι}

/-- The adjusted comparison includes nontrivial representations
of zero central character. -/
theorem IsFluxMinimum.adjustedCost_le [DecidableEq ι] (h : IsFluxMinimum C q A)
    (hN : 2 ≤ N) (J : ι) :
    adjustedCost (q J) ≤ C J - if J ≠ A 0 then linkPrice N else 0 := by
  by_cases hJ : J = A 0
  · simp [hJ, h.zero, h.right_inv 0, adjustedCost, fluxCost_zero]
  rw [ite_eq_left hJ, adjustedCost]
  by_cases hz : q J = 0
  · have hh := h.separation J (by rwa [hz])
    have hl := (linkPrice_le_gap hN (q J)).trans (splittingGap_le_separation _)
    rw [ite_eq_left hz]
    linarith
  rw [ite_eq_right hz]
  exact sub_le_sub (h.le J) le_rfl

/-- A forest on a subset of the original support gives a lower
bound on the energy, plus a fixed price per discarded link. -/
theorem IsFluxMinimum.exists_forest [DecidableEq E] [DecidableEq ι]
    (h : IsFluxMinimum C q A) (hN : 2 ≤ N) (hw : ∀ e, 0 < w e) (J : E → ι) :
    ∃ k : E → ZMod N, Λ.divergence k = Λ.divergence (fun e ↦ q (J e)) ∧
      (∀ e, q (J e) = 0 → k e = 0) ∧
      (Λ.sublattice (univ.filter fun e ↦ k e ≠ 0) id).IsForest ∧
      (∑ e, w e * fluxCost (k e)) + linkPrice N *
        ((∑ e ∈ univ.filter fun e ↦ J e ≠ A 0, w e) -
          ∑ e ∈ univ.filter fun e ↦ k e ≠ 0, w e) ≤ ∑ e, w e * C (J e) := by
  obtain ⟨k, hd, hz, hF, hk⟩ := exists_subforest (Λ := Λ) hN hw (fun e ↦ q (J e))
  refine ⟨k, hd, hz, hF, ?_⟩
  have he := hk.trans (sum_le_sum fun e _ ↦
    mul_le_mul_of_nonneg_left (h.adjustedCost_le hN (J e)) (hw e).le)
  simp only [adjustedCost, mul_sub, sum_sub_distrib] at he
  rw [mul_sub, mul_sum, mul_sum, sum_filter, sum_filter]
  have hf (p : E → Prop) [DecidablePred p] :
      (∑ e, w e * (if p e then linkPrice N else 0)) =
      ∑ e, if p e then linkPrice N * w e else 0 := by
    exact sum_congr rfl fun e _ ↦ by split <;> ring
  have hi (e) : (if k e = 0 then 0 else linkPrice N) =
      if k e ≠ 0 then linkPrice N else 0 := by by_cases h : k e = 0 <;> simp [h]
  simp only [hi] at he
  rw [hf, hf] at he
  linarith only [he]

end LGT.RepFunctions

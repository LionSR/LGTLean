/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ExteriorFlux.Paths

/-!
# Rigidity just above the electric minimum

On every graph an irreducible label other than the minimizing exterior
power costs at least two extra Casimir units. For a pair of opposite
nonzero central charges an additional occupied link also has a fixed
cost. Below that cost every label is fixed by one shortest path.
The normalization is that of arXiv:hep-lat/0107007v2, Appendix A.3,
(56)–(59).
-/

open Finset

noncomputable section

namespace LGT.RepFunctions

variable {N : ℕ} [NeZero N] {V E : Type*} [DecidableEq V] [Fintype E]
  {Λ : Lattice V E} {w : E → ℝ}

open LGT.Lattice

namespace IsFluxMinimum

variable {ι : Type*} {C : ι → ℝ} {q : ι → ZMod N} {A : ZMod N → ι}
    (h : IsFluxMinimum C q A)

include h

/-- The central transport energy is a lower bound for the full cost
of any assignment with the given divergence. -/
theorem centralMinimum_le_sum {Q : V → ZMod N} {J : E → ι}
    (hJ : Λ.divergence (fun e ↦ q (J e)) = Q) (hw : ∀ e, 0 ≤ w e) :
    centralMinimum Λ w Q ≤ ∑ e, w e * C (J e) := by
  rw [← hJ]
  exact (centralMinimum_le Λ w _).trans (sum_le_sum fun e _ ↦
    mul_le_mul_of_nonneg_left (h.le (J e)) (hw e))

/-- Each departure from the exterior representation costs at least
two units above the central minimum, times the weight of the link. -/
theorem centralMinimum_add_count_le [DecidableEq ι] {Q : V → ZMod N} {J : E → ι}
    (hJ : Λ.divergence (fun e ↦ q (J e)) = Q) (hw : ∀ e, 0 ≤ w e) :
    centralMinimum Λ w Q + 2 * ∑ e ∈ univ.filter (fun e ↦ J e ≠ A (q (J e))), w e ≤
      ∑ e, w e * C (J e) := by
  rw [← hJ, mul_sum, sum_filter]
  refine le_trans (add_le_add_left (centralMinimum_le Λ w (fun e ↦ q (J e))) _) ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun e _ ↦ ?_
  split_ifs with he
  · have hh : (2 : ℝ) ≤ exteriorSeparation N (q (J e)).val := by
      exact_mod_cast exteriorSeparation_ge_two (q (J e)).val_lt
    rw [mul_comm 2, ← mul_add]
    exact mul_le_mul_of_nonneg_left ((add_le_add_right hh _).trans (h.separation _ he)) (hw e)
  rw [add_zero]
  exact mul_le_mul_of_nonneg_left (h.le _) (hw e)

/-- At unit weights, within two units of the central minimum all
labels have to be exterior powers. -/
theorem exterior_of_lt {Q : V → ZMod N} {J : E → ι}
    (hJ : Λ.divergence (fun e ↦ q (J e)) = Q)
    (hlt : ∑ e, C (J e) < centralMinimum Λ (fun _ ↦ 1) Q + 2) :
    ∀ e, J e = A (q (J e)) := by
  classical
  intro e
  by_contra he
  have hh := h.centralMinimum_add_count_le (w := fun _ ↦ 1) hJ (fun _ ↦ zero_le_one)
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at hh
  have hp : (1 : ℝ) ≤ (univ.filter fun i ↦ J i ≠ A (q (J i))).card :=
    Nat.one_le_cast.mpr (card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩⟩)
  linarith only [hh, hp, hlt]

variable [Finite V] {x y : V} {a : ZMod N}

/-- Below the cost of one additional link, a configuration with a
pair of opposite charges consists entirely of the oriented exterior
labels of one shortest path. All other links have the trivial label. -/
theorem shortest_path_of_lt [DecidableEq E] (hN : 2 ≤ N) (ha : a ≠ 0) {J : E → ι}
    (hJ : Λ.divergence (fun e ↦ q (J e)) = pairCharge x y a) {d : ℕ}
    (hd : ∀ p : Λ.Path x y, d ≤ p.length)
    (hlt : ∑ e, C (J e) < d * fluxCost a + linkPrice N) :
    ∃ p : Λ.Path x y, p.length = d ∧ p.links.card = p.length ∧
      ∀ e, J e = A (p.flow e • a) := by
  classical
  let S := univ.filter fun e ↦ J e ≠ A 0
  have hn : S.card ≤ d := by
    by_contra! hne
    have hc := h.pair_count hN ha hJ hd
    have hb : (1 : ℝ) ≤ (S.card : ℝ) - d := by
      rw [le_sub_iff_add_le, add_comm]
      exact_mod_cast hne
    have hp : 0 ≤ linkPrice N := le_trans (by norm_num) (linkPrice_bounds hN).1
    have hh := le_mul_of_one_le_right hp hb
    exact hlt.not_ge ((add_le_add_right hh _).trans hc)
  obtain ⟨p, hp, he, _⟩ := h.exists_path hN (w := fun _ ↦ 1) (fun _ ↦ one_pos) ha hJ
  have hs : p.links ⊆ S := by
    intro e hh
    exact mem_filter.mpr ⟨mem_univ _, fun h' ↦ he _ hh (by rw [h', h.right_inv 0])⟩
  have hl : p.length = d := le_antisymm (hp ▸ (card_le_card hs).trans hn) (hd p)
  have heq : (fun e ↦ q (J e)) = fun e ↦ p.flow e • a := by
    refine eq_of_pairCharge_of_card_le ha hJ (p.divergence_smul_eq_pairCharge a)
      (Y := S) (fun r ↦ hn.trans (hd r)) ?_ ?_
    · intro e he'
      have h' : J e = A 0 := by simpa [S] using he'
      rw [h', h.right_inv 0]
    intro e he'
    rw [p.flow_eq_zero_of_notMem_links (fun h ↦ he' (hs h)), zero_smul]
  have hmin := centralMinimum_pair ha p (fun r ↦ hl.le.trans (hd r))
  rw [hl] at hmin
  have hA := h.exterior_of_lt hJ (hlt.trans_le (by
    rw [hmin]
    exact add_le_add_right (linkPrice_bounds hN).2 _))
  exact ⟨p, hl, hp, fun e ↦ (hA e).trans (congrArg A (congrFun heq e))⟩

end IsFluxMinimum

end LGT.RepFunctions

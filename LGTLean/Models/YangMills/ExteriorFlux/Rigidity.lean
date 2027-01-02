/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ExteriorFlux.Paths

/-!
# Configurations slightly above the least electric energy

*Setting.* The irreducible representations `J` of `SU(N)` have the quadratic Casimir `C J` and the
residue `q J ∈ ℤ/N` by which the centre acts. In the class of a residue `x` there is a unique
representation `A x` of least Casimir, the exterior power of degree `k`, `0 ≤ k < N` the
representative of `x`, with the Casimir `fluxCost x = (N + 1) k (N - k) / (2 N)`. These facts, with
a gap to the other representations of the class, are collected in `IsFluxMinimum C q A`
(`Characters.lean`).

Assign a representation `J e` to every link `e` of a finite lattice, and let the residues `q (J e)`
have the divergence `Q`, outgoing minus incoming, at the vertices. For link weights `w` the electric
energy is `∑_e w_e C (J e)`, and `centralMinimum Λ w Q` is the least value of
`∑_e w_e fluxCost (l e)` over the fluxes `l : E → ℤ/N` of divergence `Q`.

For `w ≥ 0` every link whose representation is not the least one of its class costs at least two
more units:
`centralMinimum Λ w Q + 2 ∑_{e nonminimal} w_e ≤ ∑_e w_e C (J e)`. For unit weights and two charges
`a ≠ 0` at `x` and `-a` at `y`, at the distance `d`, an energy below `d · fluxCost a + linkPrice N`
forces `J` to be given by one shortest path: the links of the path have the representation of
residue `± a`, according to their direction, and all other links the trivial one. The normalization
is that of arXiv:hep-lat/0107007v2, Appendix A.3, (56)–(59).

## Main results

* `LGT.RepFunctions.IsFluxMinimum.centralMinimum_add_count_le`: the cost of nonminimal
  representations.
* `LGT.RepFunctions.IsFluxMinimum.shortest_path_of_lt`: the configurations near the minimum.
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

/-- For weights `w ≥ 0` the electric energy of an assignment of representations is at least the
least energy of a flux of residues with the same divergence. -/
theorem centralMinimum_le_sum {Q : V → ZMod N} {J : E → ι}
    (hJ : Λ.divergence (fun e ↦ q (J e)) = Q) (hw : ∀ e, 0 ≤ w e) :
    centralMinimum Λ w Q ≤ ∑ e, w e * C (J e) := by
  rw [← hJ]
  exact (centralMinimum_le Λ w _).trans (sum_le_sum fun e _ ↦
    mul_le_mul_of_nonneg_left (h.le (J e)) (hw e))

/-- For weights `w ≥ 0` the electric energy exceeds the central minimum by at least twice the total
weight of the links whose representation is not the one of least Casimir in its residue class. -/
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

/-- For unit weights, if the electric energy is below the central minimum plus two, then every link
has the representation of least Casimir in its residue class, an exterior power. -/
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

/-- **Rigidity near the minimum.** Let `N ≥ 2`, let the residues have the divergence `a ≠ 0` at `x`
and `-a` at `y`, and let every path from `x` to `y` have at least `d` links. If the energy for unit
weights is below `d · fluxCost a + linkPrice N`, then there is a path of length `d` without repeated
links such that `J e` is the representation of least Casimir of the residue `a` or `-a` on its
links, according to the direction, and trivial on all others. -/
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

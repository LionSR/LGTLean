/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.ConcaveTransport
import LGTLean.Models.YangMills.ExteriorFlux.Cuts

/-!
# Forests of electric flux in SU(N)

Price a unit of central flux `k` by the Casimir of the corresponding
exterior power, as in arXiv:hep-lat/0107007v2, Appendix A.3, (56)–(59).
This price has a constant second difference away from zero. Each
cycle of nonzero residues therefore costs a positive amount above
the minimum at fixed divergence. In particular every minimizer is
supported on a forest. These statements concern a finite optimization
over residues. The comparison with a prescribed irreducible label
on each oriented link is one-sided.
-/

open Finset

noncomputable section

namespace LGT.RepFunctions

variable {N : ℕ} [NeZero N] {V E : Type*} [DecidableEq V] [Fintype E]
  {Λ : Lattice V E} {w : E → ℝ}

/-- The Casimir formula has constant second difference in each
nonzero residue, including the two neighbors of zero. -/
theorem fluxCost_second_difference (x : ZMod N) (hx : x ≠ 0) :
    fluxCost (x + 1) + fluxCost (x - 1) + ((N : ℝ) + 1) / N = 2 * fluxCost x := by
  have hx0 : 1 ≤ x.val := Nat.one_le_iff_ne_zero.mpr (mt (ZMod.val_eq_zero x).mp hx)
  have hn := x.val_lt
  have h1 : (1 : ZMod N).val = 1 := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have hs : (x - 1).val = x.val - 1 := by rw [ZMod.val_sub (by omega), h1]
  simp only [fluxCost, exteriorCasimir, hs, Nat.cast_sub hx0, Nat.cast_one, ZMod.val_add, h1]
  rcases lt_or_eq_of_le (show x.val + 1 ≤ N by omega) with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.cast_add, Nat.cast_one]
    ring
  have h' : (x.val : ℝ) = N - 1 := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h
  rw [h, Nat.mod_self, Nat.cast_zero, h']
  ring

omit [DecidableEq V] [Fintype E] in
theorem fluxCost_concavity (w : E → ℝ) (e : E) (x : ZMod N) (hx : x ≠ 0) :
    w e * fluxCost (x + 1) + w e * fluxCost (x - 1) + 2 * (w e * ((N : ℝ) + 1) / (2 * N)) ≤
      2 * (w e * fluxCost x) := by
  have h := congrArg (w e * ·) (fluxCost_second_difference x hx)
  apply le_of_eq
  convert h using 1 <;> ring

/-- Among all central fluxes of divergence `Q`, take the least
weighted exterior Casimir. All applications provide a feasible flow. -/
def centralMinimum (Λ : Lattice V E) (w : E → ℝ) (Q : V → ZMod N) : ℝ :=
  sInf ((fun l : E → ZMod N ↦ ∑ e, w e * fluxCost (l e)) '' {l | Λ.divergence l = Q})

theorem centralMinimum_le (Λ : Lattice V E) (w : E → ℝ) (l : E → ZMod N) :
    centralMinimum Λ w (Λ.divergence l) ≤ ∑ e, w e * fluxCost (l e) :=
  csInf_le ((Set.toFinite _).bddBelow) ⟨l, rfl, rfl⟩

/-- Any cycle of nonzero residues gives a definite excess electric
energy, proportional to its weighted length. -/
theorem centralMinimum_add_cycle_le [DecidableEq E] (w : E → ℝ)
    (l : E → ZMod N) {x : V} (p : Λ.Path x x) (hp : p.links.card = p.length)
    (hl : ∀ e ∈ p.links, l e ≠ 0) :
    centralMinimum Λ w (Λ.divergence l) +
      (∑ e ∈ p.links, w e) * ((N : ℝ) + 1) / (2 * N) ≤ ∑ e, w e * fluxCost (l e) := by
  obtain ⟨k, hk, _, h⟩ := Lattice.exists_lower_cost_on_cycle
    (c := fun e y ↦ w e * fluxCost y) (a := (1 : ZMod N))
    (δ := fun e ↦ w e * ((N : ℝ) + 1) / (2 * N)) (fluxCost_concavity w) p hp hl
  have hmin := centralMinimum_le Λ w k
  rw [hk] at hmin
  rw [sum_mul, Finset.sum_div]
  exact (add_le_add_left hmin _).trans h

/-- The support of every minimizing central flux is a forest. -/
theorem isForest_of_centralMinimum [DecidableEq E] (hw : ∀ e, 0 < w e)
    {l : E → ZMod N} (h : ∑ e, w e * fluxCost (l e) = centralMinimum Λ w (Λ.divergence l)) :
    (Λ.sublattice (univ.filter fun e ↦ l e ≠ 0) id).IsForest := by
  refine Lattice.isForest_of_minimum
    (c := fun e y ↦ w e * fluxCost y) (a := (1 : ZMod N))
    (δ := fun e ↦ w e * ((N : ℝ) + 1) / (2 * N)) (fluxCost_concavity w)
    (fun e ↦ by have := hw e; have := NeZero.pos N; positivity) ?_ (fun _ he ↦ (mem_filter.mp he).2)
  intro k hk
  rw [h, ← hk]
  exact centralMinimum_le Λ w k

/-- Existence of a minimizing forest for any realizable charges.
The graph may be disconnected. -/
theorem exists_minimizing_forest [DecidableEq E] (hw : ∀ e, 0 < w e)
    (l : E → ZMod N) :
    ∃ k : E → ZMod N, Λ.divergence k = Λ.divergence l ∧
      (Λ.sublattice (univ.filter fun e ↦ k e ≠ 0) id).IsForest ∧
      (∑ e, w e * fluxCost (k e)) = centralMinimum Λ w (Λ.divergence l) := by
  let S := {k | Λ.divergence k = Λ.divergence l}
  let c := fun k : E → ZMod N ↦ ∑ e, w e * fluxCost (k e)
  obtain ⟨k, hk, hm⟩ := Set.exists_min_image S c (Set.toFinite _) ⟨l, rfl⟩
  have hd : Λ.divergence k = Λ.divergence l := hk
  have he : c k = centralMinimum Λ w (Λ.divergence l) := by
    refine le_antisymm (le_csInf ⟨_, k, hk, rfl⟩ ?_) (hd ▸ centralMinimum_le Λ w k)
    rintro _ ⟨j, hj, rfl⟩
    exact hm j hj
  exact ⟨k, hd, isForest_of_centralMinimum hw (by rw [hd]; exact he), he⟩

end LGT.RepFunctions

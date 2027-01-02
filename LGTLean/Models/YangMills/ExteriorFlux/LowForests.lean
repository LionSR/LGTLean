/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ExteriorFlux.Rigidity

/-!
# The support of a configuration of low electric energy is a forest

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

Let `N ≥ 2` and `w_e ≥ δ > 0`. If the energy is below `centralMinimum Λ w Q + linkPrice N · δ`, then
every `J e` is the representation of least Casimir in its residue class, and the links with a
nontrivial representation contain no cycle. The sources may be at any number of vertices. For two
charges `a ≠ 0` at `x` and `-a` at `y` these links form a path from `x` to `y`, and the energy is
its weight times `fluxCost a`. The normalization of the Casimir is that of arXiv:hep-lat/0107007v2,
Appendix A.3, (56)–(59).

## Main results

* `LGT.RepFunctions.IsFluxMinimum.forest_of_weighted_lt`: the general statement.
* `LGT.RepFunctions.IsFluxMinimum.path_of_weighted_lt`: two opposite charges.
-/

open Finset LGT.Lattice

noncomputable section

namespace LGT.RepFunctions.IsFluxMinimum

variable {N : ℕ} [NeZero N] {V E : Type*} [DecidableEq V] [Fintype E]
  {Λ : Lattice V E} {w : E → ℝ} {δ : ℝ} {Q : V → ZMod N}
  {ι : Type*} {C : ι → ℝ} {q : ι → ZMod N} {A : ZMod N → ι}
  (h : IsFluxMinimum C q A) {J : E → ι}

include h

/-- For weights `w ≥ 0`, if the energy is below the central minimum plus `2 w_e`, then the link `e`
has the representation of least Casimir in its residue class. -/
theorem exterior_of_weighted_lt (hw : ∀ e, 0 ≤ w e)
    (hJ : Λ.divergence (fun e ↦ q (J e)) = Q) {e : E}
    (hlt : ∑ i, w i * C (J i) < centralMinimum Λ w Q + 2 * w e) :
    J e = A (q (J e)) := by
  classical
  by_contra he
  refine hlt.not_ge (le_trans ?_ (h.centralMinimum_add_count_le hJ hw))
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (single_le_sum (f := w) (fun i _ ↦ hw i) (mem_filter.mpr ⟨mem_univ _, he⟩))
    (by norm_num)) _

variable [DecidableEq E]

/-- Let `N ≥ 2` and `w_e ≥ δ > 0`. An assignment with an energy below
`centralMinimum Λ w Q + linkPrice N · δ` consists of representations of least Casimir in their
residue classes, and the links with a nonzero Casimir contain no cycle, for an arbitrary divergence
`Q`. -/
theorem forest_of_weighted_lt (hN : 2 ≤ N) (hδ : 0 < δ) (hw : ∀ e, δ ≤ w e)
    (hJ : Λ.divergence (fun e ↦ q (J e)) = Q)
    (hlt : ∑ e, w e * C (J e) < centralMinimum Λ w Q + linkPrice N * δ) :
    (∀ e, J e = A (q (J e))) ∧
      (Λ.sublattice (univ.filter fun e ↦ C (J e) ≠ 0) id).IsForest := by
  classical
  have hw' (e) := hδ.trans_le (hw e)
  have hc : 0 ≤ linkPrice N := le_trans (by norm_num) (linkPrice_bounds hN).1
  refine ⟨fun e ↦ h.exterior_of_weighted_lt (fun i ↦ (hw' i).le) hJ
    (hlt.trans_le (add_le_add_right (mul_le_mul (linkPrice_bounds hN).2 (hw e) hδ.le
      (by norm_num)) _)), ?_⟩
  obtain ⟨k, hd, hz, hF, hl⟩ := h.exists_forest (Λ := Λ) hN hw' J
  let S := univ.filter fun e ↦ J e ≠ A 0
  let Y := univ.filter fun e ↦ k e ≠ 0
  have hs : (univ.filter fun e ↦ C (J e) ≠ 0) = S := by
    ext e
    simp [S, h.zero_iff]
  have hy : Y ⊆ S := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _, fun he' ↦ (mem_filter.mp he).2
      (hz e (by rw [he', h.right_inv 0]))⟩
  have heq : S = Y := by
    refine Subset.antisymm (fun e he ↦ by_contra fun hn ↦ ?_) hy
    have hh : δ ≤ (∑ e ∈ S, w e) - ∑ e ∈ Y, w e := by
      rw [← sum_sdiff_eq_sub hy]
      exact (hw e).trans (single_le_sum (fun i _ ↦ (hw' i).le) (mem_sdiff.mpr ⟨he, hn⟩))
    have hm := centralMinimum_le Λ w k
    rw [hd, hJ] at hm
    exact hlt.not_ge ((add_le_add hm (mul_le_mul_of_nonneg_left hh hc)).trans hl)
  rw [hs, heq]
  exact hF

variable [Finite V] {x y : V} {a : ZMod N}

/-- Let `N ≥ 2`, `w_e ≥ δ > 0` and let the charges be `a ≠ 0` at `x` and `-a` at `y`. An assignment
with an energy below the central minimum plus `linkPrice N · δ` is given by a path from `x` to `y`,
without repeated links and without cycles: the links with a nonzero Casimir are those of the path,
they carry the residue `± a`, and the energy is `(∑_{e ∈ p} w_e) · fluxCost a`. -/
theorem path_of_weighted_lt (hN : 2 ≤ N) (ha : a ≠ 0)
    (hδ : 0 < δ) (hw : ∀ e, δ ≤ w e)
    (hJ : Λ.divergence (fun e ↦ q (J e)) = pairCharge x y a)
    (hlt : ∑ e, w e * C (J e) <
      centralMinimum Λ w (pairCharge x y a) + linkPrice N * δ) :
    ∃ p : Λ.Path x y, p.links.card = p.length ∧
      (univ.filter fun e ↦ C (J e) ≠ 0) = p.links ∧
      (Λ.sublattice p.links id).IsForest ∧ (∀ e, J e = A (p.flow e • a)) ∧
      ∑ e, w e * C (J e) = (∑ e ∈ p.links, w e) * fluxCost a := by
  obtain ⟨hA, hF⟩ := h.forest_of_weighted_lt hN hδ hw hJ hlt
  obtain ⟨p, hp, _, hf⟩ := exists_path_of_isForest ha hJ (fun e he ↦ by
    have he' : J e = A 0 := by simpa [h.zero_iff] using he
    rw [he', h.right_inv 0]) hF
  have he (e) : J e = A (p.flow e • a) := (hA e).trans (congrArg A (congrFun hf e))
  have hs : (univ.filter fun e ↦ C (J e) ≠ 0) = p.links := by
    rw [← support_path ha p hp]
    exact filter_congr fun e _ ↦ not_congr (by rw [he, h.zero_iff, h.right_inv.injective.eq_iff])
  refine ⟨p, hp, hs, hs ▸ hF, he, ?_⟩
  rw [← sum_fluxCost_path w a p hp]
  exact sum_congr rfl fun e _ ↦ by rw [he, h.minimum]

end LGT.RepFunctions.IsFluxMinimum

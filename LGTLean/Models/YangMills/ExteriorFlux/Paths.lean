/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.ForestPath
import LGTLean.Models.YangMills.ExteriorFlux.Reduction

/-!
# The least electric energy between two opposite charges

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

Let all weights be positive. For two charges `a ≠ 0` at `x` and `-a` at `y`, a flux of least energy
is carried by one path of least weight, and for unit weights `centralMinimum` is the distance of `x`
and `y` times `fluxCost a`. Every assignment `J` contains a path `p` from `x` to `y` of links with
nonzero residue, and for `N ≥ 2`

  `(∑_{e ∈ p} w_e) fluxCost a + linkPrice N · ∑_{e ∉ p, J e nontrivial} w_e ≤ ∑_e w_e C (J e)`.

The second term also counts links whose nontrivial representation has residue zero. The path is
obtained by reducing the support to a forest. The Casimir convention is arXiv:hep-lat/0107007v2,
Appendix A.3, (56)–(59).

## Main results

* `LGT.RepFunctions.exists_path_of_centralMinimum`, `LGT.RepFunctions.centralMinimum_pair`: the
  least energy of residues.
* `LGT.RepFunctions.IsFluxMinimum.exists_path`, `LGT.RepFunctions.IsFluxMinimum.pair_count`: the
  lower bound for representations.
-/

open Finset

noncomputable section

namespace LGT.RepFunctions

variable {N : ℕ} [NeZero N] {V E : Type*} [DecidableEq V] [Fintype E]
  {Λ : Lattice V E} {w : E → ℝ}

open LGT.Lattice

variable [DecidableEq E] {x y : V} {a : ZMod N}

omit [DecidableEq V] [Fintype E] in
/-- The flux `± a` along a path without repeated links has the cost `fluxCost a` on every link of
the path. -/
theorem fluxCost_path (a : ZMod N) (p : Λ.Path x y) (hp : p.links.card = p.length)
    {e : E} (he : e ∈ p.links) : fluxCost (p.flow e • a) = fluxCost a := by
  rcases p.flow_eq_one_or_neg_one hp e he with h | h <;> simp [h, fluxCost_neg]

omit [DecidableEq V] in
/-- The flux `a` along a path `p` without repeated links has the energy
`(∑_{e ∈ p} w_e) · fluxCost a`. -/
theorem sum_fluxCost_path (w : E → ℝ) (a : ZMod N)
    (p : Λ.Path x y) (hp : p.links.card = p.length) :
    (∑ e, w e * fluxCost (p.flow e • a)) = (∑ e ∈ p.links, w e) * fluxCost a := by
  rw [sum_mul, ← sum_subset (subset_univ p.links) (f := fun e ↦ w e * fluxCost (p.flow e • a))
    (fun e _ h ↦ by simp [p.flow_eq_zero_of_notMem_links h, fluxCost_zero])]
  exact sum_congr rfl fun e he ↦ by rw [fluxCost_path a p hp he]

omit [DecidableEq V] [NeZero N] in
/-- For `a ≠ 0` the support of the flux `a` along a path without repeated links is the set of links
of the path. -/
theorem support_path (ha : a ≠ 0) (p : Λ.Path x y) (hp : p.links.card = p.length) :
    (univ.filter fun e ↦ p.flow e • a ≠ 0) = p.links := by
  ext e
  rw [mem_filter, and_iff_right (mem_univ _)]
  constructor
  · intro hn
    by_contra he
    exact hn (by rw [p.flow_eq_zero_of_notMem_links he, zero_smul])
  intro he
  rcases p.flow_eq_one_or_neg_one hp e he with h | h <;> simp [h, ha]

variable [Finite V]

/-- For positive weights and charges `a ≠ 0` at `x` and `-a` at `y`, every flux of least energy is
the flux `a` along a path without repeated links whose weight is least among such paths. -/
theorem exists_path_of_centralMinimum (hw : ∀ e, 0 < w e)
    (ha : a ≠ 0) {l : E → ZMod N} (hl : Λ.divergence l = pairCharge x y a)
    (hm : ∑ e, w e * fluxCost (l e) = centralMinimum Λ w (pairCharge x y a)) :
    ∃ p : Λ.Path x y, p.links.card = p.length ∧ l = (fun e ↦ p.flow e • a) ∧
      ∀ r : Λ.Path x y, r.links.card = r.length → (∑ e ∈ p.links, w e) ≤ ∑ e ∈ r.links, w e := by
  have hF := isForest_of_centralMinimum (Λ := Λ) (l := l) hw (by rw [hl, hm])
  obtain ⟨p, hp, _, h⟩ := exists_path_of_isForest ha hl
    (fun e he ↦ by simpa using he) hF
  refine ⟨p, hp, h, fun r hr ↦ ?_⟩
  have hr' := centralMinimum_le Λ w (fun e ↦ r.flow e • a)
  rw [r.divergence_smul_eq_pairCharge, ← hm, h, sum_fluxCost_path w a p hp,
    sum_fluxCost_path w a r hr] at hr'
  exact le_of_mul_le_mul_right hr' (fluxCost_pos ha)

omit [DecidableEq E] in
/-- For unit weights the least energy of a flux of residues between the charges `a ≠ 0` at `x` and
`-a` at `y` is the length of a shortest path times `fluxCost a`. -/
theorem centralMinimum_pair (ha : a ≠ 0)
    (p : Λ.Path x y) (hp : ∀ r : Λ.Path x y, p.length ≤ r.length) :
    centralMinimum Λ (fun _ ↦ 1) (pairCharge x y a) = p.length * fluxCost a := by
  classical
  obtain ⟨k, hk, _, he⟩ := exists_minimizing_forest (Λ := Λ) (w := fun _ ↦ 1)
    (fun _ ↦ one_pos) (fun e ↦ p.flow e • a)
  rw [p.divergence_smul_eq_pairCharge] at hk he
  obtain ⟨r, hr, h, hmin⟩ := exists_path_of_centralMinimum (fun _ ↦ one_pos) ha hk he
  have hc := p.card_links_eq_length_of_shortest hp
  have hle := hmin p hc
  simp only [sum_const, nsmul_eq_mul, mul_one, hr, hc, Nat.cast_le] at hle
  rw [← he, h, sum_fluxCost_path _ _ _ hr, sum_const, nsmul_eq_mul, mul_one, hr,
    le_antisymm hle (hp _)]

variable {ι : Type*} [DecidableEq ι] {C : ι → ℝ} {q : ι → ZMod N} {A : ZMod N → ι}

/-- Let `N ≥ 2`, let all weights be positive, and let the residues of `J` have the divergence of the
charges `a ≠ 0` at `x` and `-a` at `y`. Then there is a path `p` without repeated links, all of
nonzero residue, such that the energy is at least `(∑_{e ∈ p} w_e) fluxCost a` plus `linkPrice N`
times the weight of the links outside `p` with a nontrivial representation. -/
theorem IsFluxMinimum.exists_path (h : IsFluxMinimum C q A) (hN : 2 ≤ N)
    (hw : ∀ e, 0 < w e) (ha : a ≠ 0) {J : E → ι}
    (hJ : Λ.divergence (fun e ↦ q (J e)) = pairCharge x y a) :
    ∃ p : Λ.Path x y, p.links.card = p.length ∧ (∀ e ∈ p.links, q (J e) ≠ 0) ∧
      (∑ e ∈ p.links, w e) * fluxCost a + linkPrice N *
        ((∑ e ∈ univ.filter fun e ↦ J e ≠ A 0, w e) - ∑ e ∈ p.links, w e) ≤
          ∑ e, w e * C (J e) := by
  obtain ⟨k, hk, hz, hF, hle⟩ := h.exists_forest (Λ := Λ) hN hw J
  obtain ⟨p, hp, hs, he⟩ := exists_path_of_isForest ha (hk.trans hJ)
    (fun e h ↦ by simpa using h) hF
  rw [he, sum_fluxCost_path w a p hp, support_path ha p hp] at hle
  exact ⟨p, hp, fun e hh hn ↦ (mem_filter.mp (hs hh)).2 (hz e hn), hle⟩

omit [DecidableEq E] in
/-- For unit weights, `N ≥ 2` and charges `a ≠ 0`, `-a` whose distance is at least `d`, the energy
is at least `d · fluxCost a + linkPrice N · (n - d)`, where `n` is the number of links with a
nontrivial representation. -/
theorem IsFluxMinimum.pair_count (h : IsFluxMinimum C q A) (hN : 2 ≤ N)
    (ha : a ≠ 0) {J : E → ι} (hJ : Λ.divergence (fun e ↦ q (J e)) = pairCharge x y a)
    {d : ℕ} (hd : ∀ p : Λ.Path x y, d ≤ p.length) :
    d * fluxCost a + linkPrice N * (((univ.filter fun e ↦ J e ≠ A 0).card : ℝ) - d) ≤
      ∑ e, C (J e) := by
  classical
  obtain ⟨p, hp, _, hle⟩ := h.exists_path hN (w := fun _ ↦ 1) (fun _ ↦ one_pos) ha hJ
  simp only [sum_const, nsmul_eq_mul, mul_one, one_mul, hp] at hle
  have hf := adjustedCost_nonneg hN a
  rw [adjustedCost, ite_eq_right ha] at hf
  linarith only [hle, mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hd p))) hf]

end LGT.RepFunctions

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.ForestPath
import LGTLean.Models.YangMills.ExteriorFlux.Reduction

/-!
# Electric flux between opposite charges

For a pair of charges, reducing the occupied links to a forest
leaves a path joining them. The comparison retains a lower bound
on the energy of the other occupied links, including links in
nontrivial representations on which the centre acts trivially.
The Casimir convention is arXiv:hep-lat/0107007v2, Appendix A.3,
(56)–(59).
-/

open Finset

noncomputable section

namespace LGT.RepFunctions

variable {N : ℕ} [NeZero N] {V E : Type*} [DecidableEq V] [Fintype E]
  {Λ : Lattice V E} {w : E → ℝ}

open LGT.Lattice

variable [DecidableEq E] {x y : V} {a : ZMod N}

omit [DecidableEq V] [Fintype E] in
theorem fluxCost_path (a : ZMod N) (p : Λ.Path x y) (hp : p.links.card = p.length)
    {e : E} (he : e ∈ p.links) : fluxCost (p.flow e • a) = fluxCost a := by
  rcases p.flow_eq_one_or_neg_one hp e he with h | h <;> simp [h, fluxCost_neg]

omit [DecidableEq V] in
theorem sum_fluxCost_path (w : E → ℝ) (a : ZMod N)
    (p : Λ.Path x y) (hp : p.links.card = p.length) :
    (∑ e, w e * fluxCost (p.flow e • a)) = (∑ e ∈ p.links, w e) * fluxCost a := by
  rw [sum_mul, ← sum_subset (subset_univ p.links) (f := fun e ↦ w e * fluxCost (p.flow e • a))
    (fun e _ h ↦ by simp [p.flow_eq_zero_of_notMem_links h, fluxCost_zero])]
  exact sum_congr rfl fun e he ↦ by rw [fluxCost_path a p hp he]

omit [DecidableEq V] [NeZero N] in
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

/-- At fixed opposite charges, every minimum of the central problem
is a single path of minimum total weight among paths that traverse
each link at most once. -/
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
/-- For unit weights the minimum over central residues is precisely
the exterior Casimir times the distance. -/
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

/-- An arbitrary representation network of the prescribed divergence
contains a path paying the full exterior cost. Each occupied link
outside it contributes at least `linkPrice N` times its weight to
the lower bound. -/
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
/-- At unit weights the excess over the minimum controls all
nontrivial links in excess of the distance. -/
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

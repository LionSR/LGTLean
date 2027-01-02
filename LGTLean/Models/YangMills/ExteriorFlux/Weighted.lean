/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.MinimumPath
import LGTLean.Models.YangMills.ExteriorFlux.Rigidity

/-!
# Least electric energy between opposite charges for unequal link weights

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

Let all weights be positive and let the charges be `a ≠ 0` at `x` and `-a` at `y`. Then
`centralMinimum` is `fluxCost a` times the least weight of a path from `x` to `y` without repeated
links. An assignment of representations of this energy is given by a path of least weight: its links
have the representation of residue `± a`, according to their direction, and all others the trivial
one. The Casimir convention is arXiv:hep-lat/0107007v2, Appendix A.3, (56)–(59).

## Main results

* `LGT.RepFunctions.centralMinimum_weighted_pair`: the least energy.
* `LGT.RepFunctions.IsFluxMinimum.exists_minWeight_of_eq`: the assignments that attain it.
-/

open Finset LGT.Lattice

noncomputable section

namespace LGT.RepFunctions

variable {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {x y : V} {w : E → ℝ}
variable [Fintype E] [DecidableEq V] [Finite V] {N : ℕ} [NeZero N] {a : ZMod N}

/-- For positive weights the least energy of a flux of residues between `a ≠ 0` at `x` and `-a` at
`y` is `(∑_{e ∈ p} w_e) · fluxCost a` for a path `p` of least weight. -/
theorem centralMinimum_weighted_pair (ha : a ≠ 0) (hw : ∀ e, 0 < w e)
    {p : Λ.Path x y} (hp : p.IsMinWeight w) :
    centralMinimum Λ w (pairCharge x y a) = (∑ e ∈ p.links, w e) * fluxCost a := by
  obtain ⟨k, hk, _, hm⟩ := exists_minimizing_forest (Λ := Λ) hw (fun e ↦ p.flow e • a)
  rw [p.divergence_smul_eq_pairCharge] at hk hm
  obtain ⟨r, hr, h, hmin⟩ := exists_path_of_centralMinimum hw ha hk hm
  have he := hp.weight_eq (show r.IsMinWeight w from ⟨hr, hmin⟩)
  rw [← hm, h, sum_fluxCost_path w a r hr, he]

variable {ι : Type*} {C : ι → ℝ} {q : ι → ZMod N} {A : ZMod N → ι}

omit [DecidableEq E] [Finite V] in
/-- For positive weights, if the energy of `J` equals the central minimum of its divergence, then
every `J e` is the representation of least Casimir in its residue class, and the flux of residues
attains the minimum. -/
theorem IsFluxMinimum.eq_of_weighted_minimum (h : IsFluxMinimum C q A)
    {Q : V → ZMod N} (hw : ∀ e, 0 < w e) {J : E → ι}
    (hJ : Λ.divergence (fun e ↦ q (J e)) = Q)
    (hm : ∑ e, w e * C (J e) = centralMinimum Λ w Q) :
    (∀ e, J e = A (q (J e))) ∧
      ∑ e, w e * fluxCost (q (J e)) = centralMinimum Λ w Q := by
  classical
  have he (e) : J e = A (q (J e)) := by
    by_contra hn
    have hh := h.centralMinimum_add_count_le hJ (fun i ↦ (hw i).le)
    rw [hm, add_le_iff_nonpos_right] at hh
    have hp : 0 < ∑ i ∈ univ.filter (fun i ↦ J i ≠ A (q (J i))), w i :=
      sum_pos (fun i _ ↦ hw i) ⟨e, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
    exact (mul_pos (by norm_num) hp).not_ge hh
  refine ⟨he, Eq.trans ?_ hm⟩
  exact sum_congr rfl fun e _ ↦ by rw [← h.minimum, ← he]

/-- For positive weights and charges `a ≠ 0` at `x` and `-a` at `y`, an assignment of least energy
is given by a path `p` of least weight: `J e` is the representation of least Casimir of the residue
`± a` on the links of `p`, according to the direction, and trivial on all others. -/
theorem IsFluxMinimum.exists_minWeight_of_eq (h : IsFluxMinimum C q A)
    (ha : a ≠ 0) (hw : ∀ e, 0 < w e) {J : E → ι}
    (hJ : Λ.divergence (fun e ↦ q (J e)) = pairCharge x y a)
    (hm : ∑ e, w e * C (J e) = centralMinimum Λ w (pairCharge x y a)) :
    ∃ p : Λ.Path x y, p.IsMinWeight w ∧ ∀ e, J e = A (p.flow e • a) := by
  obtain ⟨he, hh⟩ := h.eq_of_weighted_minimum hw hJ hm
  obtain ⟨p, hp, hk, hmin⟩ := exists_path_of_centralMinimum hw ha hJ hh
  exact ⟨p, ⟨hp, hmin⟩, fun e ↦ (he e).trans (congrArg A (congrFun hk e))⟩

end LGT.RepFunctions

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.MinimumPath
import LGTLean.Models.YangMills.ExteriorFlux.Rigidity

/-!
# Opposite centre charges at unequal link weights

At strictly positive weights the least price of an opposite pair
is the Casimir of its exterior power times the weighted distance.
Equality determines the entire assignment of representations, up
to the choice of a minimizing path. The Casimir convention is
arXiv:hep-lat/0107007v2, Appendix A.3, (56)–(59).
-/

open Finset LGT.Lattice

noncomputable section

namespace LGT.RepFunctions

variable {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {x y : V} {w : E → ℝ}
variable [Fintype E] [DecidableEq V] [Finite V] {N : ℕ} [NeZero N] {a : ZMod N}

/-- The minimum over residues is the cost of a path of least weight. -/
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
/-- Every assignment attaining the central bound at positive weights
has only minimizing labels. Its centre flow attains that bound. -/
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

/-- At fixed opposite nonzero charges there is a minimizing path
which determines all labels, including the trivial ones. -/
theorem IsFluxMinimum.exists_minWeight_of_eq (h : IsFluxMinimum C q A)
    (ha : a ≠ 0) (hw : ∀ e, 0 < w e) {J : E → ι}
    (hJ : Λ.divergence (fun e ↦ q (J e)) = pairCharge x y a)
    (hm : ∑ e, w e * C (J e) = centralMinimum Λ w (pairCharge x y a)) :
    ∃ p : Λ.Path x y, p.IsMinWeight w ∧ ∀ e, J e = A (p.flow e • a) := by
  obtain ⟨he, hh⟩ := h.eq_of_weighted_minimum hw hJ hm
  obtain ⟨p, hp, hk, hmin⟩ := exists_path_of_centralMinimum hw ha hJ hh
  exact ⟨p, ⟨hp, hmin⟩, fun e ↦ (he e).trans (congrArg A (congrFun hk e))⟩

end LGT.RepFunctions

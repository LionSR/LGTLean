/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ExteriorFlux.Rigidity

/-!
# Forests throughout a low electric band

For arbitrary positive link weights, the cost of the lightest link
sets a scale below which a circulation cannot occur, even away from
the exact minimum. The normalization of the Casimir is that of
arXiv:hep-lat/0107007v2, Appendix A.3, (56)–(59).
-/

open Finset LGT.Lattice

noncomputable section

namespace LGT.RepFunctions.IsFluxMinimum

variable {N : ℕ} [NeZero N] {V E : Type*} [DecidableEq V] [Fintype E]
  {Λ : Lattice V E} {w : E → ℝ} {δ : ℝ} {Q : V → ZMod N}
  {ι : Type*} {C : ι → ℝ} {q : ι → ZMod N} {A : ZMod N → ι}
  (h : IsFluxMinimum C q A) {J : E → ι}

include h

/-- An individual nonminimal label costs twice the weight of its link. -/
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

/-- Every assignment in this open interval above the central minimum
consists of exterior powers and has acyclic support. The divergence
can have any number of sources and sinks. -/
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

/-- With two opposite nonzero charges the support is exactly the
set of links of a path. Thus the energy reads off its total weight. -/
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

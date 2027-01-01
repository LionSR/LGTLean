/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.ChargeDistance
import LGTLean.Gauge.ConcaveTransport
import LGTLean.Gauge.ShortestPath

/-!
# Two charges on a forest of occupied links

Take a flux with values in an abelian group and with opposite nonzero
charges at two vertices. If its support forms a forest then the flux
is the flow of a single path carrying the given charge. The statement
allows additional unoccupied links and cycles in the ambient graph.
The sign of the divergence agrees with arXiv:1503.02312v2, lines 749–752.
-/

open Finset

namespace LGT.Lattice

variable {V E X : Type*} [DecidableEq V] [Fintype E] {Λ : Lattice V E}
  [AddCommGroup X] {x y : V} {a : X}

theorem Path.divergence_smul_eq_pairCharge [DecidableEq E] (p : Λ.Path x y) (a : X) :
    Λ.divergence (fun e ↦ p.flow e • a) = pairCharge x y a := by
  ext v
  rw [divergence_zsmul_right, divergence_flow, pairCharge_apply]
  simp [sub_smul, ite_smul]

variable [Finite V]

/-- Every realization of two opposite nonzero charges contains a
path between their positions. -/
theorem nonempty_path_of_pairCharge {l : E → X} (ha : a ≠ 0)
    (hl : Λ.divergence l = pairCharge x y a) : Nonempty (Λ.Path x y) := by
  classical
  by_contra h
  have hh := le_card_support_of_divergence_eq ha hl (n := Fintype.card E + 1)
    fun p ↦ (h ⟨p⟩).elim
  exact Nat.not_succ_le_self _ (hh.trans (card_le_univ _))

variable [DecidableEq E]

/-- A realization of opposite charges on any forest of links is a
single path, with orientation accounted for by its integer flow. -/
theorem exists_path_of_isForest {l : E → X} (ha : a ≠ 0)
    (hl : Λ.divergence l = pairCharge x y a) {Y : Finset E}
    (hY : ∀ e ∉ Y, l e = 0) (hF : (Λ.sublattice Y id).IsForest) :
    ∃ p : Λ.Path x y, p.links.card = p.length ∧ p.links ⊆ Y ∧
      l = fun e ↦ p.flow e • a := by
  have hd := (divergence_sublattice (Λ := Λ) hY).trans hl
  obtain ⟨p, hp⟩ := Path.exists_shortest (nonempty_path_of_pairCharge ha hd)
  obtain ⟨q, hq, hlen⟩ := p.exists_ambient Y
  have hsub : q.links ⊆ Y := by
    rw [hq]
    intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact i.property
  have hz (e : E) (he : e ∉ Y) : q.flow e • a = 0 := by
    rw [q.flow_eq_zero_of_notMem_links (fun h ↦ he (hsub h)), zero_smul]
  have hq' := (divergence_sublattice (Λ := Λ) (l := fun e ↦ q.flow e • a) hz).trans
    (q.divergence_smul_eq_pairCharge a)
  have he := hF.divergence_injective (hd.trans hq'.symm)
  refine ⟨q, ?_, hsub, ?_⟩
  · rw [hq, card_image_of_injective _ Subtype.val_injective, hlen,
      p.card_links_eq_length_of_shortest hp]
  funext e
  by_cases hh : e ∈ Y
  · exact congrFun he ⟨e, hh⟩
  exact (hY e hh).trans (hz e hh).symm

omit [DecidableEq E] in
/-- At distance `d`, prescribing at most `d` available links leaves
at most one realization of an opposite pair. A differing flux would
supply a circulation removing one of the available links. -/
theorem eq_of_pairCharge_of_card_le (ha : a ≠ 0) {l k : E → X}
    (hl : Λ.divergence l = pairCharge x y a) (hk : Λ.divergence k = pairCharge x y a)
    {Y : Finset E} (hY : ∀ p : Λ.Path x y, Y.card ≤ p.length)
    (hlY : ∀ e ∉ Y, l e = 0) (hkY : ∀ e ∉ Y, k e = 0) : l = k := by
  classical
  by_contra hn
  have hd : Λ.IsDivergenceFree (l - k) := fun v ↦ by
    rw [divergence_sub, hl, hk, sub_self]
  obtain ⟨e, he⟩ := Function.ne_iff.mp hn
  have hne : (l - k) e ≠ 0 := sub_ne_zero.mpr he
  obtain ⟨p, hp, hsub⟩ := hd.exists_closed_path_flow_eq_one hne
  let f : E → X := fun j ↦ p.flow j • l e
  have hf : Λ.IsDivergenceFree f := p.isDivergenceFree_zsmul_flow (l e)
  have heY : e ∈ Y := by
    by_contra h
    exact he ((hlY e h).trans (hkY e h).symm)
  have hdiv : Λ.divergence (l - f) = pairCharge x y a := by
    ext v
    rw [divergence_sub, hf v, hl, sub_zero]
  let R := univ.filter fun i ↦ (l - f) i ≠ 0
  have hlt : R ⊂ Y := by
    constructor
    · intro i hi
      by_contra hh
      have hpi : i ∉ p.links := fun h ↦ hsub i h (by simp [hlY _ hh, hkY _ hh])
      exact (mem_filter.mp hi).2 (by simp [f, p.flow_eq_zero_of_notMem_links hpi, hlY i hh])
    · intro h
      exact (mem_filter.mp (h heY)).2 (by simp [f, hp])
  exact (card_lt_card hlt).not_ge (le_card_support_of_divergence_eq ha hdiv hY)

end LGT.Lattice

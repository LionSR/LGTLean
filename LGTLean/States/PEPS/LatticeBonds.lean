/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.MatterLattice
import LGTLean.Net.PolymerNetwork
import LGTLean.States.PEPS.ExpansionNetwork
import QICLean.Algebra.Combinatorics.OverlapGraph

/-!
# The bonds of a tensor network on the links and the vertices of a lattice

The sites are the links and the vertices of a lattice. A tensor network for a gauge theory with
matter has a tensor at every link and at every vertex, and a bond between a link and each of its two
ends (`LGT.YangMills.MatterSites.incidence`). A contraction over the bonds of the links alone gives
a network with tensors at the vertices, as `LGT.PEPS.gpeps`.

The sites of the local terms and of the gauge transformations are connected by these bonds:

* the vertex and the links of a gauge transformation (`isBondConnected_gaussSites`);
* a link with its two ends, for a hopping term (`isBondConnected_hopSites`);
* the links of a plaquette with their ends (`isBondConnected_plaquetteSites`). The vertices are
  added; the plaquette term does not act on them.

If at most `d` terms touch a vertex, a term overlaps with at most `12 d` others
(`degree_overlapGraph_termRegion_le`).
-/

open Finset ManyBody SimpleGraph LGT.PEPS LGT.ProductVacuum

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

variable {V E P : Type*} {Λ : Lattice V E}

/-- **The bonds** between a link `e` and its ends: the bond `(e, true)` joins `e` with its second
vertex, the bond `(e, false)` with the first one. -/
def incidence (Λ : Lattice V E) (s : E ⊕ V) (b : E × Bool) : Prop :=
  Sum.inl b.1 = s ∨ Sum.inr (if b.2 then Λ.dst b.1 else Λ.src b.1) = s

theorem exists_incidence (b : E × Bool) : ∃ s, incidence Λ s b := ⟨.inl b.1, .inl rfl⟩

/-- A bond that leaves a set of sites, at a link with one end. -/
theorem exists_bond {R U : Finset (E ⊕ V)} {e : E} {v : V} (hv : Λ.src e = v ∨ Λ.dst e = v)
    (he : .inl e ∈ R) (hvR : .inr v ∈ R)
    (h : .inl e ∈ U ∧ .inr v ∉ U ∨ .inr v ∈ U ∧ .inl e ∉ U) :
    ∃ b, (∀ s, incidence Λ s b → s ∈ R) ∧ (∃ s ∈ U, incidence Λ s b) ∧
      ∃ s ∈ R, s ∉ U ∧ incidence Λ s b := by
  obtain ⟨b, hb⟩ : ∃ b : Bool, (if b then Λ.dst e else Λ.src e) = v := by
    rcases hv with hv | hv
    exacts [⟨false, by simpa using hv⟩, ⟨true, by simpa using hv⟩]
  have h1 : incidence Λ (.inl e) (e, b) := .inl rfl
  have h2 : incidence Λ (.inr v) (e, b) := .inr (congrArg Sum.inr hb)
  refine ⟨(e, b), ?_, ?_⟩
  · rintro s (rfl | hs)
    · exact he
    · rw [← hs]
      exact hb ▸ hvR
  · rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    exacts [⟨⟨_, h3, h1⟩, _, hvR, h4, h2⟩, ⟨⟨_, h3, h2⟩, _, he, h4, h1⟩]

theorem isBondConnected_singleton (s : E ⊕ V) : IsBondConnected (incidence Λ) {s} :=
  fun _ hU hne hproper ↦ absurd (hne.subset_singleton_iff.1 hU) hproper

variable [DecidableEq V] [DecidableEq E]

theorem isBondConnected_gaussSites [Fintype E] (v : V) :
    IsBondConnected (incidence Λ) (gaussSites Λ v) := by
  intro U hU hne hproper
  have hv : (.inr v : E ⊕ V) ∈ gaussSites Λ v := mem_insert_self _ _
  have hinl : ∀ {e}, (.inl e : E ⊕ V) ∈ gaussSites Λ v → Λ.src e = v ∨ Λ.dst e = v := fun he ↦ by
    simpa [gaussSites] using he
  by_cases hvU : (.inr v : E ⊕ V) ∈ U
  · obtain ⟨s, hs, hsU⟩ := exists_of_ssubset (hU.ssubset_of_ne hproper)
    rcases s with e | w
    · exact exists_bond (hinl hs) hs hv (.inr ⟨hvU, hsU⟩)
    · have : w = v := by simpa [gaussSites] using hs
      exact absurd (this ▸ hvU) hsU
  · obtain ⟨s, hs⟩ := hne
    rcases s with e | w
    · exact exists_bond (hinl (hU hs)) (hU hs) hv (.inl ⟨hs, hvU⟩)
    · have : w = v := by simpa [gaussSites] using hU hs
      exact absurd (this ▸ hs) hvU

theorem isBondConnected_hopSites (e : E) : IsBondConnected (incidence Λ) (hopSites Λ e) := by
  intro U hU hne hproper
  have he : (.inl e : E ⊕ V) ∈ hopSites Λ e := by simp [hopSites]
  have hinr : ∀ {v}, (.inr v : E ⊕ V) ∈ hopSites Λ e → Λ.src e = v ∨ Λ.dst e = v := fun hv ↦ by
    simpa [hopSites, eq_comm] using hv
  have hinl : ∀ {e'}, (.inl e' : E ⊕ V) ∈ hopSites Λ e → e' = e := fun hv ↦ by
    simpa [hopSites] using hv
  by_cases heU : (.inl e : E ⊕ V) ∈ U
  · obtain ⟨s, hs, hsU⟩ := exists_of_ssubset (hU.ssubset_of_ne hproper)
    rcases s with e' | w
    · exact absurd (hinl hs ▸ heU) hsU
    · exact exists_bond (hinr hs) he hs (.inl ⟨heU, hsU⟩)
  · obtain ⟨s, hs⟩ := hne
    rcases s with e' | w
    · exact absurd (hinl (hU hs) ▸ hs) heU
    · exact exists_bond (hinr (hU hs)) he (hU hs) (.inr ⟨hs, heU⟩)

omit [DecidableEq V] in
theorem links_nonempty_of_length_ne_zero {x y : V} (p : Λ.Path x y) (hp : p.length ≠ 0) :
    p.links.Nonempty := by
  cases p with
  | nil _ => exact absurd rfl hp
  | forward e _ => exact ⟨e, mem_insert_self _ _⟩
  | backward e _ => exact ⟨e, mem_insert_self _ _⟩

/-- The links of a closed path and their ends. -/
def plaquetteSites (Λ : Lattice V E) (p : Σ x : V, Λ.Path x x) : Finset (E ⊕ V) :=
  p.2.links.disjSum (p.2.links.biUnion (linkEnds Λ))

theorem isBondConnected_plaquetteSites {p : Σ x : V, Λ.Path x x} (hp : p.2.links.Nonempty) :
    IsBondConnected (incidence Λ) (plaquetteSites Λ p) := by
  obtain ⟨hconn, -⟩ := isConnectedFamily_links p.2 hp
  set C := p.2.links with hC
  intro U hU hne hproper
  have hends : ∀ {e v}, v ∈ linkEnds Λ e ↔ Λ.src e = v ∨ Λ.dst e = v := fun {e v} ↦ by
    simp [linkEnds, Lattice.linkEnds, eq_comm]
  have hR : ∀ {e v}, e ∈ C → v ∈ linkEnds Λ e → (.inr v : E ⊕ V) ∈ plaquetteSites Λ p :=
    fun he hv ↦ inr_mem_disjSum.2 (mem_biUnion.2 ⟨_, he, hv⟩)
  by_contra hno
  -- without a bond that leaves `U`, a link and its ends are together in `U` or outside
  have key : ∀ e ∈ C, ∀ v ∈ linkEnds Λ e, ((.inl e : E ⊕ V) ∈ U ↔ (.inr v : E ⊕ V) ∈ U) := by
    intro e he v hv
    by_contra hiff
    refine hno (exists_bond (hends.1 hv) (inl_mem_disjSum.2 he) (hR he hv) ?_)
    tauto
  set W := C.filter fun e ↦ (.inl e : E ⊕ V) ∈ U with hW
  have hWne : W.Nonempty := by
    obtain ⟨s, hs⟩ := hne
    rcases s with e | v
    · exact ⟨e, mem_filter.2 ⟨inl_mem_disjSum.1 (hU hs), hs⟩⟩
    · obtain ⟨e, he, hv⟩ := mem_biUnion.1 (inr_mem_disjSum.1 (hU hs))
      exact ⟨e, mem_filter.2 ⟨he, (key e he v hv).2 hs⟩⟩
  have hWC : W ≠ C := fun h ↦ by
    refine hproper (hU.antisymm fun s hs ↦ ?_)
    have hall : ∀ e ∈ C, (.inl e : E ⊕ V) ∈ U := fun e he ↦ by
      rw [← h, hW] at he
      exact (mem_filter.1 he).2
    rcases s with e | v
    · exact hall e (inl_mem_disjSum.1 hs)
    · obtain ⟨e, he, hv⟩ := mem_biUnion.1 (inr_mem_disjSum.1 hs)
      exact (key e he v hv).1 (hall e he)
  obtain ⟨e, he, hdis⟩ := hconn.2 W (filter_subset _ _) hWne hWC
  obtain ⟨v, hv, hv'⟩ := not_disjoint_iff.1 hdis
  obtain ⟨e', he', hve'⟩ := mem_biUnion.1 hv'
  obtain ⟨he'C, he'W⟩ := mem_sdiff.1 he'
  obtain ⟨heC, heU⟩ := mem_filter.1 he
  exact he'W (mem_filter.2 ⟨he'C, (key e' he'C v hve').2 ((key e heC v hv).1 heU)⟩)

/-- **The sites of a term**: a plaquette with the ends of its links, and a link with its ends for a
hopping term. -/
def termRegion (Λ : Lattice V E) (pl : P → Σ x : V, Λ.Path x x) : P ⊕ E → Finset (E ⊕ V) :=
  Sum.elim (fun p ↦ plaquetteSites Λ (pl p)) (hopSites Λ)

variable {pl : P → Σ x : V, Λ.Path x x}

theorem loopSites_subset_termRegion (p : P ⊕ E) :
    MatterLattice.loopSites Λ pl p ⊆ termRegion Λ pl p := by
  rcases p with p | e
  · intro s hs
    obtain ⟨e, he, rfl⟩ := mem_map.1 hs
    exact inl_mem_disjSum.2 he
  · exact subset_rfl

/-- Every site of a term is an end of a link of the term, or the term contains its ends. -/
theorem exists_vertex_of_mem_termRegion {p : P ⊕ E} {s : E ⊕ V} (hs : s ∈ termRegion Λ pl p) :
    ∃ v, (.inr v : E ⊕ V) ∈ termRegion Λ pl p ∧
      ∀ p' : P ⊕ E, s ∈ termRegion Λ pl p' → (.inr v : E ⊕ V) ∈ termRegion Λ pl p' := by
  rcases s with e | v
  · have key : ∀ p' : P ⊕ E, (.inl e : E ⊕ V) ∈ termRegion Λ pl p' →
        (.inr (Λ.src e) : E ⊕ V) ∈ termRegion Λ pl p' := by
      rintro (p' | e') h
      · refine inr_mem_disjSum.2 (mem_biUnion.2 ⟨e, inl_mem_disjSum.1 h, ?_⟩)
        simp [linkEnds, Lattice.linkEnds]
      · have : e = e' := by simpa [termRegion, hopSites] using h
        subst this
        simp [termRegion, hopSites]
    exact ⟨_, key p hs, key⟩
  · exact ⟨v, hs, fun _ h ↦ h⟩

theorem card_termRegion_le (hlen : ∀ p, (pl p).2.links.card ≤ 4) (p : P ⊕ E) :
    (termRegion Λ pl p).card ≤ 12 := by
  rcases p with p | e
  · have h1 : ((pl p).2.links.biUnion (linkEnds Λ)).card ≤ (pl p).2.links.card * 2 :=
      card_biUnion_le_card_mul _ _ _ fun e _ ↦ card_le_two
    change (plaquetteSites Λ (pl p)).card ≤ 12
    rw [plaquetteSites, card_disjSum]
    have h2 := hlen p
    omega
  · exact card_le_three.trans (by norm_num)

/-- **The number of the terms that overlap with a given one.** -/
theorem degree_overlapGraph_termRegion_le [Fintype P] [Fintype E] [DecidableEq P]
    (hlen : ∀ p, (pl p).2.links.card ≤ 4) {d : ℕ}
    (hd : ∀ v, (univ.filter fun p : P ⊕ E ↦ .inr v ∈ termRegion Λ pl p).card ≤ d) (p : P ⊕ E) :
    (overlapGraph (termRegion Λ pl)).degree p ≤ 12 * d := by
  classical
  set A := (termRegion Λ pl p).biUnion fun s ↦ s.elim (fun _ ↦ ∅)
    fun v ↦ univ.filter fun p' : P ⊕ E ↦ .inr v ∈ termRegion Λ pl p' with hA
  have h1 : (overlapGraph (termRegion Λ pl)).neighborFinset p ⊆ A := fun p' hp' ↦ by
    obtain ⟨-, s, hs⟩ := (mem_neighborFinset _ _ _).1 hp'
    obtain ⟨hs1, hs2⟩ := mem_inter.1 hs
    obtain ⟨v, hv, hall⟩ := exists_vertex_of_mem_termRegion hs1
    exact mem_biUnion.2 ⟨.inr v, hv, mem_filter.2 ⟨mem_univ _, hall p' hs2⟩⟩
  rw [← card_neighborFinset_eq_degree]
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ d fun s _ ↦ ?_).trans
    (Nat.mul_le_mul_right d (card_termRegion_le hlen p)))
  rcases s with e | v
  · simp
  · exact hd v

theorem isBondConnected_termRegion (hne : ∀ p, (pl p).2.links.Nonempty) (p : P ⊕ E) :
    IsBondConnected (incidence Λ) (termRegion Λ pl p) := by
  rcases p with p | e
  exacts [isBondConnected_plaquetteSites (hne p), isBondConnected_hopSites e]

theorem termRegion_nonempty (hne : ∀ p, (pl p).2.links.Nonempty) (p : P ⊕ E) :
    (termRegion Λ pl p).Nonempty := by
  rcases p with p | e
  · obtain ⟨e, he⟩ := hne p
    exact ⟨.inl e, inl_mem_disjSum.2 he⟩
  · exact ⟨.inl e, by simp [termRegion, hopSites]⟩

end MatterSites

end YangMills

end LGT

end

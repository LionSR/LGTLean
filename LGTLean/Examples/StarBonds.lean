/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.LatticeBonds

/-!
# Bonds between the vertices, the links and a field on the links of a lattice

The system consists of the links and vertices of a lattice of any dimension, and of one more qubit
at every link. The bonds of a tensor network connect every link, and the qubit at this link, with
the two ends of the link (`LGT.YangMills.MatterSites.fieldBonds`). For a set `A` of vertices,
`LGT.YangMills.MatterSites.starSites` is `A` with all links and qubits that have an end in `A`. It
is connected by the bonds if `A` is connected by links
(`LGT.YangMills.MatterSites.isBondConnected_starSites`).
-/

open Finset ManyBody

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

variable {V E : Type*} {Λ : Lattice V E}

/-- The vertices at a link, at the qubit of a link, and a vertex itself. -/
def IsEndOf (Λ : Lattice V E) (y : (E ⊕ V) ⊕ E) (v : V) : Prop :=
  Sum.elim (Sum.elim (fun e ↦ Λ.src e = v ∨ Λ.dst e = v) fun w ↦ w = v)
    (fun e ↦ Λ.src e = v ∨ Λ.dst e = v) y

/-- **The bonds**: for every link `e`, one between each end of `e` and the link, and one between
each end and the qubit of `e`. -/
def fieldBonds (Λ : Lattice V E) (y : (E ⊕ V) ⊕ E) (b : (E × Bool) × Bool) : Prop :=
  y = .inl (.inr (if b.1.2 then Λ.src b.1.1 else Λ.dst b.1.1)) ∨
    y = if b.2 then .inr b.1.1 else .inl (.inl b.1.1)

theorem exists_fieldBonds (b : (E × Bool) × Bool) : ∃ y, fieldBonds Λ y b := ⟨_, .inl rfl⟩

/-- A set of vertices is connected by the links between its members. -/
def IsLinkConnected (Λ : Lattice V E) (A : Finset V) : Prop :=
  ∀ W ⊆ A, W.Nonempty → W ≠ A → ∃ e, (Λ.src e ∈ W ∧ Λ.dst e ∈ A ∧ Λ.dst e ∉ W) ∨
    (Λ.dst e ∈ W ∧ Λ.src e ∈ A ∧ Λ.src e ∉ W)

theorem isLinkConnected_singleton (v : V) : IsLinkConnected Λ {v} := fun W hW hne hW' ↦
  absurd ((subset_singleton_iff.1 hW).resolve_left hne.ne_empty) hW'

theorem isLinkConnected_pair [DecidableEq V] (e : E) :
    IsLinkConnected Λ {Λ.src e, Λ.dst e} := by
  intro W hW hne hW'
  refine ⟨e, ?_⟩
  by_cases h1 : Λ.src e ∈ W <;> by_cases h2 : Λ.dst e ∈ W
  · exact absurd (hW.antisymm (insert_subset h1 (singleton_subset_iff.2 h2))) hW'
  · exact .inl ⟨h1, by simp, h2⟩
  · exact .inr ⟨h2, by simp, h1⟩
  · obtain ⟨v, hv⟩ := hne
    rcases mem_insert.1 (hW hv) with rfl | h
    · exact absurd hv h1
    · rw [mem_singleton.1 h] at hv
      exact absurd hv h2

/-- The vertices of a plaquette are connected. -/
theorem isLinkConnected_plaquette [DecidableEq V] [DecidableEq E] {p : Σ x : V, Λ.Path x x}
    (hp : p.2.links.Nonempty) : IsLinkConnected Λ (p.2.links.biUnion (PEPS.linkEnds Λ)) := by
  obtain ⟨hconn, -⟩ := PEPS.isConnectedFamily_links p.2 hp
  set C := p.2.links with hC
  have hends : ∀ {e v}, v ∈ PEPS.linkEnds Λ e ↔ Λ.src e = v ∨ Λ.dst e = v := fun {e v} ↦ by
    simp [PEPS.linkEnds, Lattice.linkEnds, eq_comm]
  intro W hW hne hW'
  by_contra hno
  have key : ∀ e ∈ C, (Λ.src e ∈ W ↔ Λ.dst e ∈ W) := fun e he ↦ by
    have h1 : Λ.src e ∈ C.biUnion (PEPS.linkEnds Λ) := mem_biUnion.2 ⟨e, he, hends.2 (.inl rfl)⟩
    have h2 : Λ.dst e ∈ C.biUnion (PEPS.linkEnds Λ) := mem_biUnion.2 ⟨e, he, hends.2 (.inr rfl)⟩
    by_contra h3
    refine hno ⟨e, ?_⟩
    tauto
  have key' : ∀ e ∈ C, ∀ v ∈ PEPS.linkEnds Λ e, (Λ.src e ∈ W ↔ v ∈ W) := fun e he v hv ↦ by
    rcases hends.1 hv with rfl | rfl
    exacts [Iff.rfl, key e he]
  set U := C.filter fun e ↦ Λ.src e ∈ W with hU
  have hUne : U.Nonempty := by
    obtain ⟨v, hv⟩ := hne
    obtain ⟨e, he, hv'⟩ := mem_biUnion.1 (hW hv)
    exact ⟨e, mem_filter.2 ⟨he, (key' e he v hv').2 hv⟩⟩
  have hUC : U ≠ C := fun h ↦ hW' (hW.antisymm fun v hv ↦ by
    obtain ⟨e, he, hv'⟩ := mem_biUnion.1 hv
    have h1 := he
    rw [← h] at h1
    exact (key' e he v hv').1 (mem_filter.1 h1).2)
  obtain ⟨e, he, hdis⟩ := hconn.2 U (filter_subset _ _) hUne hUC
  obtain ⟨v, hv, hv'⟩ := not_disjoint_iff.1 hdis
  obtain ⟨e', he', hve'⟩ := mem_biUnion.1 hv'
  obtain ⟨he'C, he'U⟩ := mem_sdiff.1 he'
  obtain ⟨heC, heW⟩ := mem_filter.1 he
  exact he'U (mem_filter.2 ⟨he'C, (key' e' he'C v hve').2 ((key' e heC v hv).1 heW)⟩)

variable [Fintype V] [Fintype E]

open Classical in
variable (Λ) in
/-- **A set of vertices with the links and qubits that have an end in it.** -/
def starSites (A : Finset V) : Finset ((E ⊕ V) ⊕ E) := univ.filter fun y ↦ ∃ v ∈ A, IsEndOf Λ y v

theorem mem_starSites {A : Finset V} {y : (E ⊕ V) ⊕ E} :
    y ∈ starSites Λ A ↔ ∃ v ∈ A, IsEndOf Λ y v := by
  classical
  simp [starSites]

theorem starSites_nonempty {A : Finset V} (hA : A.Nonempty) : (starSites Λ A).Nonempty := by
  obtain ⟨v, hv⟩ := hA
  exact ⟨.inl (.inr v), mem_starSites.2 ⟨v, hv, rfl⟩⟩

/-- **The bonds connect the star of a connected set.** -/
theorem isBondConnected_starSites {A : Finset V} (hA : IsLinkConnected Λ A) :
    IsBondConnected (fieldBonds Λ) (starSites Λ A) := by
  classical
  intro U hU hne hproper
  by_contra hno
  have hvR : ∀ {v}, v ∈ A → (.inl (.inr v) : (E ⊕ V) ⊕ E) ∈ starSites Λ A := fun {v} hv ↦
    mem_starSites.2 ⟨v, hv, rfl⟩
  -- a link or a qubit is together with its ends in `A`
  have key : ∀ y ∈ starSites Λ A, ∀ v ∈ A, IsEndOf Λ y v → (y ∈ U ↔ .inl (.inr v) ∈ U) := by
    have key0 : ∀ (e : E) (k : Bool) (v : V), v ∈ A → (Λ.src e = v ∨ Λ.dst e = v) →
        ((if k then .inr e else .inl (.inl e) : (E ⊕ V) ⊕ E) ∈ U ↔ .inl (.inr v) ∈ U) := by
      intro e k v hv hev
      set y : (E ⊕ V) ⊕ E := if k then .inr e else .inl (.inl e) with hy
      have hyR : y ∈ starSites Λ A := mem_starSites.2 ⟨v, hv, by cases k <;> exact hev⟩
      obtain ⟨s, hs⟩ : ∃ s : Bool, (if s then Λ.src e else Λ.dst e) = v := by
        rcases hev with h | h
        exacts [⟨true, h⟩, ⟨false, h⟩]
      have h1 : ∀ z, fieldBonds Λ z ((e, s), k) ↔ z = .inl (.inr v) ∨ z = y := fun z ↦ by
        rw [fieldBonds, hs]
      by_contra h2
      refine hno ⟨((e, s), k), fun z hz ↦ ?_, ?_⟩
      · rcases (h1 z).1 hz with rfl | rfl
        exacts [hvR hv, hyR]
      · by_cases h3 : y ∈ U
        · have h4 : (.inl (.inr v) : (E ⊕ V) ⊕ E) ∉ U := fun h ↦ h2 (iff_of_true h3 h)
          exact ⟨⟨y, h3, (h1 _).2 (.inr rfl)⟩, _, hvR hv, h4, (h1 _).2 (.inl rfl)⟩
        · have h4 : (.inl (.inr v) : (E ⊕ V) ⊕ E) ∈ U := by
            by_contra h
            exact h2 (iff_of_false h3 h)
          exact ⟨⟨_, h4, (h1 _).2 (.inl rfl)⟩, y, hyR, h3, (h1 _).2 (.inr rfl)⟩
    rintro ((e | w) | e) - v hv hy
    · exact key0 e false v hv hy
    · rw [show w = v from hy]
    · exact key0 e true v hv hy
  set W := A.filter fun v ↦ (.inl (.inr v) : (E ⊕ V) ⊕ E) ∈ U with hW
  have hWne : W.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨v, hv, hyv⟩ := mem_starSites.1 (hU hy)
    exact ⟨v, mem_filter.2 ⟨hv, (key y (hU hy) v hv hyv).1 hy⟩⟩
  have hWA : W ≠ A := fun h ↦ hproper (hU.antisymm fun y hy ↦ by
    obtain ⟨v, hv, hyv⟩ := mem_starSites.1 hy
    have h1 := hv
    rw [← h] at h1
    exact (key y hy v hv hyv).2 (mem_filter.1 h1).2)
  obtain ⟨e, h⟩ := hA W (filter_subset _ _) hWne hWA
  have hmem : ∀ v ∈ A, IsEndOf Λ (.inr e) v → ((.inr e : (E ⊕ V) ⊕ E) ∈ U ↔ v ∈ W) := fun v hv h1 ↦
    (key _ (mem_starSites.2 ⟨v, hv, h1⟩) v hv h1).trans
      ⟨fun h2 ↦ mem_filter.2 ⟨hv, h2⟩, fun h2 ↦ (mem_filter.1 h2).2⟩
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact h3 ((hmem _ h2 (.inr rfl)).1 ((hmem _ (mem_filter.1 h1).1 (.inl rfl)).2 h1))
  · exact h3 ((hmem _ h2 (.inl rfl)).1 ((hmem _ (mem_filter.1 h1).1 (.inr rfl)).2 h1))

variable [DecidableEq V]

/-- The number of elements of a star, with at most `d` links at a vertex. -/
theorem card_starSites_le {d : ℕ} (hd : ∀ v, #{e : E | Λ.src e = v ∨ Λ.dst e = v} ≤ d)
    (A : Finset V) : #(starSites Λ A) ≤ #A * (2 * d + 1) := by
  classical
  refine (card_le_card (t := A.biUnion fun v ↦ ((univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v
    ).disjSum {v}).disjSum (univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v)) fun y hy ↦ ?_).trans
      (card_biUnion_le_card_mul _ _ _ fun v _ ↦ ?_)
  · obtain ⟨v, hv, hyv⟩ := mem_starSites.1 hy
    refine mem_biUnion.2 ⟨v, hv, ?_⟩
    rcases y with (e | w) | e
    · exact inl_mem_disjSum.2 (inl_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, hyv⟩))
    · exact inl_mem_disjSum.2 (inr_mem_disjSum.2 (mem_singleton.2 hyv))
    · exact inr_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, hyv⟩)
  · have := hd v
    rw [card_disjSum, card_disjSum, card_singleton]
    omega

open Classical in
/-- The number of stars at a site, if at most `N` of the sets contain a given vertex. -/
theorem card_filter_starSites_le {K : Type*} (L : Finset K) {A : K → Finset V} {N : ℕ}
    (hN : ∀ v, #{k ∈ L | v ∈ A k} ≤ N) (y : (E ⊕ V) ⊕ E) :
    #{k ∈ L | y ∈ starSites Λ (A k)} ≤ 2 * N := by
  have key : ∀ v w, (∀ x, IsEndOf Λ y x → x = v ∨ x = w) →
      #{k ∈ L | y ∈ starSites Λ (A k)} ≤ 2 * N := fun v w h ↦ by
    refine (card_le_card (t := (L.filter fun k ↦ v ∈ A k) ∪ L.filter fun k ↦ w ∈ A k)
      fun k hk ↦ ?_).trans ((card_union_le _ _).trans (by have := hN v; have := hN w; omega))
    obtain ⟨hkL, hk⟩ := mem_filter.1 hk
    obtain ⟨x, hx, hyx⟩ := mem_starSites.1 hk
    rcases h x hyx with rfl | rfl
    exacts [mem_union_left _ (mem_filter.2 ⟨hkL, hx⟩), mem_union_right _ (mem_filter.2 ⟨hkL, hx⟩)]
  rcases y with (e | v) | e
  · exact key (Λ.src e) (Λ.dst e) fun x hx ↦ hx.imp Eq.symm Eq.symm
  · exact key v v fun x hx ↦ .inl (Eq.symm hx)
  · exact key (Λ.src e) (Λ.dst e) fun x hx ↦ hx.imp Eq.symm Eq.symm

end MatterSites

end YangMills

end LGT

end

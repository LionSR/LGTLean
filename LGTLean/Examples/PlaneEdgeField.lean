/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MatterLatticePlanar
import LGTLean.Models.YangMills.PositionTerms
import LGTLean.Reduction.EdgeSymmetryFactors

/-!
# A placed lattice with a `ℤ₂` field on the edges of the plane: the geometry

Let a lattice be placed in a region of the plane, and let `Γ` be the graph of the region with
plaquettes that fill every closed set of edges (`LGT.YangMills.MatterLattice.IsPlaneGraph`). **A
region with a hole has no such plaquettes**: a closed path around the hole is not a sum of
plaquettes. The terms of the Hamiltonian dressed with the field on the edges of `Γ`
(`LGTLean/Models/YangMills/PositionTerms.lean`) and the conditions on the states
(`LGTLean/Reduction/EdgeSymmetryFactors.lean`) act on sites that are close to each other, and the
number of them at a site is bounded, with numbers that do not depend on the lattice or the region
(`LGT.YangMills.MatterLattice.card_filter_dressedSites_le`,
`LGT.YangMills.MatterLattice.card_filter_conditionSites_le`).
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.PositionParity

noncomputable section

namespace LGT

namespace YangMills

namespace MatterLattice

open MatterSites

/-- **The graph of a region of the plane with plaquettes.** The bijection `φ` maps the vertices of
`Γ` to the positions; the type of the vertices can carry its own order. The edges of `Γ` are those
of the region, at most `d'` begin at a position, every position has an edge, and every closed set of
edges is a sum of plaquettes. A plaquette is close to its centre, at most `d'` have the same centre,
and a plaquette has an edge that it contains an odd number of times. -/
structure IsPlaneGraph {Λ' : Finset (ℤ × ℤ)} {P F Q : Type*} [DecidableEq P] [Fintype F] [Fintype Q]
    [DecidableEq F] (φ : P ≃ ↥Λ') (Γ : Lattice P F) (plaq : Q → Σ x : P, Γ.Path x x)
    (ctr : Q → ↥Λ') (d' : ℕ) : Prop where
  /-- The ends of an edge are neighbours. -/
  adj : ∀ f, (planeDomainGraph Λ').Adj (φ (Γ.src f)) (φ (Γ.dst f))
  /-- Neighbours have an edge. -/
  exists_edge : ∀ x y, (planeDomainGraph Λ').Adj (φ x) (φ y) →
    ∃ f, (Γ.src f = x ∧ Γ.dst f = y) ∨ (Γ.src f = y ∧ Γ.dst f = x)
  /-- Every position has an edge. -/
  exists_edge_at : ∀ x, ∃ f, Γ.src f = x ∨ Γ.dst f = x
  /-- The number of edges that begin at a position. -/
  card_edge_le : ∀ x, (Finset.univ.filter fun f ↦ Γ.src f = x).card ≤ d'
  /-- The plaquettes fill the closed sets of edges. -/
  filled : IsFilledBy Γ plaq
  /-- The edges of a plaquette are close to its centre. -/
  edist_plaq_le : ∀ p, ∀ f ∈ (plaq p).2.links,
    (planeDomainGraph Λ').edist (ctr p) (φ (Γ.src f)) ≤ 1
  /-- The number of plaquettes with the same centre. -/
  card_plaq_le : ∀ x, (Finset.univ.filter fun p ↦ ctr p = x).card ≤ d'
  /-- A plaquette is not a sum of edges that cancel. -/
  exists_bit : ∀ p, ∃ f, pathBits (plaq p).2 f = true

/-- **Counting by centres**: if every member is within distance `r` of its centre, and at most `N`
members have the same centre, then at most `2 (r + 1)² N` members contain a given site. -/
theorem card_filter_mem_le {Λ' : Finset (ℤ × ℤ)} {𝔼 W : Type*} [Fintype W] [DecidableEq 𝔼]
    {pos : 𝔼 → ↥Λ'} {T : W → Finset 𝔼} {c : W → ↥Λ'} {r N : ℕ}
    (h : ∀ w, ∀ s ∈ T w, (planeDomainGraph Λ').edist (c w) (pos s) ≤ r)
    (hN : ∀ x, (Finset.univ.filter fun w ↦ c w = x).card ≤ N) (s : 𝔼) :
    (Finset.univ.filter fun w ↦ s ∈ T w).card ≤ 2 * (r + 1) ^ 2 * N := by
  classical
  refine (Finset.card_le_card (t := (graphBall (planeDomainGraph Λ') (pos s) r).biUnion fun x ↦
    Finset.univ.filter fun w ↦ c w = x) fun w hw ↦ ?_).trans
      ((Finset.card_biUnion_le_card_mul _ _ N fun x _ ↦ hN x).trans
        (Nat.mul_le_mul_right N (by exact_mod_cast
          card_graphBall_planeDomainGraph_le (pos s) r)))
  refine Finset.mem_biUnion.2 ⟨c w, ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  rw [mem_graphBall, SimpleGraph.edist_comm]
  exact h w s (Finset.mem_filter.1 hw).2

/-- Sites within distance `r` of a centre are within distance `2 r` of each other. -/
theorem edist_le_of_centre {Λ' : Finset (ℤ × ℤ)} {𝔼 : Type*} {pos : 𝔼 → ↥Λ'} {T : Finset 𝔼}
    {c : ↥Λ'} {r R : ℕ} (hR : 2 * r ≤ R)
    (h : ∀ s ∈ T, (planeDomainGraph Λ').edist c (pos s) ≤ r) :
    ∀ s ∈ T, ∀ s' ∈ T, (planeDomainGraph Λ').edist (pos s) (pos s') ≤ R := fun s hs s' hs' ↦ by
  have h1 := h s hs
  rw [SimpleGraph.edist_comm] at h1
  refine SimpleGraph.edist_triangle.trans ((add_le_add h1 (h s' hs')).trans ?_)
  exact_mod_cast (two_mul r).symm.trans_le hR

variable {V E Pq P F Q : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype Pq]
  [Fintype F] [DecidableEq F] [Fintype Q] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
  {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → P} {b₀ d d' : ℕ} {φ : P ≃ ↥Λ'} {Γ : Lattice P F}
  {plaq : Q → Σ x : P, Γ.Path x x} {ctr : Q → ↥Λ'}

/-- The positions of the sites and the edges: an edge has the position where it begins. -/
def fieldPos (φ : P ≃ ↥Λ') (pos : E ⊕ V → P) (Γ : Lattice P F) : (E ⊕ V) ⊕ F → ↥Λ' :=
  φ ∘ Sum.elim pos Γ.src

omit [DecidableEq V] [DecidableEq E] in
/-- The number of links, vertices and edges at a position. -/
theorem card_fieldPos_le [DecidableEq P] (h : IsPlacement Λ (φ ∘ pos) b₀)
    (hΓ : IsPlaneGraph φ Γ plaq ctr d') (x : ↥Λ') :
    (Finset.univ.filter fun y ↦ fieldPos φ pos Γ y = x).card ≤ b₀ + d' := by
  classical
  refine (Finset.card_le_card (t := (Finset.univ.filter fun s ↦ (φ ∘ pos) s = x).disjSum
    (Finset.univ.filter fun f ↦ Γ.src f = φ.symm x)) fun y hy ↦ ?_).trans ?_
  · have h1 := (Finset.mem_filter.1 hy).2
    rcases y with s | f
    exacts [Finset.inl_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩),
      Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        φ.injective (h1.trans (φ.apply_symm_apply x).symm)⟩)]
  · rw [Finset.card_disjSum]
    exact add_le_add (h.card_pos_le x) (hΓ.card_edge_le _)

/-- Edges that touch are within distance two. -/
theorem IsPlaneGraph.edist_le_of_touches [DecidableEq P] (hΓ : IsPlaneGraph φ Γ plaq ctr d')
    {f g : F}
    (h : Γ.Touches f g) : (planeDomainGraph Λ').edist (φ (Γ.src f)) (φ (Γ.src g)) ≤ 2 := by
  have h1 : ∀ e, (planeDomainGraph Λ').edist (φ (Γ.src e)) (φ (Γ.dst e)) ≤ 1 := fun e ↦
    (SimpleGraph.edist_eq_one_iff_adj.2 (hΓ.adj e)).le
  have h2 : ∀ e, (planeDomainGraph Λ').edist (φ (Γ.dst e)) (φ (Γ.src e)) ≤ 1 := fun e ↦ by
    rw [SimpleGraph.edist_comm]; exact h1 e
  rcases h with h | h | h | h
  · rw [h, SimpleGraph.edist_self]; exact zero_le
  · rw [h]; exact (h2 g).trans (by norm_num)
  · rw [← h]; exact (h1 f).trans (by norm_num)
  · refine SimpleGraph.edist_triangle.trans ((add_le_add (h1 f) (h ▸ h2 g)).trans ?_)
    norm_num [one_add_one_eq_two]

/-! ### The edge of a link -/

open Classical in
/-- **The edge of a link**: empty if the two ends have the same position, and otherwise an edge
between the two positions. -/
def linkEdge (Γ : Lattice P F) (Λ : Lattice V E) (pos : E ⊕ V → P) (e : E) : Finset F :=
  if h : ∃ f, pos (.inr (Λ.src e)) ≠ pos (.inr (Λ.dst e)) ∧
      ((Γ.src f = pos (.inr (Λ.src e)) ∧ Γ.dst f = pos (.inr (Λ.dst e))) ∨
        (Γ.src f = pos (.inr (Λ.dst e)) ∧ Γ.dst f = pos (.inr (Λ.src e))))
  then {h.choose} else ∅

omit [DecidableEq V] [DecidableEq E] in
theorem isEdgeOf_linkEdge [LinearOrder P] (h : IsPlacement Λ (φ ∘ pos) b₀)
    (hΓ : IsPlaneGraph φ Γ plaq ctr d') (e : E) :
    IsEdgeOf Γ Λ pos e (linkEdge Γ Λ pos e) := by
  classical
  by_cases hne : pos (.inr (Λ.src e)) = pos (.inr (Λ.dst e))
  · exact .inl ⟨dite_eq_right fun ⟨f, hf, _⟩ ↦ hf hne, hne⟩
  · have hadj : (planeDomainGraph Λ').Adj (φ (pos (.inr (Λ.src e))))
        (φ (pos (.inr (Λ.dst e)))) := by
      have h2 := h.edist_dst_le e
      rw [h.pos_link, SimpleGraph.edist_comm] at h2
      refine SimpleGraph.edist_eq_one_iff_adj.1 (le_antisymm h2 ?_)
      exact Order.one_le_iff_pos.2 (SimpleGraph.edist_pos_of_ne (φ.injective.ne hne))
    have h1 : ∃ f, pos (.inr (Λ.src e)) ≠ pos (.inr (Λ.dst e)) ∧
        ((Γ.src f = pos (.inr (Λ.src e)) ∧ Γ.dst f = pos (.inr (Λ.dst e))) ∨
          (Γ.src f = pos (.inr (Λ.dst e)) ∧ Γ.dst f = pos (.inr (Λ.src e)))) := by
      obtain ⟨f, hf⟩ := hΓ.exists_edge _ _ hadj
      exact ⟨f, hne, hf⟩
    exact .inr ⟨h1.choose, dite_eq_left h1, h1.choose_spec⟩

/-! ### The dressed terms -/

section Order

variable [LinearOrder P] [Fintype P]

/-- The flips of a term: the edge of the link for a hopping term. -/
def termFlips (Γ : Lattice P F) (Λ : Lattice V E) (pos : E ⊕ V → P) :
    (Pq ⊕ E) ⊕ V → Finset F :=
  Sum.elim (Sum.elim (fun _ ↦ ∅) (linkEdge Γ Λ pos)) fun _ ↦ ∅

variable [LinearOrder V]

/-- The links and vertices of a dressed term. -/
def dressedVertexSites (Λ : Lattice V E) (pl : Pq → Σ x : V, Λ.Path x x) (pos : E ⊕ V → P) :
    (Pq ⊕ E) ⊕ V → Finset (E ⊕ V) :=
  Sum.elim (Sum.elim (fun p ↦ (pl p).2.links.map Function.Embedding.inl) fun e ↦
    hopSites Λ e ∪ (hopString Λ pos e).map Function.Embedding.inr) fun v ↦ {.inr v}

/-- **The sites and edges of a dressed term.** -/
def dressedSites (Γ : Lattice P F) (Λ : Lattice V E) (pl : Pq → Σ x : V, Λ.Path x x)
    (pos : E ⊕ V → P) (p : (Pq ⊕ E) ⊕ V) : Finset ((E ⊕ V) ⊕ F) :=
  (dressedVertexSites Λ pl pos p).map Function.Embedding.inl ∪
    (termFlips Γ Λ pos p ∪ (termFlips Γ Λ pos p).biUnion Γ.dressing).map Function.Embedding.inr

omit [DecidableEq V] [Fintype V] [LinearOrder V] [LinearOrder P] [Fintype P] [Fintype F]
  [DecidableEq F] [Fintype E] [Fintype Pq] in
/-- A plaquette has a link. -/
theorem exists_link_of_isSquareLattice (hΛ : IsSquareLattice Λ pl) (p : Pq) :
    ∃ e, e ∈ (pl p).2.links := by
  have h1 : (pl p).2.linkList.length = 4 := by
    rw [Lattice.Path.length_linkList, hΛ.length_eq]
  rw [Lattice.Path.links_eq_toFinset_linkList]
  obtain ⟨e, he⟩ := List.exists_mem_of_length_pos (by omega : 0 < (pl p).2.linkList.length)
  exact ⟨e, List.mem_toFinset.2 he⟩

open Classical in
/-- The centre of a term: the position of a link of a plaquette, of the link, or of the vertex. -/
def termCentre (φ : P ≃ ↥Λ') (pl : Pq → Σ x : V, Λ.Path x x) (pos : E ⊕ V → P) :
    (Pq ⊕ E) ⊕ V → ↥Λ' := φ ∘
  Sum.elim (Sum.elim (fun p ↦ if h : ∃ e, e ∈ (pl p).2.links then pos (.inl h.choose) else
    pos (.inr (pl p).1)) fun e ↦ pos (.inl e)) fun v ↦ pos (.inr v)

variable (hΛ : IsPlacedLattice Λ pl (φ ∘ pos) b₀ d) (hΓ : IsPlaneGraph φ Γ plaq ctr d')

include hΛ hΓ

/-- **The sites and edges of a dressed term are within distance two of its centre**, for an order of
the vertices in which the positions are sorted. -/
theorem edist_dressedSites_le (hpos : ∀ v w, pos (.inr v) < pos (.inr w) → v < w)
    (p : (Pq ⊕ E) ⊕ V) : ∀ y ∈ dressedSites Γ Λ pl pos p,
      (planeDomainGraph Λ').edist (termCentre φ pl pos p) (fieldPos φ pos Γ y) ≤ (2 : ℕ) := by
  intro y hy
  have h12 : ∀ {x y : ↥Λ'}, (planeDomainGraph Λ').edist x y ≤ 1 →
      (planeDomainGraph Λ').edist x y ≤ (2 : ℕ) := fun h ↦ h.trans (by norm_num)
  have h0 : ∀ x : ↥Λ', (planeDomainGraph Λ').edist x x ≤ (2 : ℕ) := fun x ↦ by
    rw [SimpleGraph.edist_self]; exact zero_le
  rcases p with (p | e) | v
  · -- a plaquette
    have h1 : ∃ e, e ∈ (pl p).2.links := exists_link_of_isSquareLattice hΛ.toIsSquareLattice p
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hy
      obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hs
      obtain ⟨w, hw⟩ := hΛ.exists_edist_le p
      have h2 : termCentre φ pl pos (.inl (.inl p)) = φ (pos (.inl h1.choose)) :=
      congrArg φ (dite_eq_left h1)
      have h3 := hw _ h1.choose_spec
      rw [SimpleGraph.edist_comm] at h3
      rw [h2]
      exact SimpleGraph.edist_triangle.trans ((add_le_add h3 (hw e he)).trans
        (by norm_num [one_add_one_eq_two]))
    · obtain ⟨f, hf, -⟩ := Finset.mem_map.1 hy
      simp [termFlips] at hf
  · -- a hopping term
    change (planeDomainGraph Λ').edist (φ (pos (.inl e))) _ ≤ _
    have hend : ∀ x : P, x = pos (.inr (Λ.src e)) ∨ x = pos (.inr (Λ.dst e)) →
        (planeDomainGraph Λ').edist (φ (pos (.inl e))) (φ x) ≤ 1 := fun x hx ↦ by
      rw [SimpleGraph.edist_comm]
      rcases hx with rfl | rfl
      exacts [hΛ.edist_src_le e, hΛ.edist_dst_le e]
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hy
      rcases Finset.mem_union.1 hs with hs | hs
      · simp only [hopSites, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        exacts [h12 (hend _ (.inl rfl)), h0 _, h12 (hend _ (.inr rfl))]
      · obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hs
        exact h12 (hend _ (pos_eq_of_mem_hopString hpos hl))
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_map.1 hy
      change (planeDomainGraph Λ').edist (φ (pos (.inl e))) (φ (Γ.src g)) ≤ _
      have hg' : g ∈ linkEdge Γ Λ pos e ∪ (linkEdge Γ Λ pos e).biUnion Γ.dressing := hg
      rcases isEdgeOf_linkEdge hΛ.toIsPlacement hΓ e with ⟨h1, -⟩ | ⟨f, h1, -, h2⟩
      · simp [h1] at hg'
      · rw [h1, Finset.singleton_biUnion] at hg'
        have h3 : ∀ x, x = Γ.src f ∨ x = Γ.dst f →
            (planeDomainGraph Λ').edist (φ (pos (.inl e))) (φ x) ≤ 1 := fun x hx ↦ hend x (by
          rcases h2 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rcases hx with rfl | rfl <;> simp [h4, h5])
        have h4 : ∀ x, x = Γ.src f ∨ x = Γ.dst f → x = Γ.src g ∨ x = Γ.dst g →
            (planeDomainGraph Λ').edist (φ (pos (.inl e))) (φ (Γ.src g)) ≤ (2 : ℕ) :=
          fun x hx hx' ↦ by
          have h5 : (planeDomainGraph Λ').edist (φ x) (φ (Γ.src g)) ≤ 1 := by
            rcases hx' with rfl | rfl
            · rw [SimpleGraph.edist_self]; exact zero_le_one
            · rw [SimpleGraph.edist_comm]
              exact (SimpleGraph.edist_eq_one_iff_adj.2 (hΓ.adj g)).le
          exact SimpleGraph.edist_triangle.trans ((add_le_add (h3 x hx) h5).trans
            (by norm_num [one_add_one_eq_two]))
        rcases Finset.mem_union.1 hg' with h5 | h5
        · rw [Finset.mem_singleton.1 h5]
          exact h12 (h3 _ (.inl rfl))
        · rcases Lattice.touches_of_mem_dressing h5 with h6 | h6 | h6 | h6
          exacts [h4 _ (.inl rfl) (.inl h6), h4 _ (.inl rfl) (.inr h6), h4 _ (.inr rfl) (.inl h6),
            h4 _ (.inr rfl) (.inr h6)]
  · rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hy
      rw [Finset.mem_singleton.1 hs]
      exact h0 _
    · obtain ⟨f, hf, -⟩ := Finset.mem_map.1 hy
      simp [termFlips] at hf

omit hΓ [Fintype F] [DecidableEq F] [LinearOrder P] [Fintype P] [LinearOrder V] [Fintype Q] in
/-- The number of terms with the same centre. -/
theorem card_termCentre_le (x : ↥Λ') :
    (Finset.univ.filter fun p ↦ termCentre φ pl pos p = x).card ≤ b₀ * d + 2 * b₀ := by
  classical
  have hE : (Finset.univ.filter fun e : E ↦ φ (pos (.inl e)) = x).card ≤ b₀ :=
    (Finset.card_le_card_of_injOn (Sum.inl : E → E ⊕ V) (fun i hi ↦ Finset.mem_filter.2
      ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩) Sum.inl_injective.injOn).trans
        (hΛ.card_pos_le x)
  have hV : (Finset.univ.filter fun v : V ↦ φ (pos (.inr v)) = x).card ≤ b₀ :=
    (Finset.card_le_card_of_injOn (Sum.inr : V → E ⊕ V) (fun i hi ↦ Finset.mem_filter.2
      ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩) Sum.inr_injective.injOn).trans
        (hΛ.card_pos_le x)
  have hP : (Finset.univ.filter fun p : Pq ↦ termCentre φ pl pos (.inl (.inl p)) = x).card ≤
      b₀ * d := by
    refine (Finset.card_le_card (t := (Finset.univ.filter fun e ↦ φ (pos (.inl e)) = x).biUnion
      fun e ↦ Finset.univ.filter fun p ↦ e ∈ (pl p).2.links) fun p hp ↦ ?_).trans
        ((Finset.card_biUnion_le_card_mul _ _ d fun e _ ↦ hΛ.card_loop_le e).trans
          (Nat.mul_le_mul_right d hE))
    have h1 : ∃ e, e ∈ (pl p).2.links := exists_link_of_isSquareLattice hΛ.toIsSquareLattice p
    have h2 : termCentre φ pl pos (.inl (.inl p)) = φ (pos (.inl h1.choose)) :=
      congrArg φ (dite_eq_left h1)
    have h3 := (Finset.mem_filter.1 hp).2
    rw [h2] at h3
    exact Finset.mem_biUnion.2 ⟨h1.choose, Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.choose_spec⟩⟩
  refine (Finset.card_le_card (t := ((Finset.univ.filter fun p : Pq ↦
    termCentre φ pl pos (.inl (.inl p)) = x).disjSum (Finset.univ.filter fun e ↦
      φ (pos (.inl e)) = x)).disjSum (Finset.univ.filter fun v ↦ φ (pos (.inr v)) = x))
        fun p hp ↦ ?_).trans ?_
  · have h1 := (Finset.mem_filter.1 hp).2
    rcases p with (p | e) | v
    · exact Finset.inl_mem_disjSum.2 (Finset.inl_mem_disjSum.2
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩))
    · exact Finset.inl_mem_disjSum.2 (Finset.inr_mem_disjSum.2
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩))
    · exact Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
  · rw [Finset.card_disjSum, Finset.card_disjSum]
    omega

/-- **The number of dressed terms at a site.** -/
theorem card_filter_dressedSites_le (hpos : ∀ v w, pos (.inr v) < pos (.inr w) → v < w)
    (y : (E ⊕ V) ⊕ F) : (Finset.univ.filter fun p ↦ y ∈ dressedSites Γ Λ pl pos p).card ≤
      18 * (b₀ * d + 2 * b₀) :=
  card_filter_mem_le (r := 2) (edist_dressedSites_le hΛ hΓ hpos) (card_termCentre_le hΛ) y

/-! ### The conditions on the states -/

/-- **The sites and edges of the conditions**: the gauge transformations at a vertex and the signs
of the idle factors, the idle factors of the enlarged system, the Gauss laws of the auxiliary field
at the positions, and the fluxes. -/
def conditionSites (Γ : Lattice P F) (plaq : Q → Σ x : P, Γ.Path x x) (Λ : Lattice V E)
    (pos : E ⊕ V → P) :
    (V ⊕ (E ⊕ V)) ⊕ (((E ⊕ V) ⊕ F) ⊕ (P ⊕ Q)) → Finset ((E ⊕ V) ⊕ F) :=
  Sum.elim (fun w ↦ (symmetrySites Λ w).map Function.Embedding.inl)
    (Sum.elim (fun y ↦ {y}) (Sum.elim (fun x ↦ gaussSitesAt Γ pos x)
      fun p ↦ (touchingEdges Γ (plaq p).2.links).map Function.Embedding.inr))

omit [Fintype Pq] [LinearOrder P] [LinearOrder V] hΛ hΓ in
/-- The centre of a condition. -/
def conditionCentre (φ : P ≃ ↥Λ') (pos : E ⊕ V → P) (Γ : Lattice P F) (ctr : Q → ↥Λ') :
    (V ⊕ (E ⊕ V)) ⊕ (((E ⊕ V) ⊕ F) ⊕ (P ⊕ Q)) → ↥Λ' :=
  Sum.elim (Sum.elim (fun v ↦ φ (pos (.inr v))) (φ ∘ pos))
    (Sum.elim (fieldPos φ pos Γ) (Sum.elim φ ctr))

omit [LinearOrder V] in
/-- The sites of a condition are within distance three of its centre. -/
theorem edist_conditionSites_le (w : (V ⊕ (E ⊕ V)) ⊕ (((E ⊕ V) ⊕ F) ⊕ (P ⊕ Q))) :
    ∀ y ∈ conditionSites Γ plaq Λ pos w,
      (planeDomainGraph Λ').edist (conditionCentre φ pos Γ ctr w) (fieldPos φ pos Γ y) ≤
        (3 : ℕ) := by
  intro y hy
  have h13 : ∀ {x y : ↥Λ'}, (planeDomainGraph Λ').edist x y ≤ 1 →
      (planeDomainGraph Λ').edist x y ≤ (3 : ℕ) := fun h ↦ h.trans (by norm_num)
  have h0 : ∀ x : ↥Λ', (planeDomainGraph Λ').edist x x ≤ (3 : ℕ) := fun x ↦ by
    rw [SimpleGraph.edist_self]; exact zero_le
  rcases w with (v | s) | y' | x | p
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hy
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact h0 _
    · obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hs
      rcases (Finset.mem_filter.1 he).2 with rfl | rfl
      exacts [h13 (hΛ.edist_src_le e), h13 (hΛ.edist_dst_le e)]
  · obtain ⟨s', hs, rfl⟩ := Finset.mem_map.1 hy
    rw [Finset.mem_singleton.1 hs]
    exact h0 _
  · rw [Finset.mem_singleton.1 hy]
    exact h0 _
  · change (planeDomainGraph Λ').edist (φ x) _ ≤ _
    rcases y with s | f
    · have h1 : pos s = x := (Finset.mem_filter.1 (Finset.inl_mem_disjSum.1 hy)).2
      rw [← h1]
      exact h0 _
    · rcases (Finset.mem_filter.1 (Finset.inr_mem_disjSum.1 hy)).2 with h1 | h1
      · rw [← h1]; exact h0 _
      · rw [← h1, SimpleGraph.edist_comm]
        exact h13 (SimpleGraph.edist_eq_one_iff_adj.2 (hΓ.adj f)).le
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_map.1 hy
    obtain ⟨f, hf, hfg⟩ := (Finset.mem_filter.1 hg).2
    exact SimpleGraph.edist_triangle.trans ((add_le_add (hΓ.edist_plaq_le p f hf)
      (hΓ.edist_le_of_touches hfg)).trans (by norm_num))

omit [LinearOrder V] in
/-- The number of conditions with the same centre. -/
theorem card_conditionCentre_le (x : ↥Λ') :
    (Finset.univ.filter fun w ↦ conditionCentre φ pos Γ ctr w = x).card ≤ 3 * b₀ + 2 * d' + 1 := by
  classical
  have hV : (Finset.univ.filter fun v : V ↦ φ (pos (.inr v)) = x).card ≤ b₀ :=
    (Finset.card_le_card_of_injOn (Sum.inr : V → E ⊕ V) (fun i hi ↦ Finset.mem_filter.2
      ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩) Sum.inr_injective.injOn).trans
        (hΛ.card_pos_le x)
  have hS := hΛ.card_pos_le x
  have hY := card_fieldPos_le hΛ.toIsPlacement hΓ x
  have hQ := hΓ.card_plaq_le x
  have hX : (Finset.univ.filter fun x' : P ↦ φ x' = x).card ≤ 1 := by
    refine Finset.card_le_one.2 fun y hy z hz ↦ φ.injective ?_
    exact (Finset.mem_filter.1 hy).2.trans (Finset.mem_filter.1 hz).2.symm
  refine (Finset.card_le_card (t := ((Finset.univ.filter fun v : V ↦ φ (pos (.inr v)) = x).disjSum
    (Finset.univ.filter fun s ↦ (φ ∘ pos) s = x)).disjSum ((Finset.univ.filter fun y ↦
      fieldPos φ pos Γ y = x).disjSum ((Finset.univ.filter fun x' : P ↦ φ x' = x).disjSum
        (Finset.univ.filter fun p ↦ ctr p = x)))) fun w hw ↦ ?_).trans ?_
  · have h1 := (Finset.mem_filter.1 hw).2
    rcases w with (v | s) | y' | x' | p <;>
      simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_filter,
        Finset.mem_univ, true_and] <;> exact h1
  · simp only [Finset.card_disjSum]
    omega

/-- **The number of conditions at a site.** -/
theorem card_filter_conditionSites_le (y : (E ⊕ V) ⊕ F) :
    (Finset.univ.filter fun w ↦ y ∈ conditionSites Γ plaq Λ pos w).card ≤
      32 * (3 * b₀ + 2 * d' + 1) :=
  card_filter_mem_le (r := 3) (edist_conditionSites_le hΛ hΓ) (card_conditionCentre_le hΛ hΓ) y

end Order

end MatterLattice

end YangMills

end LGT

end

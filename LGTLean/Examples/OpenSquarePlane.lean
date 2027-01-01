/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OpenSquareFilled
import LGTLean.Examples.OpenSquarePlaced
import LGTLean.Examples.PlaneEdgeField

/-!
# The open square as the graph of a square region of the plane

The open `L × L` square with all links between neighbours, `L ≥ 2`, is the graph of the region
`{0, …, L - 1}²` of the plane, and its plaquettes fill every closed set of edges
(`LGT.YangMills.MatterLattice.isPlaneGraph_hypercubicOpen`). So the area law with fermions for every
compact matrix group holds for lattices that are placed in a square.
-/

open ManyBody LGT.PlanarLinks

noncomputable section

namespace LGT

namespace YangMills

namespace MatterLattice

open MatterSites

/-- A path that visits no edge twice contains each of its edges an odd number of times. -/
theorem pathBits_of_mem_of_nodup {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {x y : V}
    (p : Λ.Path x y) (hp : p.linkList.Nodup) {e : E} (he : e ∈ p.linkList) :
    pathBits p e = true := by
  have hnot : ∀ {x y : V} (p : Λ.Path x y), e ∉ p.linkList → pathBits p e = false := by
    intro x y p
    induction p with
    | nil v => intro _; rfl
    | forward e' p ih =>
      intro h
      have h1 : e ∉ e' :: p.linkList := h
      rw [List.mem_cons, not_or] at h1
      have h2 := ih h1.2
      simp [pathBits, addBits, oneBit, h1.1, h2]
    | backward e' p ih =>
      intro h
      have h1 : e ∉ e' :: p.linkList := h
      rw [List.mem_cons, not_or] at h1
      have h2 := ih h1.2
      simp [pathBits, addBits, oneBit, h1.1, h2]
  have key : ∀ (e' : E) {x y : V} (p : Λ.Path x y), (e' :: p.linkList).Nodup →
      e ∈ e' :: p.linkList → (p.linkList.Nodup → e ∈ p.linkList → pathBits p e = true) →
        addBits (oneBit e') (pathBits p) e = true := by
    intro e' x y p h1 h2 ih
    rw [List.nodup_cons] at h1
    by_cases h3 : e = e'
    · subst h3
      simp [addBits, oneBit, hnot p h1.1]
    · have h4 := ih h1.2 ((List.mem_cons.1 h2).resolve_left h3)
      simp [addBits, oneBit, h3, h4]
  induction p with
  | nil v => exact absurd he List.not_mem_nil
  | forward e' p ih => exact key e' p hp he ih
  | backward e' p ih => exact key e' p hp he ih

variable {L : ℕ}

/-- The vertices of the open square are the positions in the square region. -/
def openVertexEquiv (L : ℕ) : (Fin 2 → Fin L) ≃ ↥(rectangularDomain L L) :=
  Equiv.ofBijective openVertexPos ⟨openVertexPos_injective, fun x ↦ by
    obtain ⟨u, rfl⟩ := (rectangleSiteEquiv L L).surjective x
    exact ⟨![u.1, u.2], rfl⟩⟩

/-- **The open square is the graph of a square region**, with plaquettes that fill every closed set
of edges. -/
theorem isPlaneGraph_hypercubicOpen (hL : 2 ≤ L) :
    IsPlaneGraph (openVertexEquiv L) (hypercubicOpen L 2) (hypercubicOpenSquares L 2)
      (fun p ↦ openVertexPos p.val.val.1) 2 where
  adj f := adj_openVertexPos_step _ _ f.property
  exists_edge x y h := by
    obtain ⟨e, he⟩ := exists_link_of_adj h
    refine ⟨e, he.imp (fun h ↦ ?_) fun h ↦ ?_⟩ <;>
      exact ⟨openVertexPos_injective h.1, openVertexPos_injective h.2⟩
  exists_edge_at x := by
    obtain ⟨e, -, he⟩ := exists_link_hypercubicOpen hL x 0
    exact ⟨e, he⟩
  card_edge_le x := by
    classical
    refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin 2)))
      (fun f ↦ f.val.2) (fun _ _ ↦ Finset.mem_univ _) fun f hf g hg h ↦ ?_).trans (by simp)
    exact Subtype.ext (Prod.ext ((Finset.mem_filter.1 hf).2.trans (Finset.mem_filter.1 hg).2.symm)
      h)
  filled := isFilledBy_hypercubicOpen
  edist_plaq_le p f hf := by
    have h1 : f ∈ (hypercubicOpenPlaquette p.val).links := hf
    rw [links_hypercubicOpenPlaquette] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl | rfl
    · exact (SimpleGraph.edist_self).trans_le zero_le_one
    · exact edist_openVertexPos_step_le _ _ _
    · exact edist_openVertexPos_step_le _ _ _
    · exact (SimpleGraph.edist_self).trans_le zero_le_one
  card_plaq_le x := by
    classical
    refine (Finset.card_le_one.2 fun p hp p' hp' ↦ ?_).trans one_le_two
    have h1 := openVertexPos_injective
      ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp').2.symm)
    obtain ⟨⟨⟨x, ⟨⟨μ, ν⟩, h2⟩⟩, h3⟩, h4⟩ := p
    obtain ⟨⟨⟨x', ⟨⟨μ', ν'⟩, h2'⟩⟩, h3'⟩, h4'⟩ := p'
    dsimp only at h1 h4 h4'
    subst h1
    have h5 : μ = μ' ∧ ν = ν' := by omega
    obtain ⟨rfl, rfl⟩ := h5
    rfl
  exists_bit p := by
    refine ⟨p.val.link₁, pathBits_of_mem_of_nodup _ (nodup_linkList_hypercubicOpenSquares p) ?_⟩
    exact List.mem_cons_self

end MatterLattice

end YangMills

end LGT

end

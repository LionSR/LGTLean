/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupMatterPhysicalGap
import LGTLean.Gauge.Lattices.HypercubicOpen
import LGTLean.Models.YangMills.VacuumCorrelation

/-!
# The open square with all links between neighbours

The lattice `LGT.hypercubicOpen L 2` has the vertices `{0, …, L - 1}²` and **exactly the links
between nearest neighbours**, and `LGT.hypercubicOpenSquares L 2` are its plaquettes, every square
once. Here it is placed in the plane (`LGT.YangMills.MatterLattice.isPlacedLattice_hypercubicOpen`),
so that the area laws for placed lattices apply to it.

The lattice `LGT.PlanarLinks.squareLinks` of other files is a square without some links at the
boundary: its last corner has no link at all, and every gauge-invariant state of the matter at this
vertex is decoupled from the rest. **On the lattice of this file every vertex has a link** if
`L ≥ 2` (`LGT.YangMills.MatterLattice.exists_link_hypercubicOpen`).
-/

open ManyBody LGT.PlanarLinks

noncomputable section

namespace LGT

namespace YangMills

namespace MatterLattice

variable {L : ℕ}

/-- **Every vertex of the open hypercubic lattice has a link** if `L ≥ 2`, in every direction. -/
theorem exists_link_hypercubicOpen {d : ℕ} (hL : 2 ≤ L) (x : Fin d → Fin L) (μ : Fin d) :
    ∃ e : HypercubicOpenLink L d, e.val.2 = μ ∧
      ((hypercubicOpen L d).src e = x ∨ (hypercubicOpen L d).dst e = x) := by
  by_cases h : (x μ : ℕ) + 1 < L
  · exact ⟨⟨(x, μ), h⟩, rfl, .inl rfl⟩
  · have hx := (x μ).isLt
    refine ⟨⟨(Function.update x μ ⟨x μ - 1, by omega⟩, μ), ?_⟩, rfl, .inr ?_⟩
    · simp only [Function.update_self]
      omega
    · funext i
      change hypercubicOpenStep _ μ _ i = x i
      by_cases hi : i = μ
      · subst hi
        refine Fin.ext ?_
        rw [hypercubicOpenStep_self]
        simp only [Function.update_self]
        omega
      · rw [hypercubicOpenStep_of_ne _ _ hi]
        exact Function.update_of_ne hi _ _

/-- The position of a vertex of the open square in the plane. -/
def openVertexPos (x : Fin 2 → Fin L) : ↥(rectangularDomain L L) :=
  rectangleSiteEquiv L L (x 0, x 1)

theorem openVertexPos_injective : Function.Injective (openVertexPos (L := L)) := fun x y h ↦ by
  have h1 := (rectangleSiteEquiv L L).injective h
  funext i
  fin_cases i
  exacts [congrArg Prod.fst h1, congrArg Prod.snd h1]

/-- The position of a link or a vertex of the open square: a link is at the position of the vertex
where it begins. -/
def openPos (s : HypercubicOpenLink L 2 ⊕ (Fin 2 → Fin L)) : ↥(rectangularDomain L L) :=
  openVertexPos (Sum.elim (fun e ↦ e.val.1) id s)

/-- A step goes to a neighbour in the plane. -/
theorem adj_openVertexPos_step (x : Fin 2 → Fin L) (μ : Fin 2) (h : (x μ : ℕ) + 1 < L) :
    (planeDomainGraph (rectangularDomain L L)).Adj (openVertexPos x)
      (openVertexPos (hypercubicOpenStep x μ h)) := by
  simp only [planeDomainGraph, openVertexPos, rectangleSiteEquiv_val, rectangleEmbedding]
  fin_cases μ <;> simp [hypercubicOpenStep]

theorem edist_openVertexPos_step_le (x : Fin 2 → Fin L) (μ : Fin 2) (h : (x μ : ℕ) + 1 < L) :
    (planeDomainGraph (rectangularDomain L L)).edist (openVertexPos x)
      (openVertexPos (hypercubicOpenStep x μ h)) ≤ 1 :=
  (SimpleGraph.edist_eq_one_iff_adj.2 (adj_openVertexPos_step x μ h)).le

/-- **The links of the open square are the edges of the plane domain**: two neighbouring positions
are those of the two ends of a link, in one of the two orders. The converse is
`LGT.YangMills.MatterLattice.adj_openVertexPos_step`. -/
theorem exists_link_of_adj {x y : ↥(rectangularDomain L L)}
    (h : (planeDomainGraph (rectangularDomain L L)).Adj x y) : ∃ e : HypercubicOpenLink L 2,
      (openVertexPos ((hypercubicOpen L 2).src e) = x ∧
        openVertexPos ((hypercubicOpen L 2).dst e) = y) ∨
      (openVertexPos ((hypercubicOpen L 2).src e) = y ∧
        openVertexPos ((hypercubicOpen L 2).dst e) = x) := by
  -- the link from a position to the next one in the direction `μ`
  have key (u w : SquareLatticeVertex L L) (μ : Fin 2)
      (h0 : (w.1 : ℕ) = u.1 + if μ = 0 then 1 else 0)
      (h1 : (w.2 : ℕ) = u.2 + if μ = 0 then 0 else 1) : ∃ e : HypercubicOpenLink L 2,
      openVertexPos ((hypercubicOpen L 2).src e) = rectangleSiteEquiv L L u ∧
        openVertexPos ((hypercubicOpen L 2).dst e) = rectangleSiteEquiv L L w := by
    have hw1 := w.1.isLt
    have hw2 := w.2.isLt
    refine ⟨⟨(![u.1, u.2], μ), ?_⟩, rfl, congrArg _ (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩
    · fin_cases μ <;> simp_all
    · fin_cases μ <;> simp_all [hypercubicOpenStep]
    · fin_cases μ <;> simp_all [hypercubicOpenStep]
  obtain ⟨u, rfl⟩ := (rectangleSiteEquiv L L).surjective x
  obtain ⟨w, rfl⟩ := (rectangleSiteEquiv L L).surjective y
  simp only [planeDomainGraph, rectangleSiteEquiv_val, rectangleEmbedding] at h
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · obtain ⟨e, he⟩ := key u w 0 (by simp; omega) (by simp; omega)
    exact ⟨e, .inl he⟩
  · obtain ⟨e, he⟩ := key w u 0 (by simp; omega) (by simp; omega)
    exact ⟨e, .inr he⟩
  · obtain ⟨e, he⟩ := key u w 1 (by simp; omega) (by simp; omega)
    exact ⟨e, .inl he⟩
  · obtain ⟨e, he⟩ := key w u 1 (by simp; omega) (by simp; omega)
    exact ⟨e, .inr he⟩

/-- The plaquettes of the open hypercubic lattice have four different links. -/
theorem isSquareLattice_hypercubicOpen (L d : ℕ) :
    IsSquareLattice (hypercubicOpen L d) (hypercubicOpenSquares L d) where
  src_ne_dst := hypercubicOpen_src_ne_dst
  length_eq p := by
    simp [hypercubicOpenSquares, hypercubicOpenPlaquette, Lattice.Path.length,
      Lattice.Path.length_cast]
  nodup := nodup_linkList_hypercubicOpenSquares

/-- **The open square with all links between neighbours is a placed lattice**, with at most three
links and vertices at a position. -/
theorem isPlacedLattice_hypercubicOpen :
    IsPlacedLattice (hypercubicOpen L 2) (hypercubicOpenSquares L 2) openPos 3 4 where
  toIsSquareLattice := isSquareLattice_hypercubicOpen L 2
  card_pos_le p := by
    classical
    refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Option (Fin 2))))
      (fun s ↦ Sum.elim (fun e ↦ some e.val.2) (fun _ ↦ none) s) (fun _ _ ↦ Finset.mem_univ _)
      fun s hs s' hs' h ↦ ?_).trans (by simp)
    have h1 := openVertexPos_injective
      ((Finset.mem_filter.1 hs).2.trans (Finset.mem_filter.1 hs').2.symm)
    rcases s with e | v <;> rcases s' with e' | v'
    · exact congrArg _ (Subtype.ext (Prod.ext h1 (Option.some.inj h)))
    · cases h
    · cases h
    · exact congrArg _ h1
  pos_link _ := rfl
  edist_dst_le e := by
    rw [SimpleGraph.edist_comm]
    exact edist_openVertexPos_step_le _ _ e.property
  card_loop_le e := (card_filter_mem_links_hypercubicOpenSquares_le e).trans (by norm_num)
  card_link_le v := by
    classical
    -- a link at `v` is determined by its direction and by the end that is `v`
    refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin 2 × Bool)))
      (fun e ↦ (e.val.2, decide ((hypercubicOpen L 2).src e = v))) (fun _ _ ↦ Finset.mem_univ _)
      fun e he e' he' h ↦ ?_).trans (by simp)
    have h1 := (Finset.mem_filter.1 he).2
    have h2 := (Finset.mem_filter.1 he').2
    obtain ⟨⟨x, μ⟩, hx⟩ := e
    obtain ⟨⟨x', μ'⟩, hx'⟩ := e'
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h
    dsimp only at h1 h2 h3 h4
    subst h3
    refine Subtype.ext (Prod.ext ?_ rfl)
    by_cases h5 : x = v
    · have h6 : x' = v := of_decide_eq_true (h4 ▸ decide_eq_true h5)
      exact h5.trans h6.symm
    · have h6 : x' ≠ v := of_decide_eq_false (h4 ▸ decide_eq_false h5)
      exact hypercubicOpenStep_injective
        ((h1.resolve_left h5).trans (h2.resolve_left h6).symm)
  exists_edist_le p := by
    refine ⟨openVertexPos p.val.val.1, fun e he ↦ ?_⟩
    have h1 : e ∈ (hypercubicOpenPlaquette p.val).links := he
    rw [links_hypercubicOpenPlaquette] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl | rfl
    · exact (SimpleGraph.edist_self).trans_le zero_le_one
    · exact edist_openVertexPos_step_le _ _ _
    · exact edist_openVertexPos_step_le _ _ _
    · exact (SimpleGraph.edist_self).trans_le zero_le_one

end MatterLattice

end YangMills

end LGT

end

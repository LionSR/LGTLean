/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupMatter
import LGTLean.Models.YangMills.FermionSites

/-!
# The links that touch a plaquette or a link of the square lattice

The dressed plaquettes and hopping terms of a gauge theory with fermions
(`LGTLean/Models/YangMills/FermionSites.lean`) act on the links that touch the plaquette, or the
link. On the square lattice

* at most seven links touch a link, itself included, so that a dressed hopping term acts on at most
  nine sites (`LGT.YangMills.MatterSites.card_dressedSites_le`);
* at most twelve links touch a plaquette;
* a link touches at most six plaquettes, so that at most thirteen dressed terms act at a link, and
  at most four at a vertex (`LGT.YangMills.MatterSites.card_filter_mem_dressedSites_le`);
* the positions of the sites of a dressed term are within distance six
  (`LGT.YangMills.MatterSites.edist_dressedSites_le`).
-/

open ManyBody LGT.PlanarLinks LGT.LocalCutoff

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open CompactQED

variable {L : ℕ}

/-- The coordinates of two links of the square lattice that touch. -/
theorem coords_of_touches {e e' : Link L} (h : (squareLinks L).Touches e e') :
    (e.2 = 0 ∧ e'.2 = 0 ∧ (e'.1.2 : ℕ) = e.1.2 ∧ (e'.1.1 : ℕ) ≤ e.1.1 + 1 ∧
        (e.1.1 : ℕ) ≤ e'.1.1 + 1) ∨
      (e.2 = 1 ∧ e'.2 = 1 ∧ (e'.1.1 : ℕ) = e.1.1 ∧ (e'.1.2 : ℕ) ≤ e.1.2 + 1 ∧
        (e.1.2 : ℕ) ≤ e'.1.2 + 1) ∨
      (e.2 = 0 ∧ e'.2 = 1 ∧ (e.1.1 : ℕ) ≤ e'.1.1 ∧ (e'.1.1 : ℕ) ≤ e.1.1 + 1 ∧
        (e'.1.2 : ℕ) ≤ e.1.2 ∧ (e.1.2 : ℕ) ≤ e'.1.2 + 1) ∨
      (e.2 = 1 ∧ e'.2 = 0 ∧ (e'.1.1 : ℕ) ≤ e.1.1 ∧ (e.1.1 : ℕ) ≤ e'.1.1 + 1 ∧
        (e.1.2 : ℕ) ≤ e'.1.2 ∧ (e'.1.2 : ℕ) ≤ e.1.2 + 1) := by
  rcases e with ⟨⟨i, j⟩, d⟩
  rcases e' with ⟨⟨i', j'⟩, d'⟩
  have hs : ∀ e : Link L, (squareLinks L).src e = (e.1.1.castSucc, e.1.2.castSucc) := fun _ ↦ rfl
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;>
    rcases (by omega : d' = 0 ∨ d' = 1) with rfl | rfl <;>
    simp only [Lattice.Touches, hs, squareLinks_dst_zero, squareLinks_dst_one, Prod.mk.injEq,
      Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h
  · exact .inl ⟨rfl, rfl, by dsimp only; omega⟩
  · exact .inr (.inr (.inl ⟨rfl, rfl, by dsimp only; omega⟩))
  · exact .inr (.inr (.inr ⟨rfl, rfl, by dsimp only; omega⟩))
  · exact .inr (.inl ⟨rfl, rfl, by dsimp only; omega⟩)

/-- The coordinates of a link that touches a plaquette. -/
theorem coords_of_touches_plaquette {p : Corner L} {e e' : Link L} (he : e ∈ (plaquette p).links)
    (h : (squareLinks L).Touches e e') :
    (e'.2 = 0 ∧ (e'.1.1 : ℕ) ≤ p.val.1 + 1 ∧ (p.val.1 : ℕ) ≤ e'.1.1 + 1 ∧
        (p.val.2 : ℕ) ≤ e'.1.2 ∧ (e'.1.2 : ℕ) ≤ p.val.2 + 1) ∨
      (e'.2 = 1 ∧ (e'.1.2 : ℕ) ≤ p.val.2 + 1 ∧ (p.val.2 : ℕ) ≤ e'.1.2 + 1 ∧
        (p.val.1 : ℕ) ≤ e'.1.1 ∧ (e'.1.1 : ℕ) ≤ p.val.1 + 1) := by
  rcases mem_links_plaquette.1 he with h1 | h1 <;>
    rcases coords_of_touches h with h2 | h2 | h2 | h2
  · exact .inl ⟨h2.2.1, by omega⟩
  · exact absurd (h1.1.symm.trans h2.1) zero_ne_one
  · exact .inr ⟨h2.2.1, by omega⟩
  · exact absurd (h1.1.symm.trans h2.1) zero_ne_one
  · exact absurd (h2.1.symm.trans h1.1) zero_ne_one
  · exact .inr ⟨h2.2.1, by omega⟩
  · exact absurd (h2.1.symm.trans h1.1) zero_ne_one
  · exact .inl ⟨h2.2.1, by omega⟩

/-- At most seven links touch a link, itself included. -/
theorem card_touching_singleton_le (e : Link L) :
    ((squareLinks L).touching {e}).card ≤ 7 := by
  classical
  let g : Link L → ℕ × ℕ × Fin 2 := fun e' ↦ (e'.1.1 + 1 - e.1.1, e'.1.2 + 1 - e.1.2, e'.2)
  let T : Finset (ℕ × ℕ × Fin 2) := if e.2 = 0 then
    {(0, 1, 0), (1, 1, 0), (2, 1, 0), (1, 0, 1), (1, 1, 1), (2, 0, 1), (2, 1, 1)} else
    {(1, 0, 1), (1, 1, 1), (1, 2, 1), (0, 1, 0), (1, 1, 0), (0, 2, 0), (1, 2, 0)}
  have hT : T.card ≤ 7 := by
    simp only [T]; split_ifs <;> decide
  refine (Finset.card_le_card_of_injOn g (fun e' he' ↦ ?_) fun e' he' e'' he'' h ↦ ?_).trans hT
  · obtain ⟨_, h1, h2⟩ := Lattice.mem_touching.1 he'
    rw [Finset.mem_singleton.1 h1] at h2
    rcases coords_of_touches h2 with h | h | h | h <;>
      simp only [T, h.1, h.2.1, g, ite_true, Fin.isValue, one_ne_zero, ite_false,
        Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
        Prod.mk.injEq, and_true, and_false, or_false, false_or, zero_ne_one] <;> omega
  · obtain ⟨_, h1, h2⟩ := Lattice.mem_touching.1 he'
    obtain ⟨_, h3, h4⟩ := Lattice.mem_touching.1 he''
    rw [Finset.mem_singleton.1 h1] at h2
    rw [Finset.mem_singleton.1 h3] at h4
    simp only [g, Prod.mk.injEq] at h
    refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) h.2.2
    all_goals rcases coords_of_touches h2 with h5 | h5 | h5 | h5 <;>
      rcases coords_of_touches h4 with h6 | h6 | h6 | h6 <;> omega

/-- At most twelve links touch a plaquette. -/
theorem card_touching_plaquette_le (p : Corner L) :
    ((squareLinks L).touching (plaquette p).links).card ≤ 12 := by
  classical
  let g : Link L → ℕ × ℕ × Fin 2 := fun e' ↦ (e'.1.1 + 1 - p.val.1, e'.1.2 + 1 - p.val.2, e'.2)
  let T : Finset (ℕ × ℕ × Fin 2) :=
    {(0, 1, 0), (1, 1, 0), (2, 1, 0), (0, 2, 0), (1, 2, 0), (2, 2, 0),
      (1, 0, 1), (1, 1, 1), (1, 2, 1), (2, 0, 1), (2, 1, 1), (2, 2, 1)}
  have hT : T.card ≤ 12 := by decide
  refine (Finset.card_le_card_of_injOn g (fun e' he' ↦ ?_) fun e' he' e'' he'' h ↦ ?_).trans hT
  · obtain ⟨_, h1, h2⟩ := Lattice.mem_touching.1 he'
    rcases coords_of_touches_plaquette h1 h2 with h | h <;>
      simp only [T, h.1, g, Fin.isValue, one_ne_zero, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, and_true, and_false, or_false,
        false_or, zero_ne_one] <;> omega
  · obtain ⟨_, h1, h2⟩ := Lattice.mem_touching.1 he'
    obtain ⟨_, h3, h4⟩ := Lattice.mem_touching.1 he''
    simp only [g, Prod.mk.injEq] at h
    refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) h.2.2
    all_goals rcases coords_of_touches_plaquette h1 h2 with h5 | h5 <;>
      rcases coords_of_touches_plaquette h3 h4 with h6 | h6 <;> omega

/-- A link touches at most six plaquettes. -/
theorem card_filter_touching_plaquette_le (e : Link L) :
    (Finset.univ.filter fun p : Corner L ↦
      e ∈ (squareLinks L).touching (plaquette p).links).card ≤ 6 := by
  classical
  let g : Corner L → ℕ × ℕ := fun p ↦ (e.1.1 + 1 - p.val.1, e.1.2 + 1 - p.val.2)
  let T : Finset (ℕ × ℕ) := if e.2 = 0 then
    {(0, 1), (1, 1), (2, 1), (0, 2), (1, 2), (2, 2)} else
    {(1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)}
  have hT : T.card ≤ 6 := by
    simp only [T]; split_ifs <;> decide
  refine (Finset.card_le_card_of_injOn g (fun p hp ↦ ?_) fun p hp q hq h ↦ ?_).trans hT
  · obtain ⟨_, h1, h2⟩ := Lattice.mem_touching.1 (Finset.mem_filter.1 hp).2
    rcases coords_of_touches_plaquette h1 h2 with h | h <;>
      simp only [T, h.1, g, ite_true, Fin.isValue, one_ne_zero, ite_false, Finset.coe_insert,
        Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] <;> omega
  · obtain ⟨_, h1, h2⟩ := Lattice.mem_touching.1 (Finset.mem_filter.1 hp).2
    obtain ⟨_, h3, h4⟩ := Lattice.mem_touching.1 (Finset.mem_filter.1 hq).2
    simp only [g, Prod.mk.injEq] at h
    refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    all_goals rcases coords_of_touches_plaquette h1 h2 with h5 | h5 <;>
      rcases coords_of_touches_plaquette h3 h4 with h6 | h6 <;> omega

/-! ### The sites of the dressed terms -/

/-- The sites of a dressed term: the links that touch the plaquette, or the ends of the link and the
links that touch it. -/
def dressedSites : Corner L ⊕ Link L → Finset (Link L ⊕ Vertex L) :=
  Sum.elim (fun p ↦ ((squareLinks L).touching (plaquette p).links).map Function.Embedding.inl)
    (dressedHopSites (squareLinks L))

theorem card_dressedSites_le (p : Corner L ⊕ Link L) : (dressedSites p).card ≤ 12 := by
  classical
  rcases p with p | e
  · rw [dressedSites, Sum.elim_inl, Finset.card_map]
    exact card_touching_plaquette_le p
  · rw [dressedSites, Sum.elim_inr, dressedHopSites, Finset.card_disjSum]
    have h1 := card_touching_singleton_le e
    have h2 := Finset.card_le_two (a := (squareLinks L).src e) (b := (squareLinks L).dst e)
    omega

theorem card_filter_mem_dressedSites_le (s : Link L ⊕ Vertex L) :
    (Finset.univ.filter fun p ↦ s ∈ dressedSites p).card ≤ 13 := by
  classical
  rcases s with e | x
  · refine (Finset.card_le_card (t := (Finset.univ.filter fun p : Corner L ↦
      e ∈ (squareLinks L).touching (plaquette p).links).disjSum ((squareLinks L).touching {e}))
        fun p hp ↦ ?_).trans ?_
    · have h1 := (Finset.mem_filter.1 hp).2
      rcases p with p | e'
      · refine Finset.inl_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_⟩)
        obtain ⟨e', he', h⟩ := Finset.mem_map.1 h1
        exact Sum.inl_injective h ▸ he'
      · refine Finset.inr_mem_disjSum.2 ?_
        obtain ⟨_, h2, h3⟩ := Lattice.mem_touching.1 (Finset.inl_mem_disjSum.1 h1)
        rw [Finset.mem_singleton.1 h2] at h3
        exact Lattice.mem_touching.2 ⟨e, Finset.mem_singleton_self e, h3.symm⟩
    · rw [Finset.card_disjSum]
      have h1 := card_filter_touching_plaquette_le e
      have h2 := card_touching_singleton_le e
      omega
  · refine (Finset.card_le_card (t := (Finset.univ.filter fun e : Link L ↦
      (squareLinks L).src e = x ∨ (squareLinks L).dst e = x).map Function.Embedding.inr)
        fun p hp ↦ ?_).trans ?_
    · have h1 := (Finset.mem_filter.1 hp).2
      rcases p with p | e
      · obtain ⟨e', -, h⟩ := Finset.mem_map.1 h1
        exact absurd h Sum.inl_ne_inr
      · refine Finset.mem_map.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ e, ?_⟩, rfl⟩
        have h2 := Finset.inr_mem_disjSum.1 h1
        rw [Finset.mem_insert, Finset.mem_singleton] at h2
        exact h2.imp Eq.symm Eq.symm
    · rw [Finset.card_map, Finset.filter_or]
      exact (Finset.card_union_le _ _).trans ((linkDegree_squareLinks_le x).trans (by norm_num))

/-- The positions of two links that touch are within distance two. -/
theorem edist_sitePos_of_touches {e e' : Link L} (h : (squareLinks L).Touches e e') :
    (planeDomainGraph (rectangularDomain (L + 1) (L + 1))).edist (sitePos (.inl e))
      (sitePos (.inl e')) ≤ 2 := by
  classical
  have hadj (e : Link L) := (SimpleGraph.edist_eq_one_iff_adj.2 (adj_src_dst e)).le
  have h1 : ∀ e : Link L, ∀ x, x = (squareLinks L).src e ∨ x = (squareLinks L).dst e →
      (planeDomainGraph (rectangularDomain (L + 1) (L + 1))).edist (sitePos (.inl e))
        (rectangleSiteEquiv (L + 1) (L + 1) x) ≤ 1 := by
    rintro e x (rfl | rfl)
    · exact (SimpleGraph.edist_self).trans_le zero_le_one
    · exact hadj e
  obtain ⟨x, h2, h3⟩ : ∃ x, (x = (squareLinks L).src e ∨ x = (squareLinks L).dst e) ∧
      (x = (squareLinks L).src e' ∨ x = (squareLinks L).dst e') := by
    rcases h with h | h | h | h
    exacts [⟨_, .inl rfl, .inl h⟩, ⟨_, .inl rfl, .inr h⟩, ⟨_, .inr rfl, .inl h⟩,
      ⟨_, .inr rfl, .inr h⟩]
  have h4 := h1 e' x h3
  rw [SimpleGraph.edist_comm] at h4
  exact SimpleGraph.edist_triangle.trans ((add_le_add (h1 e x h2) h4).trans
    (by norm_num [one_add_one_eq_two]))

theorem edist_dressedSites_le (p : Corner L ⊕ Link L) :
    ∀ s ∈ dressedSites p, ∀ s' ∈ dressedSites p,
      (planeDomainGraph (rectangularDomain (L + 1) (L + 1))).edist (sitePos s) (sitePos s') ≤
        (6 : ℕ) := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, ∀ s ∈ dressedSites p,
      (planeDomainGraph (rectangularDomain (L + 1) (L + 1))).edist w (sitePos s) ≤ 3 := by
    obtain ⟨w, hw⟩ := exists_edist_le_one p
    have h3 : ∀ e e', Sum.inl e ∈ termSites p → (squareLinks L).Touches e e' →
        (planeDomainGraph (rectangularDomain (L + 1) (L + 1))).edist w (sitePos (.inl e')) ≤ 3 :=
      fun e e' he h ↦ SimpleGraph.edist_triangle.trans
        ((add_le_add (hw _ he) (edist_sitePos_of_touches h)).trans (by norm_num))
    refine ⟨w, fun s hs ↦ ?_⟩
    rcases p with p | e
    · obtain ⟨e', he', rfl⟩ := Finset.mem_map.1 hs
      obtain ⟨e, h1, h2⟩ := Lattice.mem_touching.1 he'
      exact h3 e e' (Finset.mem_map_of_mem _ h1) h2
    · have hs' : s ∈ dressedHopSites (squareLinks L) e := hs
      rcases s with e' | x
      · obtain ⟨_, h1, h2⟩ := Lattice.mem_touching.1 (Finset.inl_mem_disjSum.1 hs')
        rw [Finset.mem_singleton.1 h1] at h2
        refine h3 e e' ?_ h2
        change Sum.inl e ∈ hopSites (squareLinks L) e
        simp [hopSites]
      · refine (hw (.inr x) ?_).trans (by norm_num)
        have h1 := Finset.inr_mem_disjSum.1 hs'
        rw [Finset.mem_insert, Finset.mem_singleton] at h1
        change Sum.inr x ∈ hopSites (squareLinks L) e
        simp only [hopSites, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq]
        tauto
  intro s hs s' hs'
  have h1 := hw s hs
  rw [SimpleGraph.edist_comm] at h1
  exact SimpleGraph.edist_triangle.trans ((add_le_add h1 (hw s' hs')).trans (by norm_num))

end MatterSites

end YangMills

end LGT

end

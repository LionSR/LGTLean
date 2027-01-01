/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ForestSize
import Mathlib.Combinatorics.Pigeonhole

/-!
# Peeling a forest in an oriented multigraph

The predicate refers directly to the existing closed-path definition
on the chosen sublattice. Each nonempty subfamily has a link with
exactly one incident end at some vertex.
-/

open Finset

noncomputable section

namespace LGT.Lattice

variable {V E : Type*} [DecidableEq E] {S D : Finset E}

/-- The selected edges form a forest, keeping all the vertices. -/
def ForestOn (Λ : Lattice V E) (S : Finset E) := (Λ.sublattice S id).IsForest

variable {Λ : Lattice V E} [DecidableEq V] [Finite V]

omit [Finite V] [DecidableEq E] in
private theorem endpoints_map (Λ : Lattice V E) (s : Finset S) :
    Λ.endpoints (s.map (Function.Embedding.subtype (· ∈ S))) =
      (Λ.sublattice S id).endpoints s := by
  classical
  rw [endpoints, map_eq_image, image_image, image_image]
  rfl

theorem forestOn_iff_card :
    Λ.ForestOn S ↔ ∀ D ⊆ S, D.Nonempty → D.card < (Λ.endpoints D).card := by
  constructor
  · intro h D hD hn
    let s := D.subtype (· ∈ S)
    have he : s.map (Function.Embedding.subtype (· ∈ S)) = D :=
      subtype_map_of_mem fun _ h ↦ hD h
    rw [← he, endpoints_map, card_map]
    rw [← he, map_nonempty] at hn
    exact IsForest.card_lt h hn
  · intro h
    refine isForest_of_card_lt fun s hs ↦ ?_
    have hsub : s.map (Function.Embedding.subtype (· ∈ S)) ⊆ S := by
      intro e he
      obtain ⟨b, -, rfl⟩ := mem_map.1 he
      exact b.property
    simpa only [endpoints_map, card_map] using h _ hsub (map_nonempty.2 hs)

omit [DecidableEq V] in
theorem ForestOn.mono (h : Λ.ForestOn S) (hD : D ⊆ S) : Λ.ForestOn D := by
  classical
  rw [forestOn_iff_card] at h ⊢
  exact fun s hs ↦ h _ (hs.trans hD)

theorem ForestOn.card_lt (h : Λ.ForestOn S) (hn : S.Nonempty) :
    S.card < (Λ.endpoints S).card := forestOn_iff_card.1 h _ Subset.rfl hn

/-- Even after forbidding one vertex there is a leaf. Count the two
ends of each edge separately to include loops in the argument. -/
theorem ForestOn.exists_leaf_avoiding (h : Λ.ForestOn S) (hn : S.Nonempty) (o : V) :
    ∃ e ∈ S, Λ.src e ≠ Λ.dst e ∧
      ((Λ.src e ≠ o ∧ Λ.src e ∉ Λ.endpoints (S.erase e)) ∨
        (Λ.dst e ≠ o ∧ Λ.dst e ∉ Λ.endpoints (S.erase e))) := by
  let f := fun z : E × Bool ↦ if z.2 then Λ.dst z.1 else Λ.src z.1
  let B := S ×ˢ (univ : Finset Bool)
  let C := B.filter (fun i ↦ f i ≠ o)
  have hc : C.card < ((Λ.endpoints S).erase o).card * 2 := by
    have h1 : B.card = S.card * 2 := by simp [B]
    have h2 := h.card_lt hn
    by_cases ho : o ∈ Λ.endpoints S
    · have hlt : C.card < B.card := by
        refine card_lt_card ⟨filter_subset .., fun h ↦ ?_⟩
        rcases mem_union.1 ho with ho | ho <;> obtain ⟨e, he, he'⟩ := mem_image.1 ho
        · exact (mem_filter.1 (h (show (e, false) ∈ B from
            mem_product.2 ⟨he, mem_univ _⟩))).2 he'
        exact (mem_filter.1 (h (show (e, true) ∈ B from
          mem_product.2 ⟨he, mem_univ _⟩))).2 he'
      rw [card_erase_of_mem ho]
      omega
    rw [erase_eq_of_notMem ho]
    have : C.card ≤ B.card := card_le_card (filter_subset ..)
    omega
  obtain ⟨v, hvo, hv'⟩ := exists_card_fiber_lt_of_card_lt_mul (f := f) hc
  obtain ⟨hne', hv⟩ := mem_erase.1 hvo
  have hm {e : E} {d : Bool} (he : e ∈ S) (h1 : f (e, d) = v) : (e, d) ∈ C :=
    mem_filter.2 ⟨mem_product.2 ⟨he, mem_univ _⟩, h1 ▸ hne'⟩
  have hu {e e' : E} {d d' : Bool} (he : e ∈ S) (he' : e' ∈ S)
      (h1 : f (e, d) = v) (h2 : f (e', d') = v) : e = e' ∧ d = d' :=
    Prod.mk.inj (card_le_one.1 (Nat.le_of_lt_succ hv') _
      (mem_filter.2 ⟨hm he h1, h1⟩) _
      (mem_filter.2 ⟨hm he' h2, h2⟩))
  have hout {e : E} {d : Bool} (he : e ∈ S) (h1 : f (e, d) = v) :
      v ∉ Λ.endpoints (S.erase e) := by
    intro h'
    rcases mem_union.1 h' with h' | h' <;> obtain ⟨e', he', h2⟩ := mem_image.1 h'
    · exact ne_of_mem_erase he' (hu (d' := false) he (mem_of_mem_erase he') h1 h2).1.symm
    exact ne_of_mem_erase he' (hu (d' := true) he (mem_of_mem_erase he') h1 h2).1.symm
  rcases mem_union.1 hv with hv | hv <;> obtain ⟨e, he, he'⟩ := mem_image.1 hv
  · exact ⟨e, he, fun h' ↦ Bool.false_ne_true
      (hu (d := false) (d' := true) he he he' (h'.symm.trans he')).2,
      .inl ⟨he'.symm ▸ hne', he'.symm ▸ hout (d := false) he he'⟩⟩
  exact ⟨e, he, fun h' ↦ Bool.false_ne_true
    (hu (d := false) (d' := true) he he (h'.trans he') he').2,
    .inr ⟨he'.symm ▸ hne', he'.symm ▸ hout (d := true) he he'⟩⟩

end LGT.Lattice

end

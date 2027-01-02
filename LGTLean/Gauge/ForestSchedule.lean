/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ForestLeaf

/-!
# An order of the links of a forest in which each has a free end

Let `D` be a set of links of a lattice. `Λ.Peels D S w` says that the list `w` contains every link
of `D` once, each with a choice of one of its ends, such that this end is different from the other
end and is no end of a later link in the list; `S` is the set of the chosen ends. So the links can
be removed in this order, each time at a leaf. In the reverse order, a gauge transformation with
prescribed values on the links of `D` can be computed vertex by vertex, as each link determines the
value at a new vertex. This file proves that every forest (`ForestOn`) has such a list, in which a
prescribed vertex `o` is not chosen. If the forest has `|V| - 1` links, all other vertices are
chosen.

## Main definitions

* `LGT.Lattice.tip`, `LGT.Lattice.Peels`.

## Main results

* `LGT.Lattice.ForestOn.schedule`, `LGT.Lattice.ForestOn.spanning_schedule`.
-/

open Finset

noncomputable section

namespace LGT.Lattice

variable {V E : Type*} [DecidableEq V] [DecidableEq E]
  {Λ : Lattice V E} {D : Finset E} {S : Finset V} {w : List (E × Bool)}

/-- The source (`s = true`) or the target (`s = false`) of the link `e`. -/
def tip (Λ : Lattice V E) (e : E) (s : Bool) := if s then Λ.src e else Λ.dst e

/-- The list `w` contains the links of `D`, each once, with a choice of an end of each link; the
chosen end is not the other end of the link and is no end of a later link in the list. `S` is the
set of the chosen ends. -/
inductive Peels (Λ : Lattice V E) : Finset E → Finset V → List (E × Bool) → Prop
  | nil : Peels Λ ∅ ∅ []
  | cons {e s D S w} (he : e ∉ D) (hd : Λ.src e ≠ Λ.dst e)
      (hv : Λ.tip e s ∉ Λ.endpoints D) (tail : Peels Λ D S w) :
      Peels Λ (insert e D) (insert (Λ.tip e s) S) ((e, s) :: w)

/-- The list has as many entries as `D` has links. -/
theorem Peels.length (h : Λ.Peels D S w) : w.length = D.card := by
  induction h with
  | nil => rfl
  | cons he _ _ _ ih => rw [List.length_cons, ih, card_insert_of_notMem he]

/-- The chosen ends are endpoints of `D`. -/
theorem Peels.vertices (h : Λ.Peels D S w) : S ⊆ Λ.endpoints D := by
  induction h with
  | nil => exact empty_subset _
  | @cons e s D S _ he hd hv _ ih =>
    have hs : Λ.endpoints D ⊆ Λ.endpoints (insert e D) := by
      simp only [endpoints, image_insert]
      exact union_subset_union (subset_insert ..) (subset_insert ..)
    refine insert_subset ?_ (ih.trans hs)
    cases s
    · exact dst_mem_endpoints (mem_insert_self ..)
    exact src_mem_endpoints (mem_insert_self ..)

/-- There are as many chosen ends as links: no vertex is chosen twice. -/
theorem Peels.card (h : Λ.Peels D S w) : S.card = D.card := by
  induction h with
  | nil => rfl
  | cons he _ hv t ih =>
    rw [card_insert_of_notMem (fun h ↦ hv (t.vertices h)), card_insert_of_notMem he, ih]

/-- The links of a forest have an order with a free end of each link, in which a prescribed vertex
`o` is never chosen. -/
theorem ForestOn.schedule [Finite V] (h : Λ.ForestOn D) (o : V) :
    ∃ S w, Λ.Peels D S w ∧ o ∉ S := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hn : D.Nonempty
    · obtain ⟨e, he, hd, hv⟩ := h.exists_leaf_avoiding hn o
      obtain ⟨S, w, ht, ho⟩ := ih _ (erase_ssubset he) (h.mono (erase_subset ..))
      have hs : ∃ s, Λ.tip e s ≠ o ∧ Λ.tip e s ∉ Λ.endpoints (D.erase e) := by
        rcases hv with hv | hv
        · exact ⟨true, hv⟩
        exact ⟨false, hv⟩
      obtain ⟨s, h1, h2⟩ := hs
      refine ⟨insert (Λ.tip e s) S, (e, s) :: w, ?_, by simp [Ne.symm h1, ho]⟩
      simpa only [insert_erase he] using Peels.cons (notMem_erase e D) hd h2 ht
    rw [not_nonempty_iff_eq_empty.1 hn]
    exact ⟨∅, [], .nil, notMem_empty _⟩

/-- If a forest has `|V| - 1` links, its links have an order with a free end of each link in which
the chosen ends are all vertices other than `o`. -/
theorem ForestOn.spanning_schedule [Fintype V] (h : Λ.ForestOn D)
    (hc : D.card + 1 = Fintype.card V) (o : V) :
    ∃ w, Λ.Peels D (univ.erase o) w := by
  obtain ⟨S, w, hp, ho⟩ := h.schedule o
  have he : S = univ.erase o := by
    apply eq_of_subset_of_card_le
    · exact fun v hv ↦ mem_erase.2 ⟨fun h ↦ ho (h ▸ hv), mem_univ _⟩
    rw [card_erase_of_mem (mem_univ _), card_univ, hp.card, ← hc, Nat.add_sub_cancel]
  exact ⟨w, he ▸ hp⟩

end LGT.Lattice

end

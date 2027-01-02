/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ForestLeaf

/-!
# Linear schedules for eliminating forest constraints

A schedule uses each link once and solves for a different vertex each
time. In reverse it builds a gauge out from the roots. In forward order
on the dual lattice it solves for missing links from plaquette data.
-/

open Finset

noncomputable section

namespace LGT.Lattice

variable {V E : Type*} [DecidableEq V] [DecidableEq E]
  {Λ : Lattice V E} {D : Finset E} {S : Finset V} {w : List (E × Bool)}

/-- Endpoint selected by a schedule entry. -/
def tip (Λ : Lattice V E) (e : E) (s : Bool) := if s then Λ.src e else Λ.dst e

/-- Eliminate precisely the edges `D` and vertices `S`, in the given order. -/
inductive Peels (Λ : Lattice V E) : Finset E → Finset V → List (E × Bool) → Prop
  | nil : Peels Λ ∅ ∅ []
  | cons {e s D S w} (he : e ∉ D) (hd : Λ.src e ≠ Λ.dst e)
      (hv : Λ.tip e s ∉ Λ.endpoints D) (tail : Peels Λ D S w) :
      Peels Λ (insert e D) (insert (Λ.tip e s) S) ((e, s) :: w)

theorem Peels.length (h : Λ.Peels D S w) : w.length = D.card := by
  induction h with
  | nil => rfl
  | cons he _ _ _ ih => rw [List.length_cons, ih, card_insert_of_notMem he]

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

theorem Peels.card (h : Λ.Peels D S w) : S.card = D.card := by
  induction h with
  | nil => rfl
  | cons he _ hv t ih =>
    rw [card_insert_of_notMem (fun h ↦ hv (t.vertices h)), card_insert_of_notMem he, ih]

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

/-- In the spanning case one may omit any prescribed vertex. -/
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

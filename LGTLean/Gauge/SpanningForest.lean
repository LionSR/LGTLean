/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ForestGradient

/-!
# Spanning trees and the propagation of a predicate

Let `D` be a set of links of a lattice with `|D| = |V| - 1`. This file proves that `D` is a forest
(`ForestOn`) if and only if for a vertex `o` every predicate on the vertices that holds at `o`, and
has the same truth value at the two ends of every link of `D`, holds at all vertices. Thus with this
number of links a forest is a spanning tree, and a connected set of links is a forest.

The first direction uses an order of the links in which each has an end that is no end of a later
link (`Peels`, `LGTLean/Gauge/ForestSchedule.lean`).

## Main results

* `LGT.Lattice.ForestOn.propagate`, `LGT.Lattice.forestOn_of_propagate`.
-/

open Finset

noncomputable section

namespace LGT.Lattice

variable {V E : Type*} [DecidableEq V] [DecidableEq E]
  {Λ : Lattice V E} {D : Finset E} {S : Finset V} {w : List (E × Bool)}

/-- Let the links `D` be removed one by one from their leaves, with the set `S` of leaves. A
predicate that has the same value at both ends of each link of `D` and holds at the endpoints
outside `S` holds on `S`. -/
theorem Peels.propagate (h : Λ.Peels D S w) (P : V → Prop)
    (ho : ∀ v ∈ Λ.endpoints D, v ∉ S → P v)
    (hp : ∀ e ∈ D, P (Λ.src e) ↔ P (Λ.dst e)) : ∀ v ∈ S, P v := by
  induction h with
  | nil => simp
  | @cons e s D S w he hd hv t ih =>
    have hs : Λ.endpoints D ⊆ Λ.endpoints (insert e D) := by
      simp only [endpoints, image_insert]
      exact union_subset_union (subset_insert ..) (subset_insert ..)
    have h1 : ∀ v ∈ S, P v := ih (fun v h h' ↦ ho _ (hs h)
      (fun h2 ↦ (mem_insert.1 h2).elim (fun he ↦ hv (he ▸ h)) h'))
      (fun a ha ↦ hp _ (mem_insert_of_mem ha))
    have h2 (v) (h : v ∈ Λ.endpoints (insert e D)) (hn : v ≠ Λ.tip e s) : P v := by
      by_cases h' : v ∈ S
      · exact h1 v h'
      exact ho v h (by simp [hn, h'])
    intro v h
    rcases mem_insert.1 h with rfl | h
    · cases s
      · exact (hp e (mem_insert_self ..)).1 (h2 _ (src_mem_endpoints (mem_insert_self ..)) hd)
      exact (hp e (mem_insert_self ..)).2 (h2 _ (dst_mem_endpoints (mem_insert_self ..)) hd.symm)
    exact h1 v h

variable [Fintype V]

omit [DecidableEq V] in
/-- If a forest has `|V| - 1` links, a predicate that holds at one vertex and has the same value at
both ends of every link holds at every vertex. -/
theorem ForestOn.propagate (h : Λ.ForestOn D) (hc : D.card + 1 = Fintype.card V)
    (o : V) (P : V → Prop) (ho : P o) (hp : ∀ e ∈ D, P (Λ.src e) ↔ P (Λ.dst e)) :
    ∀ v, P v := by
  classical
  obtain ⟨w, hw⟩ := h.spanning_schedule hc o
  have hu : ∀ v, v ∉ univ.erase o → P v := by simpa using ho
  intro v
  by_cases hv : v ∈ univ.erase o
  · exact hw.propagate P (fun v _ ↦ hu v) hp v hv
  exact hu v hv

omit [DecidableEq V] in
/-- Let `D` have `|V| - 1` links. If every predicate that holds at `o` and has the same value at
both ends of every link of `D` holds at all vertices, then `D` is a forest. -/
theorem forestOn_of_propagate (hc : D.card + 1 = Fintype.card V) (o : V)
    (hp : ∀ P : V → Prop, P o → (∀ e ∈ D, P (Λ.src e) ↔ P (Λ.dst e)) → ∀ v, P v) :
    Λ.ForestOn D := by
  classical
  let G := Multiplicative (ZMod 2)
  let : Fintype G := Fintype.ofEquiv (ZMod 2) Multiplicative.ofAdd
  let T := univ.erase o
  let i := fun k : T → G ↦ fun v ↦ if hv : v ∈ T then k ⟨v, hv⟩ else 1
  let f := fun k : T → G ↦ fun e : D ↦ i k (Λ.src e) * (i k (Λ.dst e))⁻¹
  have hi : Function.Injective f := by
    intro a b he
    have h1 : ∀ v, i a v = i b v := by
      apply hp (fun v ↦ i a v = i b v) (by simp [i, T])
      intro e h
      have hf : i a (Λ.src e) * (i a (Λ.dst e))⁻¹ =
          i b (Λ.src e) * (i b (Λ.dst e))⁻¹ := congrFun he ⟨e, h⟩
      constructor <;> intro he' <;> rw [he'] at hf <;> simpa using hf
    funext v
    simpa only [i, dite_eq_left v.property] using h1 v
  have h2 : Fintype.card (T → G) = Fintype.card (D → G) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
      show T = univ.erase o from rfl, card_erase_of_mem (mem_univ _),
      card_univ, ← hc, Nat.add_sub_cancel]
  rw [forestOn_iff_gradient G]
  intro y
  obtain ⟨k, hk⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hi, h2⟩).2 (fun e ↦ y e)
  exact ⟨i k, fun e he ↦ congrFun hk ⟨e, he⟩⟩

end LGT.Lattice

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.LocalParitySign

/-!
# The number of links near a link or a plaquette

On a graph where every vertex is an end of at most `z` links, a link has a vertex in common with at
most `2 z` links, and a closed path of `ℓ ≥ 1` links with at most `ℓ z` links. If in addition every
link lies in at most `q` plaquettes, a link is near at most `2 z (q + 1)` plaquettes and links.
These numbers enter in the constants of the expansions around strong coupling for theories with
fermions, where the sign of a term depends on the links near it
(`LGTLean/Gauge/LocalParitySign.lean`).

## Main results

* `LGT.Lattice.Path.exists_vertices` — the vertices of a path.
* `LGT.Lattice.card_touching_inr_le`, `LGT.Lattice.card_touching_inl_le` — the links near a link or
  a closed path.
* `LGT.Lattice.card_filter_mem_touching_le` — the plaquettes and links near a link.
-/

open Finset

namespace LGT

namespace Lattice

variable {V E P : Type*} [LinearOrder V] [DecidableEq E] {Λ : Lattice V E}

/-- The vertices where the steps of a path begin: at most as many as steps, and together with the
end of the path they contain both ends of every link of the path. -/
theorem Path.exists_vertices : ∀ {x y : V} (p : Λ.Path x y), ∃ W : Finset V, W.card ≤ p.length ∧
    x ∈ insert y W ∧ (0 < p.length → x ∈ W) ∧
      ∀ e ∈ p.links, Λ.src e ∈ insert y W ∧ Λ.dst e ∈ insert y W
  | _, _, .nil v => ⟨∅, by simp, by simp, fun h ↦ absurd h (lt_irrefl _), fun e he ↦ by
      simp [Path.links] at he⟩
  | _, y, .forward e p => by
    obtain ⟨W, h1, h2, -, h4⟩ := p.exists_vertices
    have hs : insert y W ⊆ insert y (insert (Λ.src e) W) :=
      insert_subset_insert _ (subset_insert _ _)
    refine ⟨insert (Λ.src e) W, (card_insert_le _ _).trans (Nat.add_le_add_right h1 1),
      by simp, fun _ ↦ mem_insert_self _ _, fun f hf ↦ ?_⟩
    rw [Path.links, mem_insert] at hf
    rcases hf with rfl | hf
    · exact ⟨by simp, hs h2⟩
    · exact ⟨hs (h4 f hf).1, hs (h4 f hf).2⟩
  | _, y, .backward e p => by
    obtain ⟨W, h1, h2, -, h4⟩ := p.exists_vertices
    have hs : insert y W ⊆ insert y (insert (Λ.dst e) W) :=
      insert_subset_insert _ (subset_insert _ _)
    refine ⟨insert (Λ.dst e) W, (card_insert_le _ _).trans (Nat.add_le_add_right h1 1),
      by simp, fun _ ↦ mem_insert_self _ _, fun f hf ↦ ?_⟩
    rw [Path.links, mem_insert] at hf
    rcases hf with rfl | hf
    · exact ⟨hs h2, by simp⟩
    · exact ⟨hs (h4 f hf).1, hs (h4 f hf).2⟩

omit [LinearOrder V] [DecidableEq E] in
theorem Touch.symm {e f : E} (h : Λ.Touch e f) : Λ.Touch f e := by
  rcases h with h | h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inr h.symm))

variable [Fintype E] {z q : ℕ}
  (hz : ∀ v, (univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ z)

include hz

omit [DecidableEq E] in
/-- At most `2 z` links touch a link. -/
theorem card_filter_touch_le (e : E) : (univ.filter fun f ↦ Λ.Touch f e).card ≤ 2 * z := by
  classical
  refine (card_le_card (t := (univ.filter fun f ↦ Λ.src f = Λ.src e ∨ Λ.dst f = Λ.src e) ∪
    univ.filter fun f ↦ Λ.src f = Λ.dst e ∨ Λ.dst f = Λ.dst e) fun f hf ↦ ?_).trans
      ((card_union_le _ _).trans ((add_le_add (hz _) (hz _)).trans_eq (two_mul z).symm))
  have h1 := (mem_filter.1 hf).2
  simp only [mem_union, mem_filter, mem_univ, true_and]
  rcases h1 with h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inr h)

omit [DecidableEq E] in
/-- At most `2 z` links are near a link. -/
theorem card_touching_inr_le (C : P → Finset E) (e : E) :
    (Λ.touching C (.inr e)).card ≤ 2 * z := by
  refine (card_le_card fun f hf ↦ ?_).trans (card_filter_touch_le hz e)
  obtain ⟨e', h1, h2⟩ := (mem_filter.1 hf).2
  obtain rfl : e' = e := mem_singleton.1 h1
  exact mem_filter.2 ⟨mem_univ f, Touch.symm h2⟩

/-- **The links near a closed path**: at most `z` for every link of the path. -/
theorem card_touching_inl_le {plaq : P → Σ x : V, Λ.Path x x} {p : P} (hp : 0 < (plaq p).2.length) :
    (Λ.touching (fun p ↦ (plaq p).2.links) (.inl p)).card ≤ (plaq p).2.length * z := by
  obtain ⟨W, h1, -, h3, h4⟩ := (plaq p).2.exists_vertices
  rw [insert_eq_of_mem (h3 hp)] at h4
  refine (card_le_card (t := W.biUnion fun v ↦ univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v)
    fun f hf ↦ ?_).trans ((card_biUnion_le_card_mul _ _ z fun v _ ↦ hz v).trans
      (Nat.mul_le_mul_right z h1))
  obtain ⟨e, he, h5⟩ := (mem_filter.1 hf).2
  have h6 := h4 e he
  rw [mem_biUnion]
  rcases h5 with h | h | h | h
  · exact ⟨_, h6.1, mem_filter.2 ⟨mem_univ f, Or.inl h.symm⟩⟩
  · exact ⟨_, h6.1, mem_filter.2 ⟨mem_univ f, Or.inr h.symm⟩⟩
  · exact ⟨_, h6.2, mem_filter.2 ⟨mem_univ f, Or.inl h.symm⟩⟩
  · exact ⟨_, h6.2, mem_filter.2 ⟨mem_univ f, Or.inr h.symm⟩⟩

/-- **The plaquettes and links near a link**: at most `2 z (q + 1)`. -/
theorem card_filter_mem_touching_le [Fintype P] {C : P → Finset E}
    (hq : ∀ e, (univ.filter fun p ↦ e ∈ C p).card ≤ q) (f : E) :
    (univ.filter fun k ↦ f ∈ Λ.touching C k).card ≤ 2 * z * (q + 1) := by
  classical
  set A := univ.filter fun e ↦ Λ.Touch e f with hA
  refine (card_le_card (t := (A.biUnion fun e ↦ univ.filter fun p ↦ e ∈ C p).disjSum A)
    fun k hk ↦ ?_).trans ?_
  · obtain ⟨e, h1, h2⟩ := (mem_filter.1 (mem_filter.1 hk).2).2
    have h3 : e ∈ A := mem_filter.2 ⟨mem_univ e, h2⟩
    rcases k with p | e'
    · exact inl_mem_disjSum.2 (mem_biUnion.2 ⟨e, h3, mem_filter.2 ⟨mem_univ p, h1⟩⟩)
    · obtain rfl : e = e' := mem_singleton.1 h1
      exact inr_mem_disjSum.2 h3
  · rw [card_disjSum, Nat.mul_add, Nat.mul_one]
    have h4 : A.card ≤ 2 * z := card_filter_touch_le hz f
    exact add_le_add ((card_biUnion_le_card_mul A _ q fun e _ ↦ hq e).trans
      (Nat.mul_le_mul_right q h4)) h4

end Lattice

end LGT

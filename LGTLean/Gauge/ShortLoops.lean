/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ShortestPath
import LGTLean.Gauge.WilsonAdjoint

/-!
# Short closed paths through every vertex

Let every vertex of a lattice lie on a closed path of length between `1` and `k` without repeated
links (`HasShortLoops k`). If the closed paths through two vertices `x` and `y` have a common link,
then `x` and `y` are connected by a path without repeated links whose length is at most the sum of
the lengths of the two closed paths: one follows the first closed path to an end of the common link
and the second from there to `y`. So for two vertices either there is a short path between them, or
there are short closed paths through them without a common link. These are the two cases in the
question on screening in arXiv:1701.06941, §4.2, lines 1757–1768.

## Main definitions

* `LGT.Lattice.HasShortLoops`.

## Main results

* `LGT.Lattice.Path.exists_short_path_of_shared_link`,
  `LGT.Lattice.Path.exists_rebase_of_mem_links`.
-/

namespace LGT.Lattice

variable {V E : Type*} [DecidableEq E] {Λ : Lattice V E}

variable (Λ) in
/-- Each vertex lies on a nonempty closed path without repeated links of
length at most `k`. -/
def HasShortLoops (k : ℕ) : Prop :=
  ∀ x : V, ∃ p : Λ.Path x x, 0 < p.length ∧ p.length ≤ k ∧ p.links.card = p.length

namespace Path

variable {x y z : V}

private theorem split_at_link {e : E} (hz : z = Λ.src e ∨ z = Λ.dst e) :
    ∀ {x y : V} (p : Λ.Path x y), e ∈ p.links →
      ∃ (a : Λ.Path x z) (b : Λ.Path z y), a.append b = p
  | _, _, .nil _, he => by simp [links] at he
  | _, _, .forward f p, he => by
    rcases Finset.mem_insert.mp he with h | h
    · subst f
      rcases hz with rfl | rfl
      · exact ⟨.nil _, .forward e p, rfl⟩
      · exact ⟨.forward e (.nil _), p, rfl⟩
    · obtain ⟨a, b, rfl⟩ := split_at_link hz p h
      exact ⟨.forward f a, b, rfl⟩
  | _, _, .backward f p, he => by
    rcases Finset.mem_insert.mp he with h | h
    · subst f
      rcases hz with rfl | rfl
      · exact ⟨.backward e (.nil _), p, rfl⟩
      · exact ⟨.nil _, .backward e p, rfl⟩
    · obtain ⟨a, b, rfl⟩ := split_at_link hz p h
      exact ⟨.backward f a, b, rfl⟩

/-- A closed path can be started at either end of any of its links, with the same set of links and
the same length. -/
theorem exists_rebase_of_mem_links (p : Λ.Path x x) {e : E} (he : e ∈ p.links)
    (hz : z = Λ.src e ∨ z = Λ.dst e) :
    ∃ q : Λ.Path z z, q.links = p.links ∧ q.length = p.length := by
  obtain ⟨a, b, rfl⟩ := split_at_link hz p he
  exact ⟨b.append a, by rw [links_append, links_append, Finset.union_comm],
    by rw [length_append, length_append, Nat.add_comm]⟩

/-- If a closed path at `x` and a closed path at `y` have a common link, there is a path from `x` to
`y` without repeated links whose length is at most the sum of their lengths. -/
theorem exists_short_path_of_shared_link (p : Λ.Path x x) (q : Λ.Path y y)
    (h : ¬ Disjoint p.links q.links) :
    ∃ t : Λ.Path x y, t.links.card = t.length ∧ t.length ≤ p.length + q.length := by
  obtain ⟨e, he, he'⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨a, ha⟩ := (exists_length_le_of_mem_links p he).1
  obtain ⟨b, hb⟩ := (exists_length_le_of_mem_links q he').1
  obtain ⟨t, ht⟩ := exists_shortest ⟨a.reverse.append b⟩
  exact ⟨t, t.card_links_eq_length_of_shortest ht, (ht _).trans
    (by rw [length_append, length_reverse]; exact Nat.add_le_add ha hb)⟩

end Path

end LGT.Lattice

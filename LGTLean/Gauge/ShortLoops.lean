/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ShortestPath
import LGTLean.Gauge.WilsonAdjoint

/-!
# Short loops at the vertices

A closed path can be based at either end of any one of its links. If two
such paths share a link there is a path between their base points no
longer than their combined length. This separates the short string and
the two-loop cases of the screening question in arXiv:1701.06941, §4.2,
lines 1757–1768.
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

/-- Move the base point of a closed path to either end of any link. -/
theorem exists_rebase_of_mem_links (p : Λ.Path x x) {e : E} (he : e ∈ p.links)
    (hz : z = Λ.src e ∨ z = Λ.dst e) :
    ∃ q : Λ.Path z z, q.links = p.links ∧ q.length = p.length := by
  obtain ⟨a, b, rfl⟩ := split_at_link hz p he
  exact ⟨b.append a, by rw [links_append, links_append, Finset.union_comm],
    by rw [length_append, length_append, Nat.add_comm]⟩

/-- Overlap of the two loops gives a short connecting string. -/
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

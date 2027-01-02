/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PathVertices
import LGTLean.Net.PolymerTruncation

/-!
# The links of a path form a connected family

Two links of a lattice are adjacent if they have a common end, and a set of links is connected if it
is not empty and cannot be divided into two nonempty parts without adjacent links
(`IsConnectedFamily Λ.linkEnds`, with `Λ.linkEnds e` the set of the two ends of `e`). The set of the
links of a path of positive length is connected, and the first vertex of the path is an end of one
of them (`LGT.Lattice.isConnectedFamily_links`).
-/

open Finset ManyBody

namespace LGT

namespace Lattice

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E}

/-- The links of a path of positive length are a connected family, and the first vertex of the path
is an end of one of them. -/
theorem isConnectedFamily_links : ∀ {x y : V} (p : Λ.Path x y), p.links.Nonempty →
    IsConnectedFamily Λ.linkEnds p.links ∧ x ∈ p.links.biUnion Λ.linkEnds
  | _, _, .nil _, h => absurd h (by simp [Lattice.Path.links])
  | _, _, .forward e p, _ => by
    have hx : Λ.src e ∈ Λ.linkEnds e := by simp [linkEnds]
    refine ⟨?_, mem_biUnion.2 ⟨e, mem_insert_self _ _, hx⟩⟩
    by_cases hp : p.links.Nonempty
    · obtain ⟨h1, h2⟩ := isConnectedFamily_links p hp
      exact h1.insert (not_disjoint_iff.2 ⟨Λ.dst e, by simp [linkEnds], h2⟩)
    · rw [Path.links, not_nonempty_iff_eq_empty.1 hp, insert_empty_eq]
      exact isConnectedFamily_singleton _ e
  | _, _, .backward e p, _ => by
    have hx : Λ.dst e ∈ Λ.linkEnds e := by simp [linkEnds]
    refine ⟨?_, mem_biUnion.2 ⟨e, mem_insert_self _ _, hx⟩⟩
    by_cases hp : p.links.Nonempty
    · obtain ⟨h1, h2⟩ := isConnectedFamily_links p hp
      exact h1.insert (not_disjoint_iff.2 ⟨Λ.src e, by simp [linkEnds], h2⟩)
    · rw [Path.links, not_nonempty_iff_eq_empty.1 hp, insert_empty_eq]
      exact isConnectedFamily_singleton _ e

end Lattice

end LGT

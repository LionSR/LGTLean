/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PathVertices
import LGTLean.Net.PolymerTruncation

/-!
# Path links are connected through their endpoints

For any nonempty lattice path `p`, its set of links `p.links` forms a connected family with
respect to `LGT.Lattice.linkEnds`, and the starting vertex of `p` lies in the union of its link
endpoints (`LGT.Lattice.isConnectedFamily_links`).
-/

open Finset ManyBody

namespace LGT

namespace Lattice

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E}

/-- The links of a path are connected through vertices, and the path starts at one of them. -/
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

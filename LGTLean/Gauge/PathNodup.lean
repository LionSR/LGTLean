/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PathSteps

/-!
# Paths that use no link twice

A path with as many different links as steps uses no link twice
(`LGT.Lattice.Path.nodup_linkList_of_card`).
-/

namespace LGT

theorem Lattice.Path.links_eq_toFinset_linkList {V E : Type*} [DecidableEq E] {Λ : Lattice V E} :
    ∀ {x y : V} (p : Λ.Path x y), p.links = p.linkList.toFinset
  | _, _, .nil _ => by simp [Lattice.Path.links]
  | _, _, .forward e p => by
    simp [Lattice.Path.links, Lattice.Path.links_eq_toFinset_linkList p]
  | _, _, .backward e p => by
    simp [Lattice.Path.links, Lattice.Path.links_eq_toFinset_linkList p]

/-- The link of a step of a path is a link of the path. -/
theorem Lattice.Path.mem_links_of_mem_steps {V E : Type*} [DecidableEq E] {Λ : Lattice V E}
    {x y : V} (p : Λ.Path x y) {s : E × Bool} (hs : s ∈ p.steps) : s.1 ∈ p.links := by
  rw [Lattice.Path.links_eq_toFinset_linkList, List.mem_toFinset]
  exact List.mem_map_of_mem hs

/-- A path with as many different links as steps uses no link twice. -/
theorem Lattice.Path.nodup_linkList_of_card {V E : Type*} [DecidableEq E] {Λ : Lattice V E}
    {x y : V} {p : Λ.Path x y} (hp : p.links.card = p.length) : p.linkList.Nodup := by
  rw [Lattice.Path.links_eq_toFinset_linkList, ← p.length_linkList] at hp
  exact Multiset.toFinset_card_eq_card_iff_nodup.1 hp

end LGT

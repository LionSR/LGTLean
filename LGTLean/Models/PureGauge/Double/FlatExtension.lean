/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.DualLeaf
import LGTLean.Models.PureGauge.Double.Curl
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Which sets of links are determined by the remaining ones in a flat configuration

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The dual lattice `LGT.squareDual L` has the plaquettes as vertices and the same
links, where a link joins the two plaquettes on its sides.

Let `G` be a nontrivial finite group and `D` a set of links. Flat configurations with values in `G`
are determined by their values outside `D` if and only if `D` is a forest of the dual lattice. It is
sufficient to know that the constant configuration `1` is the only flat one that equals `1` outside
`D`.

One direction is `LGT.QuantumDouble.uniqueCompletion_of_forest`. For the other one, a configuration
with values in a nontrivial cyclic subgroup of `G` is also one with values in `G`, so that the
theorem for commutative groups, `LGT.QuantumDouble.dual_forest_of_no_flat`, applies.

## Main results

* `LGT.QuantumDouble.uniqueCompletion_iff`: the equivalence.
* `LGT.QuantumDouble.exists_flat_of_cycle`: if `D` contains a cycle of the dual lattice, there is a
  nontrivial flat configuration supported on `D`, with values in a given nontrivial finite
  commutative group.
-/

open Finset LGT.GroupElement

noncomputable section

namespace LGT.QuantumDouble

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable [NeZero L] {G : Type*} [Group G]
  {D : Finset ((ZMod L × ZMod L) × Bool)}

/-- Let `G` be a nontrivial finite group. If the constant configuration `1` is the only flat
configuration that equals `1` outside `D`, then `D` is a forest of the dual lattice. -/
theorem dual_forest_of_identity_test [Finite G] [Nontrivial G]
    (h : ∀ x : ℰ → G, IsFlat (squareTorusPlaquettes L) x → (∀ e ∉ D, x e = 1) → x = 1) :
    (squareDual L).ForestOn D := by
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  let B := Subgroup.zpowers a
  let : CommGroup B := IsCyclic.commGroup
  let : Nontrivial B := ⟨⟨⟨a, Subgroup.mem_zpowers a⟩, 1, fun h ↦ ha (congrArg Subtype.val h)⟩⟩
  refine dual_forest_of_no_flat (A := B) fun x hx he ↦ ?_
  have h1 : IsFlat (squareTorusPlaquettes L) (B.subtype ∘ x) := by
    intro v
    rw [Lattice.Path.holonomy_map, hx v, map_one]
  have h2 := h _ h1 (fun e h' ↦ by rw [Function.comp_apply, he e h', map_one])
  exact funext fun e ↦ B.subtype_injective (congrFun h2 e)

/-- For a nontrivial finite group `G`, flat configurations on the torus are determined by their
values outside `D` if and only if `D` is a forest of the dual lattice. -/
theorem uniqueCompletion_iff (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    UniqueCompletion (squareTorusPlaquettes L) G D ↔ (squareDual L).ForestOn D := by
  refine ⟨fun h ↦ dual_forest_of_identity_test (G := G) ?_, uniqueCompletion_of_forest⟩
  exact fun x hx he ↦ h x 1 hx (fun _ ↦ Lattice.Path.holonomy_one _) he

/-- If `D` is not a forest of the dual lattice and `A` is a nontrivial finite commutative group,
then there is a flat configuration with values in `A`, different from the constant `1`, that
equals `1` outside `D`. -/
theorem exists_flat_of_cycle (A : Type*) [CommGroup A] [Finite A] [Nontrivial A]
    (h : ¬(squareDual L).ForestOn D) :
    ∃ x : ℰ → A, IsFlat (squareTorusPlaquettes L) x ∧ (∀ e ∉ D, x e = 1) ∧ x ≠ 1 := by
  by_contra! hn
  exact h (dual_forest_of_no_flat hn)

end LGT.QuantumDouble

end

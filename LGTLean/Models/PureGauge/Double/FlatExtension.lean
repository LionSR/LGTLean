/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.DualLeaf
import LGTLean.Models.PureGauge.Double.Curl
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Flat extension on the square torus

A set of erased links admits unique completion among flat fields of
a nontrivial finite group precisely when it forms a forest on the
dual lattice. Testing only the identity outside the set suffices.
An obstruction can always be found inside any given nontrivial
cyclic subgroup.
-/

open Finset LGT.GroupElement

noncomputable section

namespace LGT.QuantumDouble

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable [NeZero L] {G : Type*} [Group G]
  {D : Finset ((ZMod L × ZMod L) × Bool)}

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

theorem uniqueCompletion_iff (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    UniqueCompletion (squareTorusPlaquettes L) G D ↔ (squareDual L).ForestOn D := by
  refine ⟨fun h ↦ dual_forest_of_identity_test (G := G) ?_, uniqueCompletion_of_forest⟩
  exact fun x hx he ↦ h x 1 hx (fun _ ↦ Lattice.Path.holonomy_one _) he

theorem exists_flat_of_cycle (A : Type*) [CommGroup A] [Finite A] [Nontrivial A]
    (h : ¬(squareDual L).ForestOn D) :
    ∃ x : ℰ → A, IsFlat (squareTorusPlaquettes L) x ∧ (∀ e ∉ D, x e = 1) ∧ x ≠ 1 := by
  by_contra! hn
  exact h (dual_forest_of_no_flat hn)

end LGT.QuantumDouble

end

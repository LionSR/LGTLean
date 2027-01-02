/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Geometry
import LGTLean.Net.SpectralFlow.Geometry

/-!
# The radius of light cones

Let `V` be a finite set of sites with an integer-valued pseudodistance `g.dist`
(`ManyBody.SpectralFlow.Geometry`), and let `Γ` be a circuit geometry on `V`, a family of cells on
which gates act, each with a cost. Assume `RangeBound Γ g t`: any two sites of a cell are at
distance at most `t`, and at distance zero if the cell has cost zero. The depth of a circuit
counts the layers with a gate of positive cost.

Then a site `x` in the light cone of `y` through a layer of depth `e` has distance at most `t e`
from `y`. By the triangle inequality, the forward light cone of `y` through a unitary circuit of
depth `d` is contained in the ball of radius `t d` about `y`.

## Main definitions

* `ManyBody.Visibility.RangeBound`: the bound on the diameters of the cells.

## Main results

* `ManyBody.Visibility.RangeBound.step`, `ManyBody.Visibility.RangeBound.radius`,
  `ManyBody.Visibility.RangeBound.growth`: the radius of the light cone of a site through one
  layer, a list of layers and a circuit.
-/

open Finset Matrix QuantumCircuit
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility

variable {V : Type} [Fintype V] [DecidableEq V] {Γ : QuantumCircuit.Geometry V}
  {X Y : V → Type} {R S : Finset V} {x y : V}

local notation "𝓛" => Layer Γ KrausGate X X

variable {D : ℝ} {m t : ℕ} {g : ManyBody.SpectralFlow.Geometry V D m}

/-- Two sites in the same cell are at distance at most `t`, and at distance zero if the cell has
cost zero. -/
structure RangeBound (Γ : QuantumCircuit.Geometry V)
    (g : ManyBody.SpectralFlow.Geometry V D m) (t : ℕ) : Prop where
  /-- Every cell has diameter at most `t`. -/
  dist : ∀ b, ∀ x ∈ Γ.cell b, ∀ y ∈ Γ.cell b, g.dist x y ≤ t
  /-- Every cell of cost zero has diameter zero. -/
  free : ∀ b, Γ.cost b = 0 → ∀ x ∈ Γ.cell b, ∀ y ∈ Γ.cell b, g.dist x y = 0

/-- A site in the light cone of `y` through a layer `l` is at distance at most `t * l.depth` from
`y`. -/
theorem RangeBound.step (h : RangeBound Γ g t) (l : Layer Γ KrausGate X Y)
    (hx : x ∈ l.lightCone {y}) : g.dist y x ≤ t * l.depth := by
  rcases mem_union.1 hx with hh | hh
  · rw [mem_singleton.1 hh, g.refl]
    exact Nat.zero_le _
  obtain ⟨b, hb, hx⟩ := mem_biUnion.1 hh
  obtain ⟨hb, v, hv⟩ := mem_filter.1 hb
  obtain ⟨hv, eq⟩ := mem_inter.1 hv
  rw [mem_singleton.1 eq] at hv
  rcases (Nat.zero_le (Γ.cost b)).eq_or_lt with hz | hp
  · rw [h.free b hz.symm _ hv _ hx]
    exact Nat.zero_le _
  rw [step_depth l hb hp, mul_one]
  exact h.dist _ _ hv _ hx

/-- A site in the light cone of `y` through a list of layers is at distance at most `t d` from
`y`, where `d` is the sum of the depths of the layers. -/
theorem RangeBound.radius (h : RangeBound Γ g t) (ls : List 𝓛)
    (hx : x ∈ cone ls {y}) : g.dist y x ≤ t * (ls.map Layer.depth).sum := by
  induction ls generalizing x with
  | nil =>
    rw [cone] at hx
    rw [mem_singleton.1 hx, g.refl]
    exact Nat.zero_le _
  | cons l ls ih =>
    obtain ⟨z, hz, h1⟩ := layer_source l hx
    rw [List.map_cons, List.sum_cons, mul_add, add_comm]
    exact (g.triangle y z x).trans (Nat.add_le_add (ih hz) (h.step _ h1))

variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- A site in the forward light cone of `y` through a unitary circuit `c` is at distance at most
`t * c.depth` from `y`. -/
theorem RangeBound.growth (h : RangeBound Γ g t) (c : UnitaryCircuit Γ X)
    (hx : x ∈ cone c.adjoint.layers {y}) : g.dist y x ≤ t * c.depth := by
  have he := h.radius c.adjoint.layers hx
  rwa [← UnitaryCircuit.depth_eq_sum, UnitaryCircuit.depth_adjoint] at he

end ManyBody.Visibility

end

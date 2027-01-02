/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Circuit.Model.Unitary

/-!
# Light cones of a list of layers, site by site

A geometry `Γ` on a set of sites `V` (`QuantumCircuit.Geometry`) is a family of cells, the finite
sets of sites on which a gate may act, each with a cost. A layer consists of gates on pairwise
disjoint cells and of operations at the remaining single sites. The light cone of a set `S`
through one layer is the union of `S` with the cells of the layer that meet `S`. For a list of
layers, `cone ls S` applies the last layer of the list first.

A site in `cone ls S` already lies in `cone ls {y}` for some `y ∈ S`, so that a light cone is
controlled by the cones of single sites. The cones give the support of evolved operators: if `c`
is a unitary circuit with matrix `c.op` and `O` acts on the sites in `S`, then `c.op O c.opᴴ` acts
on the sites in the cone of `S` through the layers of the adjoint circuit. The dimension at a site
and the number of Kraus operators of a gate play no role.

## Main definitions

* `ManyBody.Visibility.cone`: the light cone through a list of layers.

## Main results

* `ManyBody.Visibility.cone_source`, `ManyBody.Visibility.cone_disjoint`: reduction to the cones
  of single sites.
* `ManyBody.Visibility.propagate`: the support of `c.op O c.opᴴ`.
-/

open Finset Matrix QuantumCircuit
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility

variable {V : Type} [Fintype V] [DecidableEq V] {Γ : QuantumCircuit.Geometry V}
  {X Y : V → Type} {R S : Finset V} {x y : V}

local notation "𝓛" => Layer Γ KrausGate X X

/-- The light cone of a set of sites through a list of layers. The last layer of the list acts
first, and each layer adds its cells that meet the set reached so far. -/
def cone : List 𝓛 → Finset V → Finset V
  | [], S => S
  | l :: ls, S => l.lightCone (cone ls S)

omit [Fintype V] in
/-- A site in the light cone of `S` through a layer lies in the light cone of some single site
`y ∈ S`. -/
theorem layer_source (l : Layer Γ KrausGate X Y) (h : x ∈ l.lightCone S) :
    ∃ y ∈ S, x ∈ l.lightCone {y} := by
  rcases mem_union.1 h with hx | hx
  · exact ⟨x, hx, mem_union.2 (.inl (mem_singleton_self _))⟩
  obtain ⟨b, hb, he⟩ := mem_biUnion.1 hx
  obtain ⟨hb, y, hy⟩ := mem_filter.1 hb
  obtain ⟨h1, h2⟩ := mem_inter.1 hy
  exact ⟨y, h2, mem_union.2 (.inr (mem_biUnion.2 ⟨b, mem_filter.2 ⟨hb, y,
    mem_inter.2 ⟨h1, mem_singleton_self _⟩⟩, he⟩))⟩

omit [Fintype V] in
/-- A site in the light cone of `S` through a list of layers lies in the light cone of some single
site `y ∈ S`. -/
theorem cone_source (ls : List 𝓛) (h : x ∈ cone ls S) :
    ∃ y ∈ S, x ∈ cone ls {y} := by
  induction ls generalizing x with
  | nil => exact ⟨x, h, mem_singleton_self _⟩
  | cons l ls ih =>
    obtain ⟨y, hy, hx⟩ := layer_source l h
    obtain ⟨z, hz, he⟩ := ih hy
    exact ⟨z, hz, l.lightCone_mono (singleton_subset_iff.2 he) hx⟩

omit [Fintype V] in
/-- If the cone of each site of `S` is disjoint from `R`, then so is the cone of `S`. -/
theorem cone_disjoint (ls : List 𝓛) (h : ∀ x ∈ S, Disjoint (cone ls {x}) R) :
    Disjoint (cone ls S) R := by
  refine disjoint_left.2 fun x hx hr ↦ ?_
  obtain ⟨y, hy, he⟩ := cone_source ls hx
  exact disjoint_left.1 (h _ hy) he hr

variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- The light cone of the circuit with the layers `ls` is contained in `cone ls S`. -/
theorem lightCone_subset (ls : List 𝓛) (S : Finset V) :
    (Circuit.seq ls).lightCone S ⊆ cone ls S := by
  induction ls with
  | nil => exact Subset.refl _
  | cons l ls ih =>
    rw [Circuit.seq, Circuit.lightCone, cone]
    exact l.lightCone_mono (Finset.sup_le fun _ _ ↦ ih)

/-- If `O` is supported on `S`, then `c.op O c.opᴴ` is supported on the cone of `S` through the
layers of the adjoint of `c`. -/
theorem propagate (c : UnitaryCircuit Γ X)
    {O : Matrix (Config X) (Config X) ℂ} (hO : O ∈ supportedOperators X S) :
    c.op * O * c.opᴴ ∈ supportedOperators X (cone c.adjoint.layers S) := by
  have h := c.adjoint.conjTranspose_mul_mul_mem_supportedOperators_lightCone hO
  rw [UnitaryCircuit.op_adjoint, conjTranspose_conjTranspose] at h
  exact supportedOperators_mono (lightCone_subset _ _) h

end ManyBody.Visibility

end

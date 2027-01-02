/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.GroundWave

/-!
# The ground space of the quantum double as a space of functions of the links

The ground space of the quantum double, `LGT.GroupElement.quantumDoubleGroundSpace`, is defined in
the library as a subspace of the states of a lattice gauge theory with matter at the vertices, where
the matter space at each vertex is one-dimensional. The coefficients of a state in the basis of
group elements are then functions of the link configurations `E → G` only.

This file transports the ground space to the Hilbert space `EuclideanSpace ℂ (E → G)` with its
standard inner product. Its image `doubleCode G plaq` consists of the functions that are gauge
invariant and vanish on configurations with nontrivial holonomy around some plaquette
(`GroundWave`). The lattice and the family `plaq` of plaquettes are arbitrary, and `G` is a finite
group.

## Main definitions

* `LGT.GroupElement.linkAmplitudes`: the coefficients of a state.
* `LGT.GroupElement.doubleCode`: the ground space as a subspace of `EuclideanSpace ℂ (E → G)`.

## Main results

* `LGT.GroupElement.mem_doubleCode`: membership in terms of `LGT.GroupElement.GroundWave`.
-/

open Matrix Finset ManyBody

noncomputable section

namespace LGT.GroupElement

variable {V E P G : Type*} [Group G] {Λ : Lattice V E}
  {plaq : P → Σ v : V, Λ.Path v v} {D : Finset E}
  {u w : (E → G) → ℂ}

variable [Fintype V] [Fintype E] [Fintype G]

/-- The linear equivalence from the states of the gauge theory without matter to the functions
`(E → G) → ℂ`, given by the coefficients in the basis of group elements. -/
def linkAmplitudes (V : Type*) [Fintype V] (E : Type*) [Fintype E] (G : Type*) [Fintype G] :
    PureState ℂ G V E ≃ₗ[ℂ] ((E → G) → ℂ) :=
  (pureBasis ℂ G V E).equivFun.trans
    (LinearEquiv.funCongrLeft ℂ ℂ (Equiv.uniqueProd _ _).symm)

omit [Group G] in
/-- The coefficient of a state at the basis element `(v, g)` does not depend on the trivial matter
configuration `v`. -/
theorem linkAmplitudes_repr (ψ : PureState ℂ G V E) (p : (V → Unit) × (E → G)) :
    (pureBasis ℂ G V E).repr ψ p = linkAmplitudes V E G ψ p.2 := by
  rcases p with ⟨v, g⟩
  rw [Subsingleton.elim v default]
  rfl

variable [DecidableEq V] [DecidableEq E] [DecidableEq G]

/-- A state lies in the ground space of the quantum double if and only if its coefficients are gauge
invariant and vanish on the configurations that are not flat. -/
theorem ground_iff_wave (ψ : PureState ℂ G V E) :
    ψ ∈ quantumDoubleGroundSpace ℂ G Λ plaq ↔ GroundWave plaq (linkAmplitudes V E G ψ) := by
  rw [mem_quantumDoubleGroundSpace_iff]
  simp only [linkAmplitudes_repr]
  exact ⟨fun h ↦ ⟨fun g ↦ h.1 (default, g), fun k g ↦ h.2 k (default, g)⟩,
    fun h ↦ ⟨fun p ↦ h.flat p.2, fun k p ↦ h.gauge k p.2⟩⟩

/-- The ground space of the quantum double as a subspace of the functions of the link
configurations, with the standard inner product. -/
def doubleCode (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (plaq : P → Σ v : V, Λ.Path v v) : Submodule ℂ (EuclideanSpace ℂ (E → G)) :=
  (quantumDoubleGroundSpace ℂ G Λ plaq).map
    ((linkAmplitudes V E G).trans (WithLp.linearEquiv 2 ℂ ((E → G) → ℂ)).symm).toLinearMap

/-- The elements of `doubleCode G plaq` are the gauge invariant functions that vanish on the
configurations that are not flat. -/
theorem mem_doubleCode {x : EuclideanSpace ℂ (E → G)} :
    x ∈ doubleCode G plaq ↔ GroundWave plaq x.ofLp := by
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    exact (ground_iff_wave ψ).1 hψ
  intro hx
  obtain ⟨ψ, hψ⟩ := (linkAmplitudes V E G).surjective x.ofLp
  exact ⟨ψ, (ground_iff_wave ψ).2 (hψ.symm ▸ hx), WithLp.ofLp_injective 2 hψ⟩

end LGT.GroupElement

end

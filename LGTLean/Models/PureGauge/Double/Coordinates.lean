/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.GroundWave

/-!
# Link coordinates of the quantum-double ground space

The only matter configuration is suppressed. The code is the image
of the tensor-product ground space under a linear equivalence.
-/

open Matrix Finset ManyBody

noncomputable section

namespace LGT.GroupElement

variable {V E P G : Type*} [Group G] {Λ : Lattice V E}
  {plaq : P → Σ v : V, Λ.Path v v} {D : Finset E}
  {u w : (E → G) → ℂ}

variable [Fintype V] [Fintype E] [Fintype G]

/-- Coefficients in the group-element basis. -/
def linkAmplitudes (V : Type*) [Fintype V] (E : Type*) [Fintype E] (G : Type*) [Fintype G] :
    PureState ℂ G V E ≃ₗ[ℂ] ((E → G) → ℂ) :=
  (pureBasis ℂ G V E).equivFun.trans
    (LinearEquiv.funCongrLeft ℂ ℂ (Equiv.uniqueProd _ _).symm)

omit [Group G] in
theorem linkAmplitudes_repr (ψ : PureState ℂ G V E) (p : (V → Unit) × (E → G)) :
    (pureBasis ℂ G V E).repr ψ p = linkAmplitudes V E G ψ p.2 := by
  rcases p with ⟨v, g⟩
  rw [Subsingleton.elim v default]
  rfl

variable [DecidableEq V] [DecidableEq E] [DecidableEq G]

theorem ground_iff_wave (ψ : PureState ℂ G V E) :
    ψ ∈ quantumDoubleGroundSpace ℂ G Λ plaq ↔ GroundWave plaq (linkAmplitudes V E G ψ) := by
  rw [mem_quantumDoubleGroundSpace_iff]
  simp only [linkAmplitudes_repr]
  exact ⟨fun h ↦ ⟨fun g ↦ h.1 (default, g), fun k g ↦ h.2 k (default, g)⟩,
    fun h ↦ ⟨fun p ↦ h.flat p.2, fun k p ↦ h.gauge k p.2⟩⟩

/-- The actual pure-gauge ground space with its natural coefficient inner product. -/
def doubleCode (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (plaq : P → Σ v : V, Λ.Path v v) : Submodule ℂ (EuclideanSpace ℂ (E → G)) :=
  (quantumDoubleGroundSpace ℂ G Λ plaq).map
    ((linkAmplitudes V E G).trans (WithLp.linearEquiv 2 ℂ ((E → G) → ℂ)).symm).toLinearMap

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

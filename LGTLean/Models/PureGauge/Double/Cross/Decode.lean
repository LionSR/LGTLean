/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Factor
import LGTLean.Net.Readout.Recovery

/-!
# Recovery of the ground states from a cross

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

Fix a vertex `r`. The cross `LGT.QuantumDouble.Cross.region r` consists of the `4 L - 2` links that
start in the column or in the row of `r`. There is a linear map `R` from the matrices on the cross
to the matrices on all links, a quantum channel, such that

    R (Tr_{off the cross} ρ) = ρ

for every ground state, every mixture of ground states, and more generally, with the identity acting
on the reference system, for every Hermitian matrix `ρ` on the product of a reference system and the
links whose columns lie in the ground space for each value of the reference.

A unitary operator `U` supported on the cross has the property
`LGT.QuantumDouble.Cross.Extracts r U` if it permutes the basis vectors and turns each flat
configuration, written as a gauge transform by `u` with `u r = 1` of the one with two windings on
the links of `Cross.marked r`, into one with the two windings on the links at `r` and values that
depend on `u` only on all other links. Such a `U` exists, and it maps each ground state `v` to a
product `f ⊗ z`, where `f` is a vector on the two links that start at `r` and `z` is a unit vector
on the other links which does not depend on `v` (`LGT.QuantumDouble.Cross.Extracts.factor`). The
channel `R` applies `U`, keeps the two links at `r`, adds the state `z` and applies the inverse of
`U`.

## Main definitions

* `LGT.QuantumDouble.Cross.residual`: the vector `z`.

## Main results

* `LGT.QuantumDouble.Cross.Extracts.exposes`: the product form, as an instance of
  `ManyBody.Registers.Exposes`.
* `LGT.QuantumDouble.Cross.Extracts.recovery`: the channel `R` and the recovery.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic
open ManyBody.Registers

noncomputable section

namespace LGT.QuantumDouble.Cross

variable {L t k : ℕ} [NeZero L] {G : Type} [Group G] {r : ZMod L × ZMod L}
  {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝕐" => (ℰ → G)

local notation "𝓚" => EuclideanSpace ℂ (ℰ → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)
local notation "𝒜" => RegionConfig 𝕏 (tips r)
local notation "𝒝" => ComplConfig 𝕏 (tips r)
local notation "𝒆" => cutEquiv 𝕏 (tips r)

variable [Fintype G] [DecidableEq G]
  {U : Matrix (((ZMod L × ZMod L) × Bool) → G) (((ZMod L × ZMod L) × Bool) → G) ℂ}

/-- The normalized vector on the links that do not start at `r` which is the common factor of
all ground states after the windings are read. -/
def residual (r : 𝒱) : EuclideanSpace ℂ (ComplConfig 𝕏 (tips r)) :=
  (‖rest (G := G) r‖ : ℂ)⁻¹ • rest r

omit [DecidableEq G] in
/-- The vector `residual r` has norm `1`. -/
theorem residual_unit (r : 𝒱) : ‖residual (G := G) r‖ = 1 := by
  simp [residual, norm_smul, rest_ne r]

/-- If `U` has the property `Extracts r`, then `U` maps every ground state to the product of a
vector on the two links at `r` and the unit vector `residual r`. -/
theorem Extracts.exposes (h : Extracts r U) :
    Exposes (tips r) (region r) 𝓦 U (residual r) := by
  refine ⟨tips_subset r, h.support, h.unitary, residual_unit _, fun x hx ↦ ?_⟩
  refine ⟨fun a ↦ x (seed r (labels a)) * (‖rest (G := G) r‖ : ℂ), ?_⟩
  funext y
  rw [h.factor hx, insertKet_mulVec, residual]
  simp [mul_assoc, rest_ne r]

/-- **Recovery from a cross.** Let `U` have the property `Extracts r`. The map
`R = rebuild (region r) U (residual r)` is a quantum channel. For every Hermitian matrix `ρ` on a
reference system times the links whose columns belong to the ground space for each reference value,
`R` applied to the partial trace of `ρ` onto the cross gives `ρ`. -/
theorem Extracts.recovery (h : Extracts r U) :
    let R := rebuild (region r) U (residual r)
    IsChannel R ∧ ∀ {A : Type} (ρ : Matrix (A × 𝕐) (A × 𝕐) ℂ), ρ.IsHermitian →
      (∀ a y, WithLp.toLp 2 (fun x ↦ ρ (a, x) y) ∈ 𝓦) →
      idTensorMap R (idTensorMap (retain 𝕏 (region r)) ρ) = ρ :=
  ⟨h.exposes.channel, fun ρ ↦ h.exposes.with_reference ρ⟩

end LGT.QuantumDouble.Cross

end

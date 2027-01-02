/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.TwoForests
import LGTLean.Models.PureGauge.Double.Coordinates
import LGTLean.Models.PureGauge.Double.Witnesses
import LGTLean.Models.PureGauge.Double.FlatExtension

/-!
# Exactly maximally mixed regions of the finite-group quantum double

These results concern the square torus at zero field. The predicate uses
the actual incidence of the erased links, even for side lengths one and
two. The two forest conditions are necessary and sufficient for maximal
mixing, which is stronger than erasure correction alone.
-/

open Finset Matrix ManyBody LGT.GroupElement
open LGT.QuantumDouble
open scoped InnerProductSpace

noncomputable section

namespace LGT.SquareTorus

variable {L : ℕ} [NeZero L] {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {D : Finset ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)

/-- **All matrix elements on the ground space.** This includes off-diagonal
transitions between different sectors. -/
theorem TwoForests.transition (hD : TwoForests D)
    {x y : 𝓚} (hx : x ∈ 𝓦) (hy : y ∈ 𝓦) :
    UniformTransition 𝕏 D x.ofLp y.ofLp :=
  (mem_doubleCode.1 hx).transition (mem_doubleCode.1 hy) hD.1
    (uniqueCompletion_of_forest hD.2)

theorem TwoForests.region (hD : TwoForests D) {x : 𝓚} (hx : x ∈ 𝓦) (hn : ‖x‖ = 1) :
    regionState (X := 𝕏) x D =
      ((Fintype.card G : ℂ) ^ D.card)⁻¹ • (1 : Matrix _ _ ℂ) := by
  have hu : UniformMarginal 𝕏 D x.ofLp := hD.transition hx hx
  rw [hu.state hn, card_regionConfig (X := 𝕏), prod_const]
  simp

variable (G) in
/-- **Classification for every nontrivial finite group.** One may equivalently
test the two explicitly given positive wave functions in `two_witnesses_iff`. -/
theorem uniform_iff_twoForests [Nontrivial G] :
    (∀ x ∈ 𝓦, UniformMarginal 𝕏 D x.ofLp) ↔ TwoForests D := by
  constructor
  · intro h
    have h1 := (ground_marginals_iff G (squareTorusPlaquettes L) (D := D)).1
      (fun u hu ↦ h (WithLp.toLp 2 u) (mem_doubleCode.2 hu))
    exact ⟨h1.1, (uniqueCompletion_iff G).1 h1.2⟩
  exact fun h _ hx ↦ h.transition hx hx

end LGT.SquareTorus

end

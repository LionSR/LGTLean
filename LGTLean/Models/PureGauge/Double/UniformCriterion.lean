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
# The regions on which all ground states of the torus are maximally mixed

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The dual lattice has the plaquettes as vertices and the same links, where a link
joins the two plaquettes on its sides. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

Let `D` be a set of links. For a nontrivial finite group `G`, all ground states have a maximally
mixed reduced state on `D` if and only if `D` contains neither a cycle of the torus nor a cycle of
the dual lattice (`TwoForests D`). In this case, moreover, for all ground states `x`, `y`

    Tr_{Dᶜ} |x⟩⟨y| = (⟨y, x⟩ / |G| ^ |D|) · 1 .

Every side length `L ≥ 1` is allowed, where for `L = 1` and `L = 2` the lattices have loops or
double links. The condition is stronger than the possibility to correct the loss of `D`.

The results for a general lattice, `LGT.GroupElement.ground_marginals_iff`, and the criterion
`LGT.QuantumDouble.uniqueCompletion_iff` for the torus are combined here.

## Main results

* `LGT.SquareTorus.TwoForests.transition`: the formula.
* `LGT.SquareTorus.TwoForests.region`: the reduced state of a normalized ground state.
* `LGT.SquareTorus.uniform_iff_twoForests`: the equivalence.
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

/-- If `D` contains no cycle of the torus or of the dual lattice, then the partial trace of `|x⟩⟨y|`
onto `D` is `⟨y, x⟩ / |G| ^ |D|` times the identity for all ground states `x` and `y`. -/
theorem TwoForests.transition (hD : TwoForests D)
    {x y : 𝓚} (hx : x ∈ 𝓦) (hy : y ∈ 𝓦) :
    UniformTransition 𝕏 D x.ofLp y.ofLp :=
  (mem_doubleCode.1 hx).transition (mem_doubleCode.1 hy) hD.1
    (uniqueCompletion_of_forest hD.2)

/-- If `D` contains no cycle of the torus or of the dual lattice, then the reduced state on `D`
of every normalized ground state is the identity divided by `|G| ^ |D|`. -/
theorem TwoForests.region (hD : TwoForests D) {x : 𝓚} (hx : x ∈ 𝓦) (hn : ‖x‖ = 1) :
    regionState (X := 𝕏) x D =
      ((Fintype.card G : ℂ) ^ D.card)⁻¹ • (1 : Matrix _ _ ℂ) := by
  have hu : UniformMarginal 𝕏 D x.ofLp := hD.transition hx hx
  rw [hu.state hn, card_regionConfig (X := 𝕏), prod_const]
  simp

variable (G) in
/-- **Regions with maximally mixed reduced states.** For a nontrivial finite group, the reduced
matrix on `D` of every ground state is a multiple of the identity if and only if `D`
contains no cycle of the torus and no cycle of the dual lattice. -/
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

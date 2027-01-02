/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Distance
import LGTLean.Net.Readout.TraceError

/-!
# Ground states cannot be recovered from fewer than `2 L` links

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

Let `K` be a set of fewer than `2 L` links. There are `2 L` disjoint cycles of `L` links, the
horizontal links of each row and the vertical links of each column, so that `K` is disjoint from one
of them. The operator on this cycle with the eigenvalue `1` for trivial and `-1` for nontrivial
holonomy gives, for a nontrivial finite group, two orthogonal normalized ground states with the same
partial trace onto `K`.

Hence for every map `R` from the matrices on `K` to the matrices on all links, linear or not, there
is a normalized ground state `x` such that the trace distance between `R` applied to the partial
trace of `|x⟩⟨x|` and `|x⟩⟨x|` is at least `1 / 2`. On the other hand, `4 L - 2` links can be
sufficient (`LGT.QuantumDouble.Cross.Extracts.recovery`).

## Main results

* `LGT.QuantumDouble.Cross.missing_cycle`, `LGT.QuantumDouble.Cross.cycle_collision`: the two
  states.
* `LGT.QuantumDouble.Cross.readout_lower`: the bound on the trace distance.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic
open ManyBody.Registers
open scoped InnerProductSpace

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
variable [Fintype G] [DecidableEq G]

variable {K : Finset ((ZMod L × ZMod L) × Bool)} [Nontrivial G]

/-- A set of fewer than `2 L` links is disjoint from the horizontal links of some row or from the
vertical links of some column. -/
theorem missing_cycle (hk : K.card < 2 * L) :
    ∃ b a, Disjoint K (cycle b a) := by
  have he : K.image slice ≠ univ := by
    intro h
    have hh : (K.image slice).card ≤ K.card := card_image_le
    rw [h, card_univ, Fintype.card_prod, ZMod.card, Fintype.card_bool] at hh
    exact hk.not_ge hh
  obtain ⟨⟨b, a⟩, hh⟩ := not_forall.1 (mt eq_univ_of_forall he)
  exact ⟨b, a, disjoint_left.2 fun e hk hc ↦ hh (mem_image.2 ⟨e, hk, mem_cycle.1 hc⟩)⟩

variable (G) in
/-- If `K` is disjoint from `cycle b a`, then for a nontrivial finite group there are two orthogonal
normalized ground states with the same partial trace onto `K`. -/
theorem cycle_collision {b : Bool} {a : ZMod L} (h : Disjoint K (cycle b a)) :
    ∃ x ∈ 𝓦, ‖x‖ = 1 ∧ ∃ y ∈ 𝓦, ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 ∧
      retain 𝕏 K (density x) = retain 𝕏 K (density y) := by
  obtain ⟨v, hv, vn, ev, w, hw, wn, ew, ho⟩ := signs G b a
  exact collision (test_unitary G b a) (test_mem G b a) h hv hw vn wn ho ev ew

/-- **Recovery needs at least `2 L` links.** Let `K` have fewer than `2 L` links, and let `R` be any
function from the matrices on `K` to the matrices on all links. For a nontrivial finite group there
is a normalized ground state `x` for which `R` applied to the partial trace of `|x⟩⟨x|` onto `K` has
trace distance at least `1 / 2` from `|x⟩⟨x|`. -/
theorem readout_lower (hk : K.card < 2 * L)
    (R : Matrix (RegionConfig 𝕏 K) (RegionConfig 𝕏 K) ℂ → Matrix 𝕐 𝕐 ℂ) :
    ∃ x ∈ 𝓦, ‖x‖ = 1 ∧ 1 / 2 ≤ traceDistance (R (retain 𝕏 K (density x))) (density x) := by
  obtain ⟨_, _, h⟩ := missing_cycle hk
  exact worst_error _ (cycle_collision G h) R

end LGT.QuantumDouble.Cross

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Distance
import LGTLean.Models.PureGauge.Double.Cross.Coverage
import LGTLean.Net.Visibility.Basis

/-!
# The weight in the ground space reached by a shallow unitary circuit

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

Let `v` be a unit vector proportional to the image of a product vector under a unitary circuit of
depth `d` on the link registers, and let `P` be the projection onto the ground space of a nontrivial
finite group `G`.

* If all gates act on at most `a` links, then `(L - a ^ d) ^ 2 ≤ L ^ 2 (1 - ‖P v‖²)`.
* If all gates act on sets of diameter at most `t`, then
  `(L - (2 t d + 1)) ^ 2 ≤ L ^ 2 (1 - ‖P v‖²)`.

Here negative differences are replaced by `0`. So the weight in the ground space is small as long as
`a ^ d` or `2 t d` is small compared to `L`.

There are `L²` crosses, the sets of the links that start in the column or the row of a vertex. Every
operator supported on links outside a cross acts as a scalar on the ground space
(`LGT.QuantumDouble.Cross.exact_detection`). The bounds count the crosses that are disjoint from the
light cone of a link, and use `ManyBody.Visibility.Family.projection`.

## Main results

* `LGT.QuantumDouble.Cross.missed_weight`: the bound from the number of crosses disjoint from every
  light cone.
* `LGT.QuantumDouble.Cross.fan_weight`, `LGT.QuantumDouble.Cross.range_weight`: the two cases above.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic
open ManyBody.Visibility QuantumCircuit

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

variable (L G) in
/-- Every operator supported on a set of links disjoint from some cross is a scalar on the
ground space, in the form `ManyBody.Visibility.Family` with error `0` for all crosses. -/
theorem readouts : Family 𝕏 𝓦 region (fun _ ↦ 0) :=
  fun _ _ hd _ ho _ ↦ exact_detection hd ho

variable [Nontrivial G] {a m : ℕ}
  {v : EuclideanSpace ℂ (((ZMod L × ZMod L) × Bool) → G)}

variable (L G) in
/-- For a nontrivial finite group the ground space has dimension at least `2`. -/
theorem rank : 1 < Module.finrank ℂ 𝓦 := by
  obtain ⟨x, hx, nx, _, y, hy, ny, _, ho⟩ := signs G false (0 : ZMod L)
  exact rank_of_pair hx hy nx ny ho

/-- Suppose that for every unitary circuit on `Γ` with the depth of `c`, the forward light cone
of each link is disjoint from at least `m` crosses. If a unit vector `v` is proportional to
the image of a product vector under `c`, then `m ≤ L ^ 2 (1 - ‖P v‖²)` for the projection
`P` onto the ground space. -/
theorem missed_weight (c : UnitaryCircuit Γ 𝕏)
    (hc : ∀ d : UnitaryCircuit Γ 𝕏, d.depth = c.depth → ∀ i,
      m ≤ (missed region (cone d.adjoint.layers {i})).card)
    (p : ℰ → G → ℂ) (α : ℂ) (he : v.ofLp = α • (c.op *ᵥ productVector p)) (hv : ‖v‖ = 1) :
    (m : ℝ) ≤ (L : ℝ) ^ 2 * (1 - ‖(𝓦).starProjection v‖ ^ 2) := by
  have h := (readouts L G).projection (rank L G) c hc p α he hv
  simpa only [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq, sum_const_zero, mul_zero,
    add_zero] using h

/-- Let every gate act on at most `a` links, and gates of cost zero on at most one. If a unit
vector `v` is proportional to the image of a product vector under a unitary circuit of depth
`d`, then `(L - a ^ d) ^ 2 ≤ L ^ 2 (1 - ‖P v‖²)` for the projection `P` onto the ground
space. -/
theorem fan_weight (h : Fan Γ a) (c : UnitaryCircuit Γ 𝕏)
    (p : ℰ → G → ℂ) (α : ℂ) (he : v.ofLp = α • (c.op *ᵥ productVector p)) (hv : ‖v‖ = 1) :
    ((L - a ^ c.depth : ℕ) : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 * (1 - ‖(𝓦).starProjection v‖ ^ 2) := by
  rw [← Nat.cast_pow]
  refine missed_weight c (fun d hd i ↦ missed_card ?_) p α he hv
  exact (h.growth d i).trans_eq (by rw [hd])

/-- Let every gate act on a set of diameter at most `t`, and at most zero if its cost is zero.
If a unit vector `v` is proportional to the image of a product vector under a unitary
circuit of depth `d`, then `(L - (2 t d + 1)) ^ 2 ≤ L ^ 2 (1 - ‖P v‖²)` for the projection
`P` onto the ground space. -/
theorem range_weight (h : RangeBound Γ (linkGeometry L) t) (c : UnitaryCircuit Γ 𝕏)
    (p : ℰ → G → ℂ) (α : ℂ) (he : v.ofLp = α • (c.op *ᵥ productVector p)) (hv : ‖v‖ = 1) :
    ((L - (2 * (t * c.depth) + 1) : ℕ) : ℝ) ^ 2 ≤
      (L : ℝ) ^ 2 * (1 - ‖(𝓦).starProjection v‖ ^ 2) := by
  rw [← Nat.cast_pow]
  refine missed_weight c (fun d hd i ↦ missed_ball i ?_) p α he hv
  intro e he'
  exact (h.growth d he').trans_eq (by rw [hd])

end LGT.QuantumDouble.Cross

end

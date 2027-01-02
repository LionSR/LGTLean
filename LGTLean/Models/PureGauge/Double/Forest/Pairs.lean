/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Scan
import LGTLean.Models.PureGauge.Double.Forest.Placement
import LGTLean.Models.PureGauge.Double.DepthUpper

/-!
# Circuits of two-site gates for the gauge transformation with gauges on a forest

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. For `r ≥ 1` cut both coordinates into intervals of `r` points, the last one
possibly shorter. This gives `chunks L r ^ 2` rectangles, `chunks L r = (L - 1) / r + 1`, and the
last vertex of each in both directions is its root. The links of the forest lead to the right in
each rectangle, and upwards in its last column (`LGTLean.Models.PureGauge.Double.Forest.Registers`).
The bijection `encode r` reads the value on the forest link that leaves a vertex as the gauge at
this vertex, with `1` at the roots, and applies this gauge transformation to the configuration that
is `1` on the forest and keeps the other values.

`Costed Γ d n F` (`ManyBody.Reversible.Costed`) says that a unitary circuit with gates on the cells
of `Γ`, of depth at most `d` and gate count at most `n`, maps the basis vector of `x` to that of
`F x` for every configuration `x`. The hypothesis `HasBlocks Γ (Pair (near t))` allows gates of cost
at most one on any two links whose starting points have `ℓ¹` distance at most `t` on the torus.

For `r, t ≥ 1` the map `encode r` has circuits of two-site gates on the link registers with

* depth `2 r + 2` and `3 L² + chunks L r ^ 2` gates, for `t = 1`;
* depth `4 (⌊log₂ min(r, t)⌋ + ⌊(r - 1) / t⌋ + 1) + 2` and `4 L²` gates, for every `t`.

The depth does not depend on `L`, and `L` need not be divisible by `r`. Four layers update the links
outside the forest, and differences along the rows and then along the columns of the rectangles
update the forest links.

## Main results

* `LGT.QuantumDouble.Forest.pairs`: the circuit with a parameter `k`, `2 ^ k ≤ t`.
* `LGT.QuantumDouble.Forest.nearest`, `LGT.QuantumDouble.Forest.fast`: the two cases above.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic

noncomputable section

namespace LGT.QuantumDouble.Forest

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

variable [Fintype G] [DecidableEq G]

/-- For `r ≥ 1` and `2 ^ k ≤ t` the map `encode r` is realized in depth
`4 + 2 * Chain.depth (r - 1) k` with at most `2 (L² + |roots|) + perEdge k * |forest|` gates on
pairs of links at distance at most `t`, where `Chain.depth n k = n / 2 ^ k + 2 k`, with the quotient
of natural numbers, and `perEdge k` is `1` for `k = 0` and `2` otherwise. -/
theorem pairs (hr : 0 < r) (ht : 2 ^ k ≤ t) (hΓ : HasBlocks Γ (Pair (near t))) :
    Costed Γ (4 + 2 * Chain.depth (r - 1) k)
      (2 * (L ^ 2 + (roots L r).card) + perEdge k * (forest L r).card)
      (encode (G := G) r) := by
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hh := (rows (L := L) hr).cost (G := G) ht hΓ
  have hv := (spines (L := L) hr).cost (G := G) ht hΓ
  have he := combine (outside_cost hr ht' hΓ) hh hv
  rw [← Nat.mul_add, dir_card] at he
  exact he

/-- For `r ≥ 1` the map `encode r` is realized in depth `2 r + 2` with at most
`3 L² + chunks L r ^ 2` gates on pairs of links at distance at most one. -/
theorem nearest (hr : 0 < r) (hΓ : HasBlocks Γ (Pair (near 1))) :
    Costed Γ (2 * r + 2) (3 * L ^ 2 + chunks L r ^ 2) (encode (G := G) r) := by
  refine (pairs hr (k := 0) le_rfl hΓ).mono ?_ ?_
  · rw [Chain.depth_zero]
    omega
  have := forest_card L r
  rw [← roots_card hr]
  simp only [perEdge, ↓reduceIte, one_mul]
  omega

/-- For `r, t ≥ 1` the map `encode r` is realized in depth `4 * depthScale r t + 2` with at most
`4 L²` gates on pairs of links at distance at most `t`. -/
theorem fast (hr : 0 < r) (ht : 0 < t) (hΓ : HasBlocks Γ (Pair (near t))) :
    Costed Γ (4 * depthScale r t + 2) (4 * L ^ 2) (encode (G := G) r) := by
  let := NeZero.mk hr.ne'
  refine (pairs hr (stride r ht) hΓ).mono ?_ ?_
  · have := rounded_depth r ht
    unfold pairDepth at this
    omega
  have := forest_card L r
  have := Nat.mul_le_mul_right (forest L r).card (perEdge_le (Nat.log 2 (min r t)))
  omega

end LGT.QuantumDouble.Forest

end

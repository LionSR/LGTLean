/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.WrapLines
import LGTLean.Models.PureGauge.Double.TreePairs
import LGTLean.Models.PureGauge.Double.EndpointsCircuit
import LGTLean.Models.PureGauge.DoubleDecoder

/-!
# A circuit of two-site gates that reads the windings

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. In the coordinates of `LGTLean.Models.PureGauge.TreeRegisters`, with gauges on a
spanning tree and the other links in the gauge that is `1` on the tree, `unpack` restores the link
values. The map `TreeRegisters.decode` first applies the inverse `pack` of `unpack`, and then
replaces the values along the two seams, the links that start in the column `x = -1` or the row
`y = -1` and cross it, by differences of neighbors. For a flat configuration the result has the two
windings on the links at the vertex `(-1, -1)`, the gauges on the tree, and `1` on all other links.

`Costed Γ d n F` (`ManyBody.Reversible.Costed`) says that a unitary circuit with gates on the cells
of `Γ`, of depth at most `d` and gate count at most `n`, maps the basis vector of `x` to that of
`F x` for every configuration `x`. The hypothesis `HasBlocks Γ (Pair (near t))` allows gates of cost
at most one on any two links whose starting points have `ℓ¹` distance at most `t` on the torus.

With `2 ≤ t` and `2 ^ k ≤ t` the map `decode` is realized on all configurations, flat or not, for
every finite group, with

    depth  4 + 3 ((L - 1) / 2 ^ k + 2 k),
    gates  2 (L² + 1) + (L + 3) (2 (L - 1) - (L - 1) / 2 ^ k)  ≤  4 L² + 4 L - 4.

For `k = 0` these are `3 L + 1` and `3 L² + 2 L - 1`.

## Main results

* `LGT.QuantumDouble.TreeRegisters.Dyadic.decode_cost`: the circuit.
* `LGT.QuantumDouble.TreeRegisters.Dyadic.pairWork_le`: the bound on the number of gates for all
  `k`.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters.Seam

noncomputable section

namespace LGT.QuantumDouble.TreeRegisters.Dyadic

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

omit [NeZero L] in
/-- For `j < L - 1` the link `wrap b (j + 1)` lies on a seam and does not start at `(-1, -1)`. -/
theorem wrap_active (b : Bool) {j : ℕ} (hj : j < L - 1) :
    normal (wrap (L := L) b (j + 1)) + 1 = 0 ∧ along (wrap (L := L) b (j + 1)) + 1 ≠ 0 := by
  rw [(wrap_spec _ _).2.1, (wrap_spec _ _).2.2, neg_ne_zero, Nat.cast_add_one]
  exact ⟨rfl, cast_ne hj⟩

variable [Fintype G] [DecidableEq G]

/-- For `2 ^ k ≤ t` the differences along both seams are computed in depth
`Chain.depth (L - 1) k` with `2 * Chain.work (L - 1) k` gates on pairs of links at distance
at most `t`. -/
theorem seams (hΓ : HasBlocks Γ (Pair (near t))) (ht : 2 ^ k ≤ t) :
    Costed Γ (Chain.depth (L - 1) k) (2 * Chain.work (L - 1) k)
      (diff (L := L) (G := G)) := by
  rw [← Fintype.card_bool]
  apply (wrap_fit ht).cost hΓ (wrapDiff G) (fun _ ↦ id)
  · intro x b j hj
    rw [diff, ite_eq_left (wrap_active b hj), wrap_step]
    simp [Chain.Difference.edge, Chain.operand, wrapDiff]
  intro x e he
  apply ite_eq_right
  intro h
  obtain ⟨j, hj, eq⟩ := wrap_target h
  exact he _ _ hj eq

/-- The bound `4 + 3 ((L - 1) / 2 ^ k + 2 k)` on the depth of the circuit for `decode`. -/
def pairDepth (L k : ℕ) := 4 + 3 * Chain.depth (L - 1) k

/-- The bound `2 (L² + 1) + (L + 3) (2 (L - 1) - (L - 1) / 2 ^ k)` on the number of gates of the
circuit for `decode`. -/
def pairWork (L k : ℕ) := 2 * (L ^ 2 + 1) + (L + 3) * Chain.work (L - 1) k

/-- For `t ≥ 2` and `2 ^ k ≤ t` the map `decode` is realized by a unitary circuit of depth at most
`pairDepth L k` with at most `pairWork L k` gates on pairs of links at distance at most `t`. -/
theorem decode_cost (hΓ : HasBlocks Γ (Pair (near t))) (h2 : 2 ≤ t) (ht : 2 ^ k ≤ t) :
    Costed Γ (pairDepth L k) (pairWork L k) (decode (L := L) (G := G)) := by
  have hc := unpack_cost (G := G) hΓ h2 (tree_cost hΓ ht)
  refine ((hc.reverse (H := pack) pack_unpack).then_do (seams hΓ ht)).mono ?_ ?_
  · unfold pairDepth
    omega
  exact le_of_eq (by unfold pairWork; ring)

/-- For `k = 0` the bound on the depth is `3 L + 1`. -/
theorem pairDepth_local (L : ℕ) [NeZero L] : pairDepth L 0 + 1 = 3 * L + 2 := by
  have := NeZero.pos L
  rw [pairDepth, Chain.depth_zero]
  omega

/-- For `k = 0` the bound on the number of gates is `3 L² + 2 L - 1`. -/
theorem pairWork_local (L : ℕ) [NeZero L] : pairWork L 0 + 1 = 3 * L ^ 2 + 2 * L := by
  obtain _ | L := L
  · exact (NeZero.ne 0 rfl).elim
  rw [pairWork, Chain.work_zero, Nat.add_sub_cancel]
  ring

/-- For all `k` the bound on the number of gates is at most `4 L² + 4 L - 4`. -/
theorem pairWork_le (L k : ℕ) [NeZero L] : pairWork L k + 4 ≤ 4 * L ^ 2 + 4 * L := by
  obtain _ | L := L
  · exact (NeZero.ne 0 rfl).elim
  rw [pairWork, Nat.add_sub_cancel]
  refine (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Chain.work_le _ _)) _) _).trans ?_
  exact le_of_eq (by ring)

end LGT.QuantumDouble.TreeRegisters.Dyadic

end

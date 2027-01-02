/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Chains

/-!
# The cost of the updates along the lines of the forest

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
Replacing the values along a chain of `n + 1` registers by differences of neighbors takes depth
`Chain.depth n k = n / 2 ^ k + 2 * k` and at most `Chain.work n k = 2 * n - n / 2 ^ k` gates, if
gates may act on positions at distance up to `2 ^ k` (`LGTLean.Net.Routing.Scan`).

Let the forest links of one direction form lines of at most `r - 1` links
(`LGT.QuantumDouble.Forest.Lines`). For `2 ^ k ≤ t` the updates of all these links at their targets
have a circuit of depth `(r - 1) / 2 ^ k + 2 k`. The number of gates is at most the number of these
links for `k = 0`, and at most twice this number otherwise.

## Main definitions

* `LGT.QuantumDouble.Forest.perEdge`: the number of gates per link, `1` or `2`.

## Main results

* `LGT.QuantumDouble.Forest.Lines.cost`.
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

variable {I : Type} {c : Bool} {a : I → ℕ → ZMod L × ZMod L} {m : I → ℕ}

/-- The bound `1` for `k = 0` and `2` for `k ≥ 1` on the number of gates per updated link. -/
def perEdge (k : ℕ) := if k = 0 then 1 else 2

/-- The bound on the number of gates per link is at most `2`. -/
theorem perEdge_le (k : ℕ) : perEdge k ≤ 2 := by
  unfold perEdge
  split <;> decide

/-- The sum of the bounds `Chain.work (m i) k` over all lines is at most `perEdge k` times the
number of forest links of the direction `c`. -/
theorem Lines.work [Fintype I] (h : Lines r c a m) (k : ℕ) :
    (∑ i, Chain.work (m i) k) ≤ perEdge k * (dirs (forest L r) c).card := by
  rw [← h.size, mul_sum]
  by_cases hk : k = 0
  · simp [hk, perEdge]
  exact sum_le_sum fun i _ ↦ by simpa [perEdge, hk] using Chain.work_le (m i) k

variable [Fintype G] [DecidableEq G]

/-- Let the forest links of the direction `c` form the lines `a`, and let `2 ^ k ≤ t`. Their
updates at the targets are realized in depth `Chain.depth (r - 1) k` with at most
`perEdge k` gates per link, on pairs of links at distance at most `t`. -/
theorem Lines.cost [Finite I] (h : Lines r c a m) (ht : 2 ^ k ≤ t)
    (hΓ : HasBlocks Γ (Pair (near t))) :
    Costed Γ (Chain.depth (r - 1) k) (perEdge k * (dirs (forest L r) c).card)
      (write (push (G := G) r true) (dirs (forest L r) c)) := by
  let := Fintype.ofFinite I
  refine Costed.mono ((h.place ht).refine_cost h.length hΓ (wrapDiff G) (boundary r a)
    ?_ ?_) le_rfl (h.work k)
  · intro x i j hj
    obtain ⟨he, hd⟩ := h.step i j hj
    unfold wire
    rw [write, ite_eq_left he, push, ite_eq_left rfl, hd, h.input x i j hj.le]
    rfl
  intro x e he
  apply ite_eq_right
  intro hm
  obtain ⟨i, j, hj, hh⟩ := h.onto _ hm
  exact he i j hj hh.symm

end LGT.QuantumDouble.Forest

end

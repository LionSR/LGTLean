/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.PairEncoder
import LGTLean.Net.Routing.OneSymbol

/-!
# Preparation of ground states without additional memory

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

Every ground state is the image of a product vector under a unitary circuit on the link registers,
each with the basis `G`, whose gates act on pairs of links with starting points at distance at most
`2`, of depth at most `3 L + 2` and with at most `3 L² + 2 L` gates.

`CanReach W b F post w` (`ManyBody.Routing.CanReach`) says that an adaptive circuit of two-site
gates at arbitrary distance, with one site per link and intermediate registers of dimension at most
`|G| ^ b`, turns a mixture of product states into a state of weight at least `F` in `W`, and that
its work, the number of gates on two different sites, is at most `w`. For `post = true` one may
condition on outcomes of positive total probability. For every subspace `W ≠ 0` of the ground space,
`F ≤ 1` and `b ≥ 1`, the circuit above gives `CanReach W b F post (3 L² + 2 L)`.

## Main results

* `LGT.QuantumDouble.physical_encoder`: the unitary circuit.
* `LGT.QuantumDouble.physical_preparable`: the consequence for `CanReach`.
* `LGT.QuantumDouble.physical_budget`: a numerical inequality for `b < 5`.
-/

open Finset LGT.GroupElement LGT.QuantumDouble.TreeRegisters ManyBody.Routing ManyBody.Crossing
open Matrix QuantumCircuit ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.QuantumDouble

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)

variable [Fintype G] [DecidableEq G]
  {W : Submodule ℂ (EuclideanSpace ℂ (((ZMod L × ZMod L) × Bool) → G))}
  {b w k : ℕ} {F : ℝ} {post : Bool}

open LGT.QuantumDouble.TreeRegisters.Dyadic

/-- Every ground state is the image of a product vector under a unitary circuit with gates on
pairs of links at distance at most `2`, of depth at most `3 L + 2` and with at most
`3 L² + 2 L` gates. -/
theorem physical_encoder {v : 𝓚} (h : v ∈ 𝓦) :
    ∃ c : UnitaryCircuit (couplings (near (L := L) 2)) 𝕏, c.depth ≤ 3 * L + 2 ∧
      c.gateCount ≤ 3 * L ^ 2 + 2 * L ∧
      ∃ p : ℰ → G → ℂ, v.ofLp = c.op *ᵥ fun x ↦ ∏ i, p i (x i) := by
  rw [← pairDepth_local, ← pairWork_local]
  exact pair_prepare (hasCouplings _) le_rfl (by decide) h

/-- Let `W ≠ 0` be a subspace of the ground space, `b ≥ 1` and `F ≤ 1`. Then the weight `F` in
`W` is reached with at most `3 L² + 2 L` gates on two registers that hold `b` group
elements, with or without conditioning on outcomes. -/
theorem physical_preparable (hW : W ≤ 𝓦) (hne : W ≠ ⊥) (hb : 0 < b) (hF : F ≤ 1) :
    CanReach W b F post (3 * L ^ 2 + 2 * L) := by
  obtain ⟨x, hx, hn⟩ := W.exists_mem_ne_zero_of_ne_bot hne
  have hv := W.smul_mem (‖x‖ : ℂ)⁻¹ hx
  obtain ⟨c, _, hc, p, hp⟩ := pair_prepare (k := 0)
    (hasPairs _) (t := 2) le_rfl (by decide) (hW hv)
  rw [← pairWork_local]
  exact .of_unitary hb hF hc hv (by simp [norm_smul, hn]) hp

omit [NeZero L] in
/-- For `b < 5` and `80 b ≤ L` the number `w = 3 L² + 2 L` satisfies
`b ^ 2 (w + 1 - 2 L²) ≤ 41 * 2 L²`. -/
theorem physical_budget (hb : b < 5) (hL : 80 * b ≤ L) :
    b ^ 2 * (3 * L ^ 2 + 2 * L + 1 - 2 * L ^ 2) ≤ 41 * (2 * L ^ 2) := by
  by_cases hz : b = 0
  · simp [hz]
  have ht := Nat.pow_le_pow_left (show b ≤ 4 by omega) 2
  have hl : L ≤ L ^ 2 := Nat.le_self_pow (by decide) _
  refine (Nat.mul_le_mul_right _ ht).trans ?_
  omega

end LGT.QuantumDouble

end

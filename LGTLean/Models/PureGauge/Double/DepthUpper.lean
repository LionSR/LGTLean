/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.PairEncoder

/-!
# Preparation of ground states in logarithmic depth

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

Every ground state is the image of a product vector under a unitary circuit on the link registers
whose gates act on pairs of links with starting points at distance at most `t`, `t ≥ 2`, with

    depth ≤ 6 (⌊log₂ min(L, t)⌋ + ⌊(L - 1) / t⌋ + 1) + 2,    gates ≤ 4 L² + 4 L - 3.

If gates on arbitrary pairs are allowed, the depth is at most `6 ⌊log₂ L⌋ + 8`. This is
`LGT.QuantumDouble.pair_prepare` with `2 ^ k` the largest power of two that is at most `min(L, t)`.

## Main definitions

* `LGT.QuantumDouble.depthScale`: the number `⌊log₂ min(L, t)⌋ + ⌊(L - 1) / t⌋ + 1`.

## Main results

* `LGT.QuantumDouble.fast_prepare`: gates of range `t`.
* `LGT.QuantumDouble.log_prepare`: gates of arbitrary range.
-/

open Finset LGT.GroupElement LGT.QuantumDouble.TreeRegisters ManyBody.Routing ManyBody.Reversible
open Matrix QuantumCircuit ManyBody LGT.AbelianDuality ManyBody.SpectralFlow.Regional
open LGT.QuantumDouble.TreeRegisters.Seam LGT.QuantumDouble.TreeRegisters.Dyadic
open QuantumCircuit.UnitaryCircuit

noncomputable section

namespace LGT.QuantumDouble

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)
variable [Fintype G] [DecidableEq G] {k t : ℕ}
  {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

/-- The number `⌊log₂ min(L, t)⌋ + ⌊(L - 1) / t⌋ + 1`, which up to constant factors is the depth
needed on the torus of side `L` with two-site gates of range `t`. -/
def depthScale (L t : ℕ) := Nat.log 2 (min L t) + (L - 1) / t + 1

/-- The largest power of two that is at most `min(L, t)` is at most `t`, for `t > 0`. -/
theorem stride (L : ℕ) [NeZero L] (ht : 0 < t) :
    2 ^ Nat.log 2 (min L t) ≤ t :=
  (Nat.pow_log_le_self _ (lt_min (NeZero.pos L) ht).ne').trans (min_le_right _ _)

/-- With `2 ^ k` the largest power of two that is at most `min(L, t)`, the depth
`pairDepth L k + 1` is at most `6 * depthScale L t + 2`. -/
theorem rounded_depth (L : ℕ) [NeZero L] (ht : 0 < t) :
    pairDepth L (Nat.log 2 (min L t)) + 1 ≤ 6 * depthScale L t + 2 := by
  have hp := NeZero.pos L
  let a := (L - 1) / t + 1
  have ha : L - 1 < t * a := by
    have := Nat.mod_lt (L - 1) ht
    have := Nat.div_add_mod (L - 1) t
    rw [show t * a = t * ((L - 1) / t) + t from Nat.mul_succ _ _]
    omega
  have hb : L - 1 < L * a := (Nat.sub_lt hp one_pos).trans_le
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hm : L - 1 < min L t * a := by
    rcases le_total L t with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have hx := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (min L t)
  rw [pow_succ] at hx
  have hs : (L - 1) / 2 ^ Nat.log 2 (min L t) < 2 * a := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    rw [mul_comm (2 * a), ← mul_assoc]
    exact hm.trans_le (Nat.mul_le_mul_right _ hx.le)
  unfold pairDepth Chain.depth depthScale
  unfold a at hs
  omega

/-- For `t ≥ 2` every ground state is the image of a product vector under a unitary circuit with
gates on pairs of links at distance at most `t`, of depth at most `6 * depthScale L t + 2`
and with at most `4 L² + 4 L - 3` gates. -/
theorem fast_prepare (hΓ : HasBlocks Γ (Pair (near t))) (ht : 2 ≤ t)
    {v : 𝓚} (hv : v ∈ 𝓦) :
    ∃ c : UnitaryCircuit Γ 𝕏, c.depth ≤ 6 * depthScale L t + 2 ∧
      c.gateCount + 3 ≤ 4 * L ^ 2 + 4 * L ∧
      ∃ p : ℰ → G → ℂ, v.ofLp = c.op *ᵥ fun x ↦ ∏ i, p i (x i) := by
  obtain ⟨c, hd, hg, he⟩ := pair_prepare hΓ ht (stride L (by omega)) hv
  have := pairWork_le L (Nat.log 2 (min L t))
  exact ⟨c, hd.trans (rounded_depth L (by omega)), by omega, he⟩

/-- **Preparation in logarithmic depth with a linear number of gates.** Every ground state of the
quantum double of a finite group on the torus is the image of a product vector under a unitary
circuit with gates on arbitrary pairs of links, of depth at most `6 ⌊log₂ L⌋ + 8` and with at most
`4 L² + 4 L - 3` gates. -/
theorem log_prepare {v : 𝓚} (hv : v ∈ 𝓦) :
    ∃ c : UnitaryCircuit (pairs ℰ) 𝕏, c.depth ≤ 6 * Nat.log 2 L + 8 ∧
      c.gateCount + 3 ≤ 4 * L ^ 2 + 4 * L ∧
      ∃ p : ℰ → G → ℂ, v.ofLp = c.op *ᵥ fun x ↦ ∏ i, p i (x i) := by
  obtain ⟨c, hd, h⟩ := fast_prepare (t := max L 2) (hasPairs _) (le_max_right ..) hv
  have hp := NeZero.pos L
  rw [depthScale, min_eq_left (le_max_left ..), Nat.div_eq_of_lt (by omega)] at hd
  exact ⟨c, by omega, h⟩

end LGT.QuantumDouble

end

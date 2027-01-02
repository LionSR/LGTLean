/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Cancel
import LGTLean.Models.PureGauge.Double.Cross.Shorten
import LGTLean.Models.PureGauge.Double.Cross.Corner
import LGTLean.Models.PureGauge.Double.DepthUpper

/-!
# A circuit that reads the windings on a cross

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. Fix a vertex `r`. The cross `region r` consists of the `4 L - 2` links that start
in the column or in the row of `r`. At the vertex `axis r b j`, which is `j` steps below `r` for
`b = true` and `j` steps to the left of `r` for `b = false`, start the longitudinal link
`line r b j` in the direction of the axis and the transverse link `bar r b j`. The transverse links
are called marked; both links at `r` are among them (`LGTLean.Models.PureGauge.Double.Cross.Axes`).
Let `u` be a gauge transformation with `u r = 1` and `i : Bool → G`. The configuration `field r u i`
is the gauge transform by `u` of the one with the value `i b` on the marked links of the direction
`b` and `1` on all others. The elements `i false` and `i true` are called the windings.

For a finite group `G` there is a unitary operator, a permutation of the basis vectors supported on
the cross, that maps `field r u i` to a configuration `visible r u i`, which has the windings
`i false`, `i true` on the two links at `r` and depends only on `u` on all other links
(`Extracts r U`). This holds for all `i`, commuting or not, and all `u` with `u r = 1`.

The operator is realized by a circuit with gates on pairs of links of the cross at distance at most
`t`, for every `t ≥ 1`, without additional registers. It consists of two computations along chains
(`recover`, `shorten`) and two single layers (`strip`, `finish`). It has at most `10 L - 8` gates
and depth at most `4 (⌊log₂ min(L, t)⌋ + ⌊(L - 1) / t⌋ + 1)`, and for `t = 1` at most `6 L - 4`
gates and depth at most `2 L`.

## Main definitions

* `LGT.QuantumDouble.Cross.Extracts`.

## Main results

* `LGT.QuantumDouble.Cross.program`: the circuit with a parameter `k`, `2 ^ k ≤ t`, for the
  computations along chains.
* `LGT.QuantumDouble.Cross.exists_circuit`: the bounds stated above.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic

noncomputable section

namespace LGT.QuantumDouble.Cross

variable {L t k : ℕ} [NeZero L] {G : Type} [Group G] {r : ZMod L × ZMod L}
  {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝕐" => (ℰ → G)

variable [Fintype G] [DecidableEq G]

/-- The matrix `U` is unitary, is supported on the cross at `r`, and permutes the basis vectors such
that `field r u i` goes to `visible r u i` for all windings `i` and all `u` with `u r = 1`. -/
structure Extracts (r : 𝒱) (U : Matrix 𝕐 𝕐 ℂ) : Prop where
  /-- The matrix is unitary. -/
  unitary : U ∈ unitaryGroup _ ℂ
  /-- The matrix acts only on the links of the cross at `r`. -/
  support : U ∈ supportedOperators 𝕏 (region r)
  /-- The matrix maps basis vectors to basis vectors, and `field r u i` to `visible r u i` if
  `u r = 1`. -/
  action : ∃ F, Implements U F ∧
    ∀ (u : 𝒱 → G), u r = 1 → ∀ i, F (field r u i) = visible r u i

variable (G) in
/-- For `2 ^ k ≤ t` and gates on pairs of links of the cross at distance at most `t`, there is a
unitary circuit with the property `Extracts r` of depth at most `2 * Chain.depth (L - 1) k + 2` and
with at most `4 * Chain.work (L - 1) k + 2 L` gates, where `Chain.depth n k = n / 2 ^ k + 2 k` and
`Chain.work n k = 2 n - n / 2 ^ k` with quotients of natural numbers. -/
theorem program (hΓ : HasBlocks Γ (Pair (allowed r t))) (ht : 2 ^ k ≤ t) :
    ∃ c : QuantumCircuit.UnitaryCircuit Γ 𝕏, c.depth ≤ 2 * Chain.depth (L - 1) k + 2 ∧
      c.gateCount ≤ 4 * Chain.work (L - 1) k + 2 * L ∧ Extracts r c.op := by
  obtain ⟨A, ca, ha⟩ := recover G hΓ ht
  obtain ⟨B, cb, hb⟩ := strip G hΓ
  obtain ⟨C, cc, hc⟩ := shorten G hΓ ht
  obtain ⟨D, cd, hd⟩ := finish G hΓ ((pow_pos (by decide) k).trans_le ht)
  obtain ⟨c, h1, h2, h3, h4⟩ := ca.then_do (cb.then_do (cc.then_do cd))
  have := NeZero.pos L
  refine ⟨c, by omega, by omega, c.op_mem_unitaryGroup, h3, _, h4, fun u hu i ↦ ?_⟩
  simp only [Function.comp_apply, ha u hu, hb u hu, hc, hd u hu]

variable (G) in
/-- **Reading the windings on the `4 L - 2` links of a cross.** For every vertex `r` and `t ≥ 1`
there is a unitary circuit with the property `Extracts r` and gates on pairs of links of the
cross at distance at most `t`, of depth at most `4 * depthScale L t` and with at most
`10 L - 8` gates. For `t = 1` it has depth at most `2 L` and at most `6 L - 4` gates. -/
theorem exists_circuit (r : 𝒱) (ht : 0 < t) :
    ∃ c : QuantumCircuit.UnitaryCircuit (couplings (allowed r t)) 𝕏,
      c.depth ≤ 4 * depthScale L t ∧ c.gateCount + 8 ≤ 10 * L ∧
      (t = 1 → c.depth ≤ 2 * L ∧ c.gateCount + 4 ≤ 6 * L) ∧ Extracts r c.op := by
  obtain ⟨c, hd, hw, he⟩ := program G (hasCouplings _) (r := r) (stride L ht)
  have h := rounded_depth L ht
  unfold pairDepth at h
  have := Chain.work_le (L - 1) (Nat.log 2 (min L t))
  have hl := NeZero.pos L
  refine ⟨c, by omega, by omega, ?_, he⟩
  rintro rfl
  rw [min_eq_right (by omega), Nat.log_one_right, Chain.depth_zero] at hd
  rw [min_eq_right (by omega), Nat.log_one_right, Chain.work_zero] at hw
  omega

variable (G) in
/-- For every vertex `r` and every finite group there is a matrix with the property `Extracts r`. -/
theorem exists_extract (r : 𝒱) : ∃ U : Matrix 𝕐 𝕐 ℂ, Extracts r U := by
  obtain ⟨c, _, _, _, hc⟩ := exists_circuit G r (by decide : 0 < 1)
  exact ⟨_, hc⟩

end LGT.QuantumDouble.Cross

end

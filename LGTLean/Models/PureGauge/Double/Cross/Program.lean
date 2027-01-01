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
# A linear-work binary readout on a movable cross

Two parallel scans and two layers of pairs suffice. Each input field
with a rooted gauge is sent to the same residual data for every
choice of winding labels, including noncommuting labels.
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

/-- Permutation and support contract, independent of gate geometry. -/
structure Extracts (r : 𝒱) (U : Matrix 𝕐 𝕐 ℂ) : Prop where
  unitary : U ∈ unitaryGroup _ ℂ
  support : U ∈ supportedOperators 𝕏 (region r)
  action : ∃ F, Implements U F ∧
    ∀ (u : 𝒱 → G), u r = 1 → ∀ i, F (field r u i) = visible r u i

variable (G) in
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
/-- **Exact readout on `4L−2` links, using at most `10L−8` pair
gates and no extra wires.** At range one the work is at most `6L−4`
and depth at most `2L`. With long-range interactions the depth
is logarithmic. -/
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
theorem exists_extract (r : 𝒱) : ∃ U : Matrix 𝕐 𝕐 ℂ, Extracts r U := by
  obtain ⟨c, _, _, _, hc⟩ := exists_circuit G r (by decide : 0 < 1)
  exact ⟨_, hc⟩

end LGT.QuantumDouble.Cross

end

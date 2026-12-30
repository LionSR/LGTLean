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
# Pair-gate implementation of the full tree decoder

The interaction diameter is bounded by `max 2 (2^k)`. The same
permutation of the entire configuration basis is implemented at
every stride, including on configurations with curvature.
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
theorem wrap_active (b : Bool) {j : ℕ} (hj : j < L - 1) :
    normal (wrap (L := L) b (j + 1)) + 1 = 0 ∧ along (wrap (L := L) b (j + 1)) + 1 ≠ 0 := by
  rw [(wrap_spec _ _).2.1, (wrap_spec _ _).2.2, neg_ne_zero, Nat.cast_add_one]
  exact ⟨rfl, cast_ne hj⟩

variable [Fintype G] [DecidableEq G]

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

def pairDepth (L k : ℕ) := 4 + 3 * Chain.depth (L - 1) k

def pairWork (L k : ℕ) := 2 * (L ^ 2 + 1) + (L + 3) * Chain.work (L - 1) k

/-- Decode by reversing the two endpoint passes and tree differences,
then taking differences on the two seams. -/
theorem decode_cost (hΓ : HasBlocks Γ (Pair (near t))) (h2 : 2 ≤ t) (ht : 2 ^ k ≤ t) :
    Costed Γ (pairDepth L k) (pairWork L k) (decode (L := L) (G := G)) := by
  have hc := unpack_cost (G := G) hΓ h2 (tree_cost hΓ ht)
  refine ((hc.reverse (H := pack) pack_unpack).then_do (seams hΓ ht)).mono ?_ ?_
  · unfold pairDepth
    omega
  exact le_of_eq (by unfold pairWork; ring)

theorem pairDepth_local (L : ℕ) [NeZero L] : pairDepth L 0 + 1 = 3 * L + 2 := by
  have := NeZero.pos L
  rw [pairDepth, Chain.depth_zero]
  omega

theorem pairWork_local (L : ℕ) [NeZero L] : pairWork L 0 + 1 = 3 * L ^ 2 + 2 * L := by
  obtain _ | L := L
  · exact (NeZero.ne 0 rfl).elim
  rw [pairWork, Chain.work_zero, Nat.add_sub_cancel]
  ring

theorem pairWork_le (L k : ℕ) [NeZero L] : pairWork L k + 4 ≤ 4 * L ^ 2 + 4 * L := by
  obtain _ | L := L
  · exact (NeZero.ne 0 rfl).elim
  rw [pairWork, Nat.add_sub_cancel]
  refine (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Chain.work_le _ _)) _) _).trans ?_
  exact le_of_eq (by ring)

end LGT.QuantumDouble.TreeRegisters.Dyadic

end

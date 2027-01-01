/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Scan
import LGTLean.Models.PureGauge.Double.Forest.Placement
import LGTLean.Models.PureGauge.Double.DepthUpper

/-!
# Depth and work of a reversible finite-range gauge forest

The gates act on pairs of the physical link registers. No divisibility
of the circumference by the tile width or the stride is needed.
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

/-- Any number of halvings, down to no halving for nearest neighbors. -/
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

/-- In particular, distance one suffices. -/
theorem nearest (hr : 0 < r) (hΓ : HasBlocks Γ (Pair (near 1))) :
    Costed Γ (2 * r + 2) (3 * L ^ 2 + chunks L r ^ 2) (encode (G := G) r) := by
  refine (pairs hr (k := 0) le_rfl hΓ).mono ?_ ?_
  · rw [Chain.depth_zero]
    omega
  have := forest_card L r
  rw [← roots_card hr]
  simp only [perEdge, ↓reduceIte, one_mul]
  omega

/-- Depth depends on the patch side, independently of the lattice size.
The inverse has the same costs. -/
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

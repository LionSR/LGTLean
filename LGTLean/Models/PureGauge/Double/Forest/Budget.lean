/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Blocks
import LGTLean.Models.PureGauge.Double.Forest.Pairs
import LGTLean.Net.Visibility.Blocks
import LGTLean.Net.Visibility.Attains

/-!
# Uniform range and depth budgets for the forest

For range one use a physical pair schedule. For larger ranges use
the two sweeps by endpoint. The number of gates is always at most
four times the number of small tiles.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic
open QuantumCircuit QuantumCircuit.UnitaryCircuit ManyBody.Visibility

noncomputable section

namespace LGT.QuantumDouble.Forest

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}
variable [Fintype G] [DecidableEq G] {d : ℕ}

/-- Small-tile width. -/
def cellSide (t : ℕ) := max 1 (t / 2)

/-- A root separation that fits inside the budget, including odd
circumferences, odd ranges, and depths as small as two. -/
def spacing (t d : ℕ) :=
  if t = 1 then max 1 (d / 2 - 1) else cellSide t * (d / 2)

/-- Gate budget for a fixed range, independent of depth. -/
def budget (L t : ℕ) := if t = 1 then 4 * L ^ 2 else 2 * chunks L (cellSide t) ^ 2

omit [NeZero L] in
theorem side_pos (t : ℕ) : 0 < cellSide t := by unfold cellSide; omega

omit [NeZero L] in
theorem spacing_pos (t : ℕ) (hd : 2 ≤ d) : 0 < spacing t d := by
  unfold spacing
  split
  · omega
  exact Nat.mul_pos (side_pos _) (by omega)

omit [NeZero L] in
theorem spacing_scale (ht : 0 < t) (hd : 2 ≤ d) : t * d ≤ 9 * spacing t d := by
  unfold spacing
  split
  next h => subst t; omega
  have h₁ : t ≤ 3 * cellSide t := by unfold cellSide; omega
  have h₂ : d ≤ 3 * (d / 2) := by omega
  exact (Nat.mul_le_mul h₁ h₂).trans_eq (by ring)

theorem forest_empty : forest L 1 = ∅ := by
  have hh := forest_card L 1
  have := NeZero.pos L
  rw [roots_card (by decide : 0 < 1), chunks, Nat.div_one, Nat.sub_add_cancel this] at hh
  exact card_eq_zero.1 (by omega)

omit [Fintype G] [DecidableEq G] in
theorem singleton_tiles : encode (L := L) (G := G) 1 = id := by
  funext x
  have he : residual 1 x = x := by simp [funext_iff, residual, forest_empty]
  have hk : key 1 x = 1 := by
    funext v
    have hv : v ∈ roots L 1 := by
      by_contra hn
      have hm := reg_mem.2 hn
      rw [forest_empty] at hm
      exact notMem_empty _ hm
    exact ite_eq_left hv
  rw [encode, he, hk, gaugeAct_one, id_eq]

/-- **Construction within the requested depth.** -/
theorem within (ht : 0 < t) (hd : 2 ≤ d) (hΓ : HasBlocks Γ (Small (linkGeometry L) t)) :
    Costed Γ d (budget L t) (encode (G := G) (spacing t d)) := by
  by_cases he : t = 1
  · subst t
    by_cases h : 4 ≤ d
    · have hc := nearest (G := G) (r := spacing 1 d) (spacing_pos 1 hd)
        (pairs_of_blocks hΓ (fun _ _ h ↦ h))
      refine hc.mono (by simp only [spacing, ↓reduceIte]; omega) ?_
      have hh := forest_card L (spacing 1 d)
      rw [roots_card (spacing_pos 1 hd)] at hh
      simp only [budget, ↓reduceIte]
      omega
    rw [show spacing 1 d = 1 by simp only [spacing, ↓reduceIte]; omega, singleton_tiles]
    exact Costed.id.mono (Nat.zero_le _) (Nat.zero_le _)
  rw [budget, ite_eq_right he, spacing, ite_eq_right he]
  exact (batched (side_pos t) (b := d / 2) (by omega)
    (by unfold cellSide; omega) hΓ).mono (by omega) le_rfl

end LGT.QuantumDouble.Forest

end

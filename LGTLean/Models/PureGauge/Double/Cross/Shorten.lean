/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.RecoverGauge

/-!
# Removing common left factors in parallel

The transformation `(x,y) ↦ (x,x⁻¹y)` cancels a common left
multiplier in one ordered operation. This eliminates both windings
from every transverse link except the two corner registers.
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

def leftDiff (G : Type) [Group G] : Chain.Difference G where
  sub x y := x⁻¹ * y
  cut x y := x⁻¹ * y
  sub_inj _ := fun _ _ h ↦ mul_left_cancel h
  cut_inj _ := fun _ _ h ↦ mul_left_cancel h
  cancel x y z := by simp [mul_assoc]

theorem reduced_idle (u : 𝒱 → G) (i : Bool → G) {e : ℰ}
    (h : ¬(marked r e ∧ e.1 ≠ r)) : reduced r u i e = shortened r u i e := by
  by_cases he : e.1 = r
  · have hm : marked r e := by simp [marked, he]
    rw [reduced, ite_eq_left hm, shortened, ite_eq_left he]
  have hm : ¬marked r e := fun h' ↦ h ⟨h', he⟩
  rw [reduced, ite_eq_right hm, shortened, ite_eq_right he, residue, ite_eq_right hm,
    lifted_unmarked hm]

variable [Fintype G] [DecidableEq G]

variable (G) in
theorem shorten (hΓ : HasBlocks Γ (Pair (allowed r t))) (ht : 2 ^ k ≤ t) :
    ∃ F : 𝕐 → 𝕐, Localized Γ (region r) (Chain.depth (L - 1) k)
      (2 * Chain.work (L - 1) k) F ∧
      ∀ (u : 𝒱 → G) i, F (reduced r u i) = shortened r u i := by
  obtain ⟨F, hc, he⟩ := (bar_allowed r ht).localized hΓ (leftDiff G) (fun _ ↦ id)
    (fun _ _ _ ↦ bar_mem ..)
  rw [Fintype.card_bool] at hc
  refine ⟨F, hc, fun u i ↦ ?_⟩
  funext e
  by_cases hx : marked r e ∧ e.1 ≠ r
  · obtain ⟨b, j, hj, rfl⟩ := bar_other hx.1 hx.2
    rw [he.set _ b j (mem_range.2 hj), shortened, ite_eq_right hx.2,
      residue, ite_eq_left hx.1, bar_step]
    have hb (j : ℕ) : (bar r b j).2 = !b := rfl
    simp [reduced, bar_marked, Chain.Difference.edge, leftDiff, Chain.operand, mul_assoc, hb]
  rw [he.keep, reduced_idle _ _ hx]
  intro b j hj eq
  subst e
  exact hx ⟨bar_marked .., axis_ne r b (mem_range.1 hj)⟩

end LGT.QuantumDouble.Cross

end

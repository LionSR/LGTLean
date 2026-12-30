/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Axes

/-!
# Addresses on the two crossing cycles

The two last longitudinal slots hold the gauges needed to remove the
corner factors. These slots are next to the corner on the torus.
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

theorem card_region (r : 𝒱) : (region r).card + 2 = 4 * L := by
  have hc : (region r)ᶜ = (univ.erase r.1 ×ˢ univ.erase r.2) ×ˢ univ := by
    ext e
    simp [mem_region]
  have he := card_compl_add_card (region r)
  rw [hc, card_product, card_product, card_erase_of_mem (mem_univ _),
    card_erase_of_mem (mem_univ _), card_univ, card_univ,
    Fintype.card_bool, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool] at he
  have hl : 1 ≤ L := NeZero.pos L
  have hh := Nat.sub_add_cancel hl
  have ht : (L - 1) * (L - 1) * 2 + 4 * L = L * L * 2 + 2 := by
    generalize L - 1 = n at hh ⊢
    rw [← hh]
    ring
  omega

theorem bar_cover {e : ℰ} (h : marked r e) :
    ∃ b j, j ≤ L - 1 ∧ e = bar r b j := by
  rcases e with ⟨⟨x, y⟩, b⟩
  have ha (u : ZMod L) : u.val ≤ L - 1 := by have := u.val_lt; omega
  cases b
  · change x = r.1 at h
    exact ⟨true, _, ha (r.2 - y), by simp [bar, axis, h]⟩
  · change y = r.2 at h
    exact ⟨false, _, ha (r.1 - x), by simp [bar, axis, h]⟩

theorem bar_other {e : ℰ} (h : marked r e) (he : e.1 ≠ r) :
    ∃ b j, j < L - 1 ∧ e = bar r b (j + 1) := by
  obtain ⟨b, j, hj, rfl⟩ := bar_cover h
  cases j with
  | zero => exact (he (axis_zero r b)).elim
  | succ j => exact ⟨_, _, hj, rfl⟩

omit [NeZero L] in
theorem tip_marked (r : 𝒱) (b : Bool) : marked r (r, b) := by simp [marked]

theorem tip_dst (r : 𝒱) (b : Bool) : (squareTorus L).dst (r, b) = axis r b (L - 1) := by
  have ht : ((L - 1 : ℕ) : ZMod L) = -1 := by
    rw [Nat.cast_sub (NeZero.pos L), ZMod.natCast_self, Nat.cast_one, zero_sub]
  cases b <;> simp [axis, ht]

theorem tip_near (r : 𝒱) (b : Bool) (ht : 0 < t) :
    near t (r, b) (line r b (L - 1)) := by
  have hh := unit_step (r, b)
  rw [tip_dst] at hh
  rw [near, (linkGeometry L).symm]
  exact hh.trans ht

omit [NeZero L] in
theorem tip_other (r : 𝒱) (b : Bool) (hL : 1 < L) :
    ¬marked r (line r b (L - 1)) := by
  rw [show L - 1 = L - 2 + 1 by omega]
  exact line_unmarked _ _ (by omega)

end LGT.QuantumDouble.Cross

end

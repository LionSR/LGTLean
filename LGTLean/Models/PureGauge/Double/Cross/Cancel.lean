/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.RecoverGauge

/-!
# Removing the transverse source gauges in a single layer

At each site of the cross away from the corner, the two co-located
links interact. They do not touch a link at any other site.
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

variable (G) in
theorem strip (hΓ : HasBlocks Γ (Pair (allowed r t))) :
    ∃ F : 𝕐 → 𝕐, Localized Γ (region r) 1 (2 * (L - 1)) F ∧
      ∀ (u : 𝒱 → G), u r = 1 → ∀ i, F (lifted r u i) = reduced r u i := by
  let T := (univ : Finset Bool) ×ˢ range (L - 1)
  let s (p : Bool × ℕ) := line r p.1 (p.2 + 1)
  let a (p : Bool × ℕ) := bar r p.1 (p.2 + 1)
  have hj (p) (hp : p ∈ T) : p.2 < L - 1 := mem_range.1 (mem_product.1 hp).2
  have hs : Set.InjOn s T := by
    intro p hp q hq eq
    have he := (line_fit r (by decide : 2 ^ 0 ≤ 1)).inj (hj p hp) (hj q hq) eq
    exact Prod.ext he.1 (Nat.succ.inj he.2)
  have ha : Set.InjOn a T := by
    intro p hp q hq eq
    have he := (bar_fit r (by decide : 2 ^ 0 ≤ 1)).inj (hj p hp) (hj q hq) eq
    exact Prod.ext he.1 (Nat.succ.inj he.2)
  have hd (p) (hp : p ∈ T) (q) (_ : q ∈ T) : s p ≠ a q := by
    intro h
    have h' : marked r (a q) := bar_marked ..
    rw [← h] at h'
    exact line_unmarked r p.1 (hj p hp) h'
  obtain ⟨F, hc, he, hk⟩ := local_stream (S := region r) hΓ T s a
    (fun _ (x y : G) ↦ x⁻¹ * y) hs ha (fun p _ ↦ ⟨bar_mem .., line_mem ..,
      ((linkGeometry L).refl (s p)).trans_le (Nat.zero_le _)⟩) hd
    (fun _ _ _ _ _ h ↦ mul_left_cancel h) (fun _ _ ↦ ⟨line_mem .., bar_mem ..⟩)
  simp only [T, card_product, card_range, card_univ, Fintype.card_bool] at hc
  refine ⟨F, hc, fun u hu i ↦ ?_⟩
  funext e
  by_cases hx : marked r e ∧ e.1 ≠ r
  · obtain ⟨b, j, hj', rfl⟩ := bar_other hx.1 hx.2
    have hh : ¬marked r (line r b (j + 1)) := line_unmarked _ _ hj'
    rw [show bar r b (j + 1) = a (b, j) from rfl, he _ _ (mem_product.2
      ⟨mem_univ _, mem_range.2 hj'⟩)]
    simp only [a, s, reduced, lifted, hx.1, hh, line_mem, ↓reduceIte, not_true_eq_false,
      and_false, not_false_eq_true, and_self, field, gaugeAct, seed]
    rw [mul_assoc]
    exact inv_mul_cancel_left _ _
  rw [hk]
  · rw [reduced]
    split
    · rename_i hm
      have hv := of_not_not fun hn ↦ hx ⟨hm, hn⟩
      rw [lifted, ite_eq_right fun h ↦ h.2 hm, field, gaugeAct, seed, ite_eq_left hm]
      change u e.1 * _ * _ = _
      rw [hv, hu, one_mul]
    rfl
  intro p hp eq
  exact hx (eq.symm ▸ And.intro (bar_marked ..) (axis_ne r p.1 (hj p hp)))

end LGT.QuantumDouble.Cross

end

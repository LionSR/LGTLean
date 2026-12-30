/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.AdaptiveReadout
import LGTLean.Net.Visibility.Dilation.Protocol

/-!
# Counting missed thick crosses

The range contribution adds to the buffer width. The arity
contribution multiplies it. The distinction matters when allowing
nonlocal gates.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open ManyBody.Visibility ManyBody.Visibility.Dilation QuantumCircuit

noncomputable section

namespace LGT.AbelianDuality

variable {L r m d t a : ℕ} [NeZero L] {S : Finset (TorusLink L L)}
  {Γ : QuantumCircuit.Geometry (TorusLink L L)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => TorusLink L L

/-- Coordinates within the chosen margin of the projection of a cone. -/
def shadow (r : ℕ) (S : Finset ℰ) (f : ℰ → ZMod L) :=
  S.biUnion fun e ↦ univ.filter fun z ↦ cycleDist (f e) z < r

theorem shadow_mem (f : ℰ → ZMod L) (z : ZMod L) :
    z ∈ shadow r S f ↔ ∃ e ∈ S, cycleDist (f e) z < r := by simp [shadow]

theorem shadow_card (f : ℰ → ZMod L) :
    (shadow r S f).card ≤ S.card * (2 * r - 1) := by
  refine card_biUnion_le.trans ?_
  simpa only [sum_const, smul_eq_mul] using sum_le_sum (s := S)
    fun e _ ↦ card_cycleDist_lt_le (f e) r

theorem shadow_ball (f : ℰ → ZMod L) (x : ℰ) (hs : ∀ e ∈ S, cycleDist (f x) (f e) ≤ m) :
    (shadow r S f).card ≤ 2 * m + (2 * r - 1) := by
  refine (card_le_card ?_).trans ((card_cycleDist_lt_le (f x) (m + r)).trans (by omega))
  intro z hz
  obtain ⟨e, he, hd⟩ := (shadow_mem f z).1 hz
  exact mem_filter.2 ⟨mem_univ _, (cycleDist_triangle ..).trans_lt (Nat.add_lt_add_of_le_of_lt
    (hs e he) hd)⟩

theorem shadow_missed (h : ∀ f : ℰ → ZMod L, (∀ e, f e = e.1.1) ∨ (∀ e, f e = e.1.2) →
    (shadow r S f).card ≤ m) :
    (L - m) ^ 2 ≤ (missed (fun z ↦ thickCross z r) S).card := by
  have he : missed (fun z ↦ thickCross z r) S =
      (shadow r S (fun e ↦ e.1.1))ᶜ ×ˢ (shadow r S (fun e ↦ e.1.2))ᶜ := by
    ext z
    simp only [missed, mem_filter, mem_univ, true_and, disjoint_left, mem_thickCross,
      clearance, min_lt_iff, mem_product, mem_compl, shadow_mem]
    grind
  rw [he, card_product, card_compl, card_compl, ZMod.card, sq]
  exact Nat.mul_le_mul (Nat.sub_le_sub_left (h _ (.inl fun _ ↦ rfl)) _)
    (Nat.sub_le_sub_left (h _ (.inr fun _ ↦ rfl)) _)

private theorem upper (L m : ℕ) [NeZero L] :
    (L - m) ^ 2 ≤ Fintype.card (ZMod L × ZMod L) := by
  rw [Fintype.card_prod, ZMod.card, ← sq]
  exact Nat.pow_le_pow_left (Nat.sub_le ..) _

theorem fan_cover (h : Fan Γ a) (d r : ℕ) :
    Coverage Γ (fun z ↦ thickCross z r) d ((L - a ^ d * (2 * r - 1)) ^ 2) := by
  refine size_coverage h (upper ..) fun S hS ↦ shadow_missed fun f _ ↦ ?_
  exact (shadow_card _).trans (Nat.mul_le_mul_right _ hS)

theorem range_cover (h : RangeBound Γ (linkGeometry L) t) (d r : ℕ) :
    Coverage Γ (fun z ↦ thickCross z r) d ((L - (2 * (t * d) + (2 * r - 1))) ^ 2) := by
  refine range_coverage h (upper ..) fun x S hS ↦ shadow_missed fun f hf ↦
    shadow_ball f x fun e he ↦ ?_
  have hh : cycleDist x.1.1 e.1.1 + cycleDist x.1.2 e.1.2 ≤ t * d := hS e he
  rcases hf with hh' | hh' <;> rw [hh', hh'] <;> omega

end LGT.AbelianDuality

end

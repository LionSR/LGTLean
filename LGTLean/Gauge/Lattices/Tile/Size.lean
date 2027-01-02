/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Layout
import LGTLean.Gauge.Sweep.Copy

/-!
# Boundary storage is linear in the side length

Count the corners of the perimeter only once. Store just the exported
links, one per transverse coordinate in each direction. Internal
links are determined by the gauges and the two controls.
-/

open Finset LGT.GaugeSweep ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile

variable {L r : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓘" => Axis L r × Axis L r
local notation "ℓ" => tiles L r

def line (i : Axis L r) := univ.filter fun x ↦ index r x = i

open scoped Classical in
def ends (i : Axis L r) := (line i).filter (Side r)

theorem line_card (hr : 0 < r) (i : Axis L r) : (line i).card ≤ r := by
  refine le_trans ?_ (card_range r).le
  refine card_le_card_of_injOn (fun x : ZMod L ↦ x.val % r)
    (fun x _ ↦ mem_range.2 (Nat.mod_lt _ hr)) (fun x hx y hy he ↦ ?_)
  have h1 : x.val / r = i.val := congrArg Fin.val (mem_filter.1 hx).2
  have h2 : y.val / r = i.val := congrArg Fin.val (mem_filter.1 hy).2
  dsimp only at he
  apply ZMod.val_injective L
  exact (Nat.div_add_mod x.val r).symm.trans
    (by rw [h1, he, ← h2, Nat.div_add_mod])

theorem ends_card (i : Axis L r) : (ends i).card ≤ 2 := by
  classical
  have hh : ends i ⊆ {low i, ((stop i - 1 : ℕ) : ZMod L)} := by
    intro x hx
    obtain ⟨h, hs⟩ := mem_filter.1 hx
    rw [Side, (mem_filter.1 h).2] at hs
    rcases hs with h1 | h1
    · exact mem_insert.2 (.inl (by rw [low, ← h1, ZMod.natCast_zmod_val]))
    simp [← h1]
  exact (card_le_card hh).trans ((card_insert_le ..).trans (by simp))

/-- Storage at a pivot. The singleton block uses five slots. -/
def capacity (r : ℕ) := max 5 (6 * r - 2)

theorem bank_card (hr : 0 < r) (i : 𝓘) :
    ((ℓ).bank i).card + 2 * r + 2 ≤ capacity r := by
  classical
  by_cases hr' : r = 1
  · have h : (ℓ).bank i ⊆ line i.1 ×ˢ line i.2 := by
      intro v hv
      obtain ⟨_, hx, hy⟩ := bank.1 hv
      simp [line, hx, hy]
    have hh := card_le_card h
    rw [card_product] at hh
    have := hh.trans (Nat.mul_le_mul (line_card hr i.1) (line_card hr i.2))
    unfold capacity
    subst r
    omega
  have h : (ℓ).bank i ⊆
      (ends i.1 ×ˢ line i.2) ∪ ((line i.1 \ ends i.1) ×ˢ ends i.2) := by
    intro v hv
    obtain ⟨hs, hx, hy⟩ := bank.1 hv
    by_cases hh : Side r v.1
    · simp [ends, line, hh, hx, hy]
    simp [ends, line, hh, hx, hy, hs.resolve_left hh]
  have hh := (card_le_card h).trans (card_union_le ..)
  rw [card_product, card_product] at hh
  have h1 := Nat.mul_le_mul_left (ends i.1).card (line_card hr i.2)
  have h2 := Nat.mul_le_mul_left (line i.1 \ ends i.1).card (ends_card i.2)
  have h3 : ends i.1 ⊆ line i.1 := filter_subset _ _
  have h4 := (card_sdiff_add_card_eq_card h3).trans_le (line_card hr i.1)
  have h5 := Nat.mul_le_mul_right (r - 2) (ends_card i.1)
  rw [Nat.mul_sub, Nat.mul_sub] at h5
  have h6 := Nat.mul_le_mul_left (ends i.1).card (show 2 ≤ r by omega)
  unfold capacity
  omega

theorem exports (hr : 0 < r) (i : 𝓘) : ((ℓ).exports i).card ≤ 2 * r := by
  let tip (j : Axis L r) : ZMod L := (stop j - 1 : ℕ)
  have he (x : ZMod L) (h : index r (x + 1) ≠ index r x) : tip (index r x) = x := by
    simp [tip, ← last_step hr (Or.inr h)]
  have hh : (ℓ).exports i ⊆
      ((line i.2).image fun y ↦ ((tip i.1, y), false)) ∪
      ((line i.1).image fun x ↦ ((x, tip i.2), true)) := by
    rintro ⟨⟨x, y⟩, d⟩ h
    obtain ⟨ha, hd⟩ := mem_filter.1 h
    obtain ⟨_, rfl⟩ := (ℓ).mem_outgoing.1 ha
    cases d
    · have hn : index r (x + 1) ≠ index r x := fun h ↦ hd (Prod.ext h rfl)
      exact mem_union_left _ (mem_image.2 ⟨y, mem_filter.2 ⟨mem_univ _, rfl⟩,
        Prod.ext (Prod.ext (he x hn) rfl) rfl⟩)
    have hn : index r (y + 1) ≠ index r y := fun h ↦ hd (Prod.ext rfl h)
    exact mem_union_right _ (mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, rfl⟩,
      Prod.ext (Prod.ext rfl (he y hn)) rfl⟩)
  refine (card_le_card hh).trans ((card_union_le ..).trans ?_)
  rw [two_mul]
  exact Nat.add_le_add (card_image_le.trans (line_card hr _))
    (card_image_le.trans (line_card hr _))

theorem room (hr : 0 < r) : (ℓ).Room (capacity r) := by
  intro i
  rw [Fintype.card_bool]
  have := exports hr i
  have := bank_card hr i
  omega

end LGT.SquareTorus.Tile

end

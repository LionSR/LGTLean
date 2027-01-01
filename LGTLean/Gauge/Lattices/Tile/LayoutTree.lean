/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Seams
import LGTLean.Gauge.Lattices.Tile.Cover

/-!
# Contacts in both directions between the grid and the torus

Every forward nonwrapping step has a physical anchor. Conversely,
if two blocks share a directed link they are either consecutive
intervals or separated by a periodic seam.
-/

open Finset LGT.GaugeSweep ManyBody.Routing
open LGT.SquareTorus.Tile.Grid

noncomputable section

namespace LGT.SquareTorus.Tile

variable {L r : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓘" => Axis L r × Axis L r
local notation "ℓ" => tiles L r
local notation "𝓂" => (L - 1) / r


variable {x : ZMod L}

/-- A link can only move to the immediately following interval. -/
theorem successor (hr : 0 < r) (hn : x + 1 ≠ 0)
    (hx : index r (x + 1) ≠ index r x) :
    (index r (x + 1)).val = (index r x).val + 1 := by
  have he := LGT.val_add_one_of_ne_zero hn
  have hh : x.val / r ≤ (x + 1).val / r := Nat.div_le_div_right (by omega)
  have ht : (x + 1).val / r < x.val / r + 2 := by
    apply (Nat.div_lt_iff_lt_mul hr).2
    have hb := (Nat.div_lt_iff_lt_mul hr).1 (Nat.lt_succ_self (x.val / r))
    rw [Nat.succ_mul] at hb
    rw [Nat.add_mul, two_mul]
    omega
  have hx' : (x + 1).val / r ≠ x.val / r := fun h ↦ hx (Fin.ext h)
  exact show (x + 1).val / r = x.val / r + 1 by omega

private theorem previous (hr : 0 < r) (i : Axis L r) (hi : 0 < i.val) :
    (index r (low i - 1)).val + 1 = i.val := by
  have hn : i ≠ index r 0 := fun h ↦ hi.ne' ((congrArg Fin.val h).trans index_zero)
  obtain ⟨ha, _, hb⟩ := bridge hr hn
  have hs := successor hr (x := low i - 1) (by rwa [sub_add_cancel])
    (by rw [sub_add_cancel, low_index hr]; exact fun h ↦ hb.ne (congrArg Fin.val h.symm))
  rw [sub_add_cancel, low_index hr] at hs
  exact hs.symm

theorem grid_tree (hr : 0 < r) (hm : 0 < 𝓂) : GridTree (ℓ) := by
  refine ⟨seams hr hm, ?_⟩
  rintro _ (⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩)
  · let i : Axis L r := ⟨x + 1, by omega⟩
    let j : Axis L r := ⟨y, by omega⟩
    have he : (index r (low i - 1)).val = x :=
      Nat.succ.inj (previous hr i (Nat.succ_pos _))
    refine ⟨((low i - 1, low j), false),
      ⟨core.2 (.inr (side_low hr j)), core.2 (.inr (side_low hr j))⟩,
      (at_cell _ _ _ hx.le hy).2 ⟨he, congrArg Fin.val (low_index hr j)⟩, ?_⟩
    change (index r (low i - 1 + 1), index r (low j)) = cell _ _ _
    rw [sub_add_cancel, low_index hr, low_index hr]
    exact (at_cell _ _ _ (by omega) hy).2 ⟨rfl, rfl⟩
  let i : Axis L r := ⟨x, by omega⟩
  let j : Axis L r := ⟨y + 1, by omega⟩
  have he : (index r (low j - 1)).val = y :=
    Nat.succ.inj (previous hr j (Nat.succ_pos _))
  refine ⟨((low i, low j - 1), true),
    ⟨core.2 (.inl (side_low hr i)), core.2 (.inl (side_low hr i))⟩,
    (at_cell _ _ _ hx hy.le).2 ⟨congrArg Fin.val (low_index hr i), he⟩, ?_⟩
  change (index r (low i), index r (low j - 1 + 1)) = cell _ _ _
  rw [sub_add_cancel, low_index hr, low_index hr]
  exact (at_cell _ _ _ hx (by omega)).2 ⟨rfl, rfl⟩


theorem contacts (hr : 0 < r) (hm : 0 < 𝓂) :
    (ℓ).bridges ⊆ early 𝓂 ∪ (grid_tree hr hm).tree.reserved := by
  intro z hz
  obtain ⟨hh, hd⟩ := mem_filter.1 hz
  obtain ⟨⟨⟨x, y⟩, d⟩, _, rfl⟩ := mem_image.1 hh
  apply covered (grid_tree hr hm)
  have hx := (index r x).isLt
  have hy := (index r y).isLt
  cases d
  · change Steps 𝓂 ((index r x, index r y), (index r (x + 1), index r y)) ∨ _
    by_cases h : x + 1 = 0
    · have hu : x = -1 := eq_neg_of_add_eq_zero_left h
      refine .inr (.inl ⟨(index r y).val, by omega, Prod.ext ?_ ?_⟩)
      · exact (at_cell _ _ _ le_rfl (by omega)).2 ⟨hu.symm ▸ index_last, rfl⟩
      exact (at_cell _ _ _ (Nat.zero_le _) (by omega)).2
        ⟨by change (index r (x + 1)).val = 0; rw [h, index_zero], rfl⟩
    have ha := successor hr h (fun he ↦ hd (Prod.ext he.symm rfl))
    have hx' := (index r (x + 1)).isLt
    exact .inl (.inl ⟨(index r x).val, by omega, (index r y).val, by omega,
      Prod.ext ((at_cell _ _ _ (by omega) (by omega)).2 ⟨rfl, rfl⟩)
        ((at_cell _ _ _ (by omega) (by omega)).2 ⟨ha, rfl⟩)⟩)
  change Steps 𝓂 ((index r x, index r y), (index r x, index r (y + 1))) ∨ _
  by_cases h : y + 1 = 0
  · have hu : y = -1 := eq_neg_of_add_eq_zero_left h
    refine .inr (.inr ⟨(index r x).val, by omega, Prod.ext ?_ ?_⟩)
    · exact (at_cell _ _ _ (by omega) le_rfl).2 ⟨rfl, hu.symm ▸ index_last⟩
    exact (at_cell _ _ _ (by omega) (Nat.zero_le _)).2
      ⟨rfl, by change (index r (y + 1)).val = 0; rw [h, index_zero]⟩
  have ha := successor hr h (fun he ↦ hd (Prod.ext rfl he.symm))
  have hy' := (index r (y + 1)).isLt
  exact .inl (.inr ⟨(index r x).val, by omega, (index r y).val, by omega,
    Prod.ext ((at_cell _ _ _ (by omega) (by omega)).2 ⟨rfl, rfl⟩)
      ((at_cell _ _ _ (by omega) (by omega)).2 ⟨rfl, ha⟩)⟩)

end LGT.SquareTorus.Tile

end

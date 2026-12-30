/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Layout
import LGTLean.Gauge.Lattices.Tile.Parent

/-!
# Marks and physical contacts on a torus with partial tiles

The final coordinate in a row belongs to the last interval,
including when that interval has just one coordinate.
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


variable {z : (Axis L r × Axis L r) × (Axis L r × Axis L r)} {d : Bool}

theorem index_last : (index r (-1 : ZMod L)).val = 𝓂 := by
  obtain _ | L := L
  · exact (NeZero.ne 0 rfl).elim
  simp [index, ZMod.val_neg_one]

theorem index_zero : (index r (0 : ZMod L)).val = 0 := by simp [index]

theorem marked (h : (ℓ).Uses z d) :
    if d then z.1.2.val = 𝓂 ∧ z.2.2.val = 0 ∧ z.1.1.val = z.2.1.val
    else z.1.1.val = 𝓂 ∧ z.2.1.val = 0 ∧ z.1.2.val = z.2.2.val := by
  obtain ⟨⟨⟨x, y⟩, b⟩, _, h1, h2, hm⟩ := h
  rw [← h1, ← h2]
  cases b
  · by_cases he : x + 1 = 0
    · have hx : x = -1 := eq_neg_of_add_eq_zero_left he
      have hd : d = false := by simpa [tiles, marker, he] using hm.symm
      subst d x
      change (index r (-1 : ZMod L)).val = 𝓂 ∧
        (index r (-1 + 1 : ZMod L)).val = 0 ∧ _ = _
      rw [neg_add_cancel]
      exact ⟨index_last, index_zero, rfl⟩
    simp [tiles, marker, he] at hm
  by_cases he : y + 1 = 0
  · have hy : y = -1 := eq_neg_of_add_eq_zero_left he
    have hd : d = true := by simpa [tiles, marker, he] using hm.symm
    subst d y
    change (index r (-1 : ZMod L)).val = 𝓂 ∧
      (index r (-1 + 1 : ZMod L)).val = 0 ∧ _ = _
    rw [neg_add_cancel]
    exact ⟨index_last, index_zero, rfl⟩
  simp [tiles, marker, he] at hm

theorem local_plain (h : 0 < 𝓂) (e : ℰ) (he : (ℓ).OnCore e) (hh : (ℓ).src e = (ℓ).dst e) :
    (ℓ).mark e = none := by
  cases hm : (ℓ).mark e with
  | none => rfl
  | some d =>
    have ht := marked (z := ((ℓ).src e, (ℓ).src e)) (d := d) ⟨e, he, rfl, hh.symm, hm⟩
    cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht <;> omega

theorem east_mark (hr : 0 < r) (a : ℕ) (ha : a ≤ 𝓂) : (ℓ).Uses (east 𝓂 a) false := by
  let j : Axis L r := ⟨a, Nat.lt_succ_of_le ha⟩
  refine ⟨((-1, low j), false),
    ⟨core.2 (.inr (side_low hr j)), core.2 (.inr (side_low hr j))⟩,
    ?_, ?_, by simp [tiles, marker]⟩
  · exact (at_cell _ _ _ le_rfl ha).2 ⟨index_last, congrArg Fin.val (low_index hr j)⟩
  refine (at_cell _ _ _ (Nat.zero_le _) ha).2 ⟨?_, congrArg Fin.val (low_index hr j)⟩
  change (index r (-1 + 1 : ZMod L)).val = 0
  rw [neg_add_cancel, index_zero]

theorem north_mark (hr : 0 < r) (a : ℕ) (ha : a ≤ 𝓂) : (ℓ).Uses (north 𝓂 a) true := by
  let i : Axis L r := ⟨a, Nat.lt_succ_of_le ha⟩
  refine ⟨((low i, -1), true),
    ⟨core.2 (.inl (side_low hr i)), core.2 (.inl (side_low hr i))⟩,
    ?_, ?_, by simp [tiles, marker]⟩
  · exact (at_cell _ _ _ ha le_rfl).2 ⟨congrArg Fin.val (low_index hr i), index_last⟩
  refine (at_cell _ _ _ ha (Nat.zero_le _)).2 ⟨congrArg Fin.val (low_index hr i), ?_⟩
  change (index r (-1 + 1 : ZMod L)).val = 0
  rw [neg_add_cancel, index_zero]


theorem seams (hr : 0 < r) (h : 0 < 𝓂) : Seams (ℓ) := by
  refine ⟨h, (at_cell _ _ _ (Nat.zero_le _) (Nat.zero_le _)).2
    ⟨index_zero, index_zero⟩, ?_, ?_, ?_, ?_⟩
  · intro j hj d
    refine ⟨fun he ↦ ?_, fun hd ↦ hd.symm ▸ east_mark hr j hj⟩
    cases d
    · rfl
    have ht := marked he
    simp only [east, cell, ↓reduceIte, min_self, Nat.zero_min] at ht
    omega
  · intro i hi d
    refine ⟨fun he ↦ ?_, fun hd ↦ hd.symm ▸ north_mark hr i hi⟩
    cases d
    · have ht := marked he
      simp only [north, cell, Bool.false_eq_true, ↓reduceIte, min_self, Nat.zero_min] at ht
      omega
    rfl
  · intro i hi j _ d he
    have ht := marked he
    cases d <;> simp only [right, cell, Bool.false_eq_true, ↓reduceIte] at ht <;> omega
  intro i _ j hj d he
  have ht := marked he
  cases d <;> simp only [up, cell, Bool.false_eq_true, ↓reduceIte] at ht <;> omega

end LGT.SquareTorus.Tile

end

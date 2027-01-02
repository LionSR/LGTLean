/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Consumption

/-!
# Counting the non-tree contacts

The only ordinary contacts outside the tree and the perimeter
schedule are a rectangular array of vertical steps.
-/

open Finset LGT.GaugeSweep LGT.GaugeSweep.Layout ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile.Grid

variable {m k : ℕ} {V E : Type}

variable {l : Layout V E (Cell m) Bool} {i : Cell m}

def middle (m : ℕ) :=
  (range (m - 1) ×ˢ range (m - 1)).image fun p ↦ up m (p.1 + 1) p.2

/-- The contacts that do not take part in gauge erasure. -/
def early (m : ℕ) := (spread m ∪ clear m) ∪ middle m

theorem mem_early {z : Cell m × Cell m} (hm : 0 < m) :
    z ∈ early m ↔ (∃ j ≤ m, z = east m j) ∨ (∃ i ≤ m, z = north m i) ∨
      (∃ i < m - 1, z = right m i m) ∨ (∃ j < m, z = up m m j) ∨
      ∃ i j, 0 < i ∧ i < m ∧ j < m - 1 ∧ z = up m i j := by
  simp only [early, spread, clear, middle, mem_union, mem_singleton, mem_image, mem_range,
    mem_product, Prod.exists]
  constructor
  · rintro (((((hz | ⟨i, hi, hz⟩) | hz) | ⟨j, hj, hz⟩) |
        ((⟨j, hj, hz⟩ | hz) | ⟨i, hi, hz⟩)) | ⟨i, j, ⟨hi, hj⟩, hz⟩)
    · exact .inr (.inl ⟨0, Nat.zero_le _, hz⟩)
    · exact .inr (.inr (.inl ⟨i, hi, hz.symm⟩))
    · exact .inl ⟨0, Nat.zero_le _, hz⟩
    · exact .inr (.inr (.inr (.inl ⟨j, hj, hz.symm⟩)))
    · exact .inl ⟨_, by omega, hz.symm⟩
    · exact .inl ⟨m, le_rfl, hz⟩
    · exact .inr (.inl ⟨_, by omega, hz.symm⟩)
    exact .inr (.inr (.inr (.inr ⟨i + 1, j, by omega, by omega, hj, hz.symm⟩)))
  rintro (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ |
    ⟨i, j, hi, hi', hj, rfl⟩)
  · by_cases hz : j = 0
    · exact .inl (.inl (.inl (.inr (by rw [hz]))))
    by_cases ht : j = m
    · exact .inl (.inr (.inl (.inr (by rw [ht]))))
    exact .inl (.inr (.inl (.inl ⟨j - 1, by omega, by rw [Nat.sub_add_cancel (by omega)]⟩)))
  · by_cases hz : i = 0
    · exact .inl (.inl (.inl (.inl (.inl (by rw [hz])))))
    exact .inl (.inr (.inr ⟨i - 1, by omega, by rw [Nat.sub_add_cancel (by omega)]⟩))
  · exact .inl (.inl (.inl (.inl (.inr ⟨_, hi, rfl⟩))))
  · exact .inl (.inl (.inr ⟨_, hj, rfl⟩))
  exact .inr ⟨i - 1, j, ⟨by omega, hj⟩, by rw [Nat.sub_add_cancel hi]⟩

variable [Fintype E]

theorem early_flow (h : Seams l) :
    l.Flow ((m + 1) ^ 2 + 1) (early m) l.atHome emptyPacket := by
  have hm : (middle m).card ≤ (m - 1) ^ 2 := by
    exact card_image_le.trans_eq (by rw [card_product, card_range, sq])
  have ha : ∀ z ∈ middle m, ∀ d, ¬l.Uses z d := by
    intro z hz
    obtain ⟨⟨i, j⟩, ht, rfl⟩ := mem_image.1 hz
    simp only [mem_product, mem_range] at ht
    exact h.across _ (by dsimp; omega) _ (by dsimp; omega)
  refine (((distribute h).trans (consume h)).trans (Flow.bare ha)).mono ?_
  have hh : (m + 1) ^ 2 = (m - 1) ^ 2 + 4 * m := by
    have := h.large
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero this.ne'
    rw [ha, Nat.succ_sub_one, Nat.succ_eq_add_one]
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  omega

end LGT.SquareTorus.Tile.Grid

end

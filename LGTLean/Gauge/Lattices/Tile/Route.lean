/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Consumption

/-!
# A program for the steps outside a spanning tree

The blocks of an `L × L` torus cut into squares form a periodic grid `{0, …, m} × {0, …, m}`, here
`LGT.SquareTorus.Tile.Grid.Cell m`, with the home block `(0, 0)`. Each block has to compute the
values of the links to its right and its upper neighbour. The links from the last column to column
`0` involve a group element `c false`, the links from the last row to row `0` a group element
`c true`. These two winding values are stored in the home block at the start and have to be moved. A
step is an ordered pair of neighbouring blocks: in it the links from the first block to the second
are computed, and winding values stored in the two blocks may be moved, copied, or dropped. A
winding value that the links of the step involve has to be stored in one of the two blocks before
the step, and may be dropped in both; any other one is stored in one of them after the step if and
only if it was before (`LGT.GaugeSweep.Layout.Contact`). The steps are named `right m a b`, from
`(a, b)` to `(a + 1, b)` for `a < m`; `up m a b`, from `(a, b)` to `(a, b + 1)` for `b < m`;
`east m b`, from `(m, b)` to `(0, b)`; and `north m a`, from `(a, m)` to `(a, 0)`.

The hypotheses on the layout are `LGT.SquareTorus.Tile.Grid.Seams`: `m ≥ 1`, the links of the steps
`east` involve `c false` and not `c true`, those of the steps `north` involve `c true` and not
`c false`, and no others involve a winding value.

The `4 m + 1` steps that carry the winding values to the last row and column and remove them there
are followed by the steps `up m a b` with `1 ≤ a ≤ m - 1` and `b ≤ m - 2`, which involve no winding
value. Together these are all steps across the seam, the steps in the last row that end before the
last column, the steps in the last column, and a rectangle of vertical steps. They number
`(2 m + 1) + 2 m + (m - 1)² = (m + 1)² + 1`. The steps that are missing form a spanning tree of the
blocks.

## Main definitions

* `LGT.SquareTorus.Tile.Grid.early` — all steps of this program.

## Main results

* `LGT.SquareTorus.Tile.Grid.mem_early` — the list of the steps.
* `LGT.SquareTorus.Tile.Grid.early_flow` — the program of `(m + 1)² + 1` steps.
-/

open Finset LGT.GaugeSweep LGT.GaugeSweep.Layout ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile.Grid

variable {m k : ℕ} {V E : Type}

variable {l : Layout V E (Cell m) Bool} {i : Cell m}

/-- The steps upwards `up m a b` with `1 ≤ a ≤ m - 1` and `b ≤ m - 2`. -/
def middle (m : ℕ) :=
  (range (m - 1) ×ˢ range (m - 1)).image fun p ↦ up m (p.1 + 1) p.2

/-- The steps before the removal of the boundary gauges: those that carry the winding values, those
that remove them, and the steps of `middle m`. -/
def early (m : ℕ) := (spread m ∪ clear m) ∪ middle m

/-- The steps in `early m`, for `m ≥ 1`: all steps across the seam, the steps to the right in the
last row that end before the last column, the steps upwards in the last column, and the steps
upwards `up m i j` with `0 < i < m` and `j < m - 1`. -/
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

/-- In `(m + 1)² + 1` steps the links of all pairs in `early m` are computed, and the winding
values, stored in the home block at the start, are removed. -/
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

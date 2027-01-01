/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Parent
import LGTLean.Gauge.Lattices.Tile.Route
import Mathlib.Data.Fintype.Prod

/-!
# Partitioning all the directed nearest-neighbor pairs

The unmarked tree and the earlier contacts are disjoint, even
when the two orientations connect the same unordered pair.
-/

open Finset LGT.GaugeSweep LGT.GaugeSweep.Layout ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile.Grid

variable {m k : ℕ} {V E : Type}

variable {l : Layout V E (Cell m) Bool} {i : Cell m}

variable (h : GridTree l) {a c : ℕ}

include h

theorem reserved_right (ha : a < m) (hc : c ≤ m) :
    right m a c ∈ h.tree.reserved ↔ c < m ∨ a + 1 = m := by
  rw [right, Tree.mem_reserved]
  have hn : cell m (a + 1) c ≠ l.home := by
    rw [h.root, ne_eq, at_cell _ _ _ (Nat.zero_le _) (Nat.zero_le _)]
    simp only [cell]
    omega
  rw [and_iff_right hn]
  change parent _ = _ ↔ _
  unfold parent
  simp only [cell, min_eq_left ha.le, min_eq_left hc,
    min_eq_left (show a + 1 ≤ m by omega), Nat.add_sub_cancel]
  split
  · simp
    omega
  simp only [Prod.ext_iff, Fin.ext_iff]
  omega

theorem reserved_up (ha : a ≤ m) (hc : c < m) :
    up m a c ∈ h.tree.reserved ↔ a = 0 ∨ (a < m ∧ c + 1 = m) := by
  rw [up, Tree.mem_reserved]
  have hn : cell m a (c + 1) ≠ l.home := by
    rw [h.root, ne_eq, at_cell _ _ _ (Nat.zero_le _) (Nat.zero_le _)]
    simp only [cell]
    omega
  rw [and_iff_right hn]
  change parent _ = _ ↔ _
  unfold parent
  simp only [cell, min_eq_left hc.le, min_eq_left ha,
    min_eq_left (show c + 1 ≤ m by omega), Nat.add_sub_cancel]
  split
  · simp only [Prod.ext_iff, Fin.ext_iff]
    omega
  simp
  omega

theorem disjoint : Disjoint (early m) h.tree.reserved := by
  refine disjoint_left.2 fun z hz ht ↦ ?_
  have no (d : Bool) : ¬l.Uses z d := by
    rintro ⟨e, he, hs, hd, hm⟩
    obtain ⟨h1, h2⟩ := (h.tree.mem_reserved (i := z.1) (j := z.2)).1 ht
    rw [h.tree.plain _ h1 _ he (hs.trans h2.symm) hd] at hm
    contradiction
  rcases (mem_early h.large).1 hz with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ |
    ⟨j, hj, rfl⟩ | ⟨i, j, hi, hi', hj, rfl⟩
  · exact no false ((h.eastward _ hj _).2 rfl)
  · exact no true ((h.northward _ hi _).2 rfl)
  · have := (reserved_right h (by omega : i < m) le_rfl).1 ht
    omega
  · have := (reserved_up h le_rfl hj).1 ht
    have := h.large
    omega
  have := (reserved_up h hi'.le (by omega : j < m)).1 ht
  omega

theorem covered {z : Cell m × Cell m}
    (hz : Steps m z ∨ (∃ j ≤ m, z = east m j) ∨ ∃ i ≤ m, z = north m i) :
    z ∈ early m ∪ h.tree.reserved := by
  rw [mem_union, mem_early h.large]
  rcases hz with (⟨a, ha, c, hc, rfl⟩ | ⟨a, ha, c, hc, rfl⟩) | h' | h'
  · apply or_iff_not_imp_right.2
    rw [reserved_right h ha hc]
    intro hn
    exact .inr (.inr (.inl ⟨a, by omega, by rw [show c = m by omega]⟩))
  · apply or_iff_not_imp_right.2
    rw [reserved_up h ha hc]
    intro hn
    refine .inr (.inr (.inr ?_))
    by_cases he : a = m
    · exact .inl ⟨c, hc, by rw [he]⟩
    exact .inr ⟨a, c, by omega, by omega, by omega, rfl⟩
  · exact .inl (.inl h')
  exact .inl (.inr (.inl h'))

end LGT.SquareTorus.Tile.Grid

end

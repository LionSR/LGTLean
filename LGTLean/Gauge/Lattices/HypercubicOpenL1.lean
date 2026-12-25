/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicBlocks

/-!
# The distance on the open hypercubic lattice

The number of links between two vertices of the open hypercubic lattice `{0, …, L - 1}^d` is at
least `Σ_i |x_i - y_i|`, which changes by exactly one along a link (`LGT.abs_l1Dist_sub_eq`). A link
lies in at most `2 (d - 1)` squares (`LGT.card_filter_mem_links_hypercubicOpenSquare_le`).

## Main definitions

* `LGT.l1Dist` — the distance `Σ_i |x_i - y_i|`.

## Main results

* `LGT.abs_l1Dist_sub_eq` — the distance changes by one along a link.
* `LGT.card_filter_mem_links_hypercubicOpenSquare_le` — the number of squares at a link.
-/

open Finset

namespace LGT

variable {L d : ℕ}

/-- **The distance `Σ_i |x_i - y_i|`** of two vertices of the hypercubic lattice. -/
def l1Dist (x y : Fin d → Fin L) : ℤ := ∑ i, |(x i : ℤ) - y i|

theorem l1Dist_self (x : Fin d → Fin L) : l1Dist x x = 0 := by simp [l1Dist]

theorem l1Dist_nonneg (x y : Fin d → Fin L) : 0 ≤ l1Dist x y := sum_nonneg fun _ _ ↦ abs_nonneg _

theorem l1Dist_comm (x y : Fin d → Fin L) : l1Dist x y = l1Dist y x :=
  sum_congr rfl fun _ _ ↦ abs_sub_comm _ _

/-- **The distance from a vertex changes by one along a link.** -/
theorem abs_l1Dist_sub_eq (x : Fin d → Fin L) (e : HypercubicOpenLink L d) :
    |l1Dist x ((hypercubicOpen L d).src e) - l1Dist x ((hypercubicOpen L d).dst e)| = 1 := by
  obtain ⟨⟨y, μ⟩, hy⟩ := e
  change |l1Dist x y - l1Dist x (hypercubicOpenStep y μ hy)| = 1
  rw [l1Dist, l1Dist, ← sum_sub_distrib, sum_eq_single μ]
  · rw [hypercubicOpenStep_self]
    push_cast
    rcases le_or_gt ((x μ : ℕ) : ℤ) (y μ) with h | h
    · rw [abs_of_nonpos (by omega : (x μ : ℤ) - y μ ≤ 0),
        abs_of_nonpos (by omega : (x μ : ℤ) - (y μ + 1) ≤ 0)]
      norm_num
    · rw [abs_of_nonneg (by omega : 0 ≤ (x μ : ℤ) - y μ),
        abs_of_nonneg (by omega : 0 ≤ (x μ : ℤ) - (y μ + 1))]
      norm_num
  · intro i _ hi
    rw [hypercubicOpenStep_of_ne _ _ hi, sub_self]
  · exact fun h ↦ absurd (mem_univ μ) h

/-- **Every link lies in at most `2 (d - 1)` squares.** -/
theorem card_filter_mem_links_hypercubicOpenSquare_le (e : HypercubicOpenLink L d) :
    (univ.filter fun p : HypercubicOpenSquare L d ↦ e ∈ (hypercubicOpenSquare p).2.links).card ≤
      2 * (d - 1) := by
  classical
  -- the two orientations of the squares are different plaquettes
  set s := univ.filter fun p : HypercubicOpenSquare L d ↦ e ∈ (hypercubicOpenSquare p).2.links
  have hswap : ∀ p : HypercubicOpenPlaquetteIndex L d,
      e ∈ (hypercubicOpenPlaquette (hypercubicOpenPlaquetteSwap p)).links ↔
        e ∈ (hypercubicOpenPlaquette p).links := fun p ↦ by
    rw [links_hypercubicOpenPlaquette, links_hypercubicOpenPlaquette]
    simp only [mem_insert, mem_singleton]
    change e = p.link₄ ∨ e = p.link₃ ∨ e = p.link₂ ∨ e = p.link₁ ↔ _
    tauto
  have h1 : (s.image fun p ↦ p.1) ∪ (s.image fun p ↦ hypercubicOpenPlaquetteSwap p.1) ⊆
      univ.filter fun p ↦ e ∈ (hypercubicOpenPlaquette p).links := fun p hp ↦ by
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases mem_union.1 hp with h | h <;> obtain ⟨p', hp', rfl⟩ := mem_image.1 h
    · exact (mem_filter.1 hp').2
    · exact (hswap _).2 (mem_filter.1 hp').2
  have h2 : Disjoint (s.image fun p ↦ p.1)
      (s.image fun p ↦ hypercubicOpenPlaquetteSwap p.1) := by
    refine disjoint_left.2 fun p hp hp' ↦ ?_
    obtain ⟨p₁, _, rfl⟩ := mem_image.1 hp
    obtain ⟨p₂, _, h⟩ := mem_image.1 hp'
    have h3 := p₁.2
    rw [← h] at h3
    exact lt_asymm p₂.2 h3
  have h3 := (card_le_card h1).trans (card_filter_mem_links_hypercubicOpenPlaquette_le e)
  have h4 : Function.Injective fun p : HypercubicOpenSquare L d ↦
      hypercubicOpenPlaquetteSwap p.1 :=
    involutive_hypercubicOpenPlaquetteSwap.injective.comp Subtype.val_injective
  rw [card_union_of_disjoint h2, card_image_of_injective _ Subtype.val_injective,
    card_image_of_injective _ h4] at h3
  omega

/-- A square is a closed path with four links. -/
theorem length_hypercubicOpenSquare (p : HypercubicOpenSquare L d) :
    (hypercubicOpenSquare p).2.length = 4 := by
  simp [hypercubicOpenSquare, hypercubicOpenPlaquette, Lattice.Path.length]

end LGT

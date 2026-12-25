/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicBlocks

/-!
# The squares at a link of the open hypercubic lattice

A link of the open hypercubic lattice `{0, …, L - 1}^d` lies in at most `2 (d - 1)` squares
(`LGT.card_filter_mem_links_hypercubicOpenSquare_le`), each a closed path with four links.

## Main results

* `LGT.card_filter_mem_links_hypercubicOpenSquare_le` — the number of squares at a link.
-/

open Finset

namespace LGT

variable {L d : ℕ}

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

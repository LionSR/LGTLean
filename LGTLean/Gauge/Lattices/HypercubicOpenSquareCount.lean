/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicBlocks

/-!
# The number of squares at a link of the open hypercubic lattice

The open hypercubic lattice `LGT.hypercubicOpen L d` has the vertices `{0, …, L - 1}^d` and the
links `(x, μ)` from `x` to `x + e_μ`, for `x_μ < L - 1`. Its squares
`p : LGT.HypercubicOpenSquare L d` are the closed paths `LGT.hypercubicOpenSquare p` around the
unit squares at `x` in the plane of two directions `μ < ν`, one for each unit square. Each square
has four links, and each link lies in at most `2 (d - 1)` squares: for each of the `d - 1`
directions different from that of the link there are at most two.

*Proof of the second statement.* Each square counted with both orientations gives two plaquettes at
the link, and a link lies in at most `4 (d - 1)` oriented plaquettes.

## Main results

* `LGT.card_filter_mem_links_hypercubicOpenSquare_le` — the number of squares at a link.
* `LGT.length_hypercubicOpenSquare` — a square has four links.
-/

open Finset

namespace LGT

variable {L d : ℕ}

/-- **Every link of the open hypercubic lattice lies in at most `2 (d - 1)` squares.** -/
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

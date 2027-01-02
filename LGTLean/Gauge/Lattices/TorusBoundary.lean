/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.TorusSweep

/-!
# An isoperimetric inequality on the square torus

Let `S` be a set of vertices `(x, y)`, `x, y : ZMod L`, of the `L × L` torus. Let `h` be the number
of the vertices of `S` whose left neighbour `(x - 1, y)` is not in `S`, and `v` the number of those
whose lower neighbour `(x, y - 1)` is not in `S`; these are the lengths of the vertical and of the
horizontal part of the boundary of `S`, counted on one side. The results are

  `min |S| |Sᶜ| ≤ h v` if `h + v < L`,
  `2 |S| ≤ r (h + v)` if `2 r ≤ L` and `|S| ≤ r²`.

The second one is an equality for a square of side `r`.

*Proof.* If `h + v < L`, then some row and some column contain no boundary points. Going around such
a row or column one does not leave `S`, hence each of them lies in `S` or in its complement, and
both in the same since they meet. If both lie in the complement, each vertex of `S` is in one of the
at most `h` rows and in one of the at most `v` columns with boundary points; in the other case the
same holds for the vertices of the complement. The second inequality follows from the first one and
`4 h v ≤ (h + v)²` if `h + v < L`, and from `|S| ≤ r²` and `2 r ≤ L ≤ h + v` otherwise.

## Main definitions

* `LGT.SquareTorus.exits` — the vertices of a set whose neighbour is not in the set.

## Main results

* `LGT.SquareTorus.exits_product` — the bound by the product `h v`.
* `LGT.SquareTorus.exits_area` — the bound by the sum `h + v`.
-/

open Finset

noncomputable section

namespace LGT.SquareTorus

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable [NeZero L] {D : Finset ((ZMod L × ZMod L) × Bool)}

/-- The vertices `v` of `S` with `d v` not in `S`; `d v` is the left or the lower neighbour of `v`.
-/
def exits (S : Finset 𝒱) (d : 𝒱 → 𝒱) := S.filter fun v ↦ d v ∉ S

/-- The left neighbour `(x - 1, y)` of a vertex `(x, y)`. -/
def prevX (v : 𝒱) : 𝒱 := (v.1 - 1, v.2)

/-- The lower neighbour `(x, y - 1)` of a vertex `(x, y)`. -/
def prevY (v : 𝒱) : 𝒱 := (v.1, v.2 - 1)

variable (S : Finset (ZMod L × ZMod L))

private theorem constant_row {b : ZMod L} (hb : b ∉ (exits S prevX).image Prod.snd)
    {x : ZMod L} (hx : (x, b) ∈ S) : ∀ a, (a, b) ∈ S := by
  refine sweep_add x (fun a ↦ (a, b) ∈ S) hx ?_
  intro a h
  by_contra hn
  exact hb (mem_image.2 ⟨(a + 1, b),
    mem_filter.2 ⟨h, by simpa [prevX] using hn⟩, rfl⟩)

private theorem constant_column {a : ZMod L} (ha : a ∉ (exits S prevY).image Prod.fst)
    {y : ZMod L} (hy : (a, y) ∈ S) : ∀ b, (a, b) ∈ S := by
  refine sweep_add y (fun b ↦ (a, b) ∈ S) hy ?_
  intro b h
  by_contra hn
  exact ha (mem_image.2 ⟨(a, b + 1),
    mem_filter.2 ⟨h, by simpa [prevY] using hn⟩, rfl⟩)

/-- Let `h` and `v` be the numbers of the vertices of `S` whose left, respectively lower, neighbour
is not in `S`. If `h + v < L`, then `S` or its complement has at most `h v` elements. -/
theorem exits_product (h : (exits S prevX).card + (exits S prevY).card < L) :
    min S.card Sᶜ.card ≤ (exits S prevX).card * (exits S prevY).card := by
  let X := (exits S prevY).image Prod.fst
  let Y := (exits S prevX).image Prod.snd
  have hx : X.card ≤ (exits S prevY).card := card_image_le
  have hy : Y.card ≤ (exits S prevX).card := card_image_le
  obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card
    (show X.card < (univ : Finset (ZMod L)).card by rw [card_univ, ZMod.card]; omega)
  obtain ⟨b, -, hb⟩ := exists_mem_notMem_of_card_lt_card
    (show Y.card < (univ : Finset (ZMod L)).card by rw [card_univ, ZMod.card]; omega)
  suffices S ⊆ X ×ˢ Y ∨ Sᶜ ⊆ X ×ˢ Y by
    refine le_trans (b := (X ×ˢ Y).card) ?_ ?_
    · exact this.elim (fun h ↦ min_le_of_left_le (card_le_card h))
        fun h ↦ min_le_of_right_le (card_le_card h)
    rw [card_product, mul_comm]
    exact Nat.mul_le_mul hy hx
  by_cases hab : (a, b) ∈ S
  · right
    rintro ⟨x, y⟩ hh
    refine mem_product.2 ⟨?_, ?_⟩
    · exact Classical.byContradiction fun hn ↦ mem_compl.1 hh
        (constant_column S hn (constant_row S hb hab x) y)
    exact Classical.byContradiction fun hn ↦ mem_compl.1 hh
      (constant_row S hn (constant_column S ha hab y) x)
  left
  rintro ⟨x, y⟩ hh
  refine mem_product.2 ⟨?_, ?_⟩
  · exact Classical.byContradiction fun hn ↦ hab (constant_row S hb (constant_column S hn hh b) a)
  exact Classical.byContradiction fun hn ↦ hab (constant_column S ha (constant_row S hn hh a) b)

/-- **Isoperimetric inequality.** Let `2 r ≤ L` and `|S| ≤ r²`. Then `2 |S| ≤ r (h + v)`, where `h`
and `v` are the numbers of the vertices of `S` whose left, respectively lower, neighbour is not in
`S`. Equality holds for a square of side `r`. -/
theorem exits_area {r : ℕ} (hL : 2 * r ≤ L) (hS : S.card ≤ r ^ 2) :
    2 * S.card ≤ r * ((exits S prevX).card + (exits S prevY).card) := by
  by_cases h : (exits S prevX).card + (exits S prevY).card < 2 * r
  · have h0 : S.card ≤ Sᶜ.card := by
      rw [card_compl, Fintype.card_prod, ZMod.card]
      have ht : 2 * S.card ≤ L * L := by nlinarith
      omega
    have hp := exits_product S (h.trans_le hL)
    rw [min_eq_left h0] at hp
    set x := (exits S prevX).card
    set y := (exits S prevY).card
    have h1 : 4 * S.card ≤ (x + y) ^ 2 := by
      nlinarith [four_mul_le_sq_add x y]
    nlinarith [Nat.mul_le_mul_left (x + y) h.le]
  nlinarith [Nat.mul_le_mul_left r (le_of_not_gt h)]

end LGT.SquareTorus

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.TorusSweep

/-!
# Isoperimetry for vertex classes on a square torus

Count the directed exits separately for each part. If there are
fewer than `L` exits, there is both a constant row and a constant
column. Membership away from the crossing rows and columns is then
forced by their common value.
-/

open Finset

noncomputable section

namespace LGT.SquareTorus

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable [NeZero L] {D : Finset ((ZMod L × ZMod L) × Bool)}

/-- The sites whose predecessor in direction `d` is outside the class. -/
def exits (S : Finset 𝒱) (d : 𝒱 → 𝒱) := S.filter fun v ↦ d v ∉ S

/-- Horizontal and vertical predecessors. -/
def prevX (v : 𝒱) : 𝒱 := (v.1 - 1, v.2)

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

/-- Sharp on an `r × r` square. -/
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

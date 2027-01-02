/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.TorusCorners

/-!
# Induction along the rows and columns of a torus

Let `P` be a property of residues modulo `L ≥ 1`. If `P` holds at `a` and `P (x + 1)` implies `P x`
for all `x`, then `P` holds everywhere, since going down from `a` one reaches all residues. The
same is true with `x - 1`. On the torus `ZMod L × ZMod L` suppose that `P` holds on one column and
on one row, and that at each vertex `P` follows from `P` at the three other corners of a unit
square with fixed orientation. Then `P` holds everywhere (`LGT.SquareTorus.sweep_square`).

The column and the row can be chosen. If for each choice at most `n` elements of a finite set `S`
of vertices lie outside them, then an average over the `L²` choices gives `(1 - 1/L)² |S| ≤ n`
(`LGT.SquareTorus.omit_lines`).

## Main results

* `LGT.SquareTorus.sweep_add`, `LGT.SquareTorus.sweep_sub` — induction along a cycle.
* `LGT.SquareTorus.sweep_square` — induction on the torus from one column and one row.
* `LGT.SquareTorus.omit_lines` — the average over the column and the row.
-/

open Finset

noncomputable section

namespace LGT.SquareTorus

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable [NeZero L] {D : Finset ((ZMod L × ZMod L) × Bool)}

/-- If `P a`, and `P (x + 1)` implies `P x` for all residues `x`, then `P` holds at all residues. -/
theorem sweep_add (a : ZMod L) (P : ZMod L → Prop)
    (ha : P a) (h : ∀ x, P (x + 1) → P x) : ∀ x, P x := by
  have aux (n : ℕ) : P (a - (n : ZMod L)) := by
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      apply h
      rwa [Nat.cast_succ, ← sub_sub, sub_add_cancel]
  intro x
  simpa using aux (a - x).val

/-- If `P a`, and `P (x - 1)` implies `P x` for all residues `x`, then `P` holds at all residues. -/
theorem sweep_sub (a : ZMod L) (P : ZMod L → Prop)
    (ha : P a) (h : ∀ x, P (x - 1) → P x) : ∀ x, P x := by
  have aux (n : ℕ) : P (a + (n : ZMod L)) := by
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      apply h
      rwa [Nat.cast_succ, ← add_assoc, add_sub_cancel_right]
  intro x
  simpa using aux (x - a).val

omit [NeZero L] in
/-- Let `f` and `g` be functions on the residues for which induction from `a`, respectively `b`, is
valid: a property that holds at `a`, and at `x` whenever it holds at `f x`, holds everywhere, and
likewise for `b` and `g`. Examples are `x + 1` and `x - 1`. If `P` holds on the column `a` and on
the row `b`, and `P` at `(f x, y)`, `(x, g y)` and `(f x, g y)` implies `P (x, y)`, then `P` holds
at every vertex. -/
theorem sweep_square (a b : ZMod L) (P : 𝒱 → Prop)
    (ha : ∀ y, P (a, y)) (hb : ∀ x, P (x, b))
    (f g : ZMod L → ZMod L)
    (hf : ∀ Q : ZMod L → Prop, Q a → (∀ x, Q (f x) → Q x) → ∀ x, Q x)
    (hg : ∀ Q : ZMod L → Prop, Q b → (∀ y, Q (g y) → Q y) → ∀ y, Q y)
    (h : ∀ x y, P (f x, y) → P (x, g y) → P (f x, g y) → P (x, y)) : ∀ v, P v := by
  have hu := hf (fun x ↦ ∀ y, P (x, y)) ha fun x hx ↦
    hg (fun y ↦ P (x, y)) (hb x) fun y hy ↦ h x y (hx y) hy (hx _)
  exact fun v ↦ hu v.1 v.2

/-- If for each column `a` and each row `b` at most `n` elements of `S` lie outside both, then
`(L - 1)² |S| ≤ L² n`. -/
theorem omit_lines (S : Finset 𝒱) {n : ℕ}
    (h : ∀ a b, (S.filter fun v ↦ v.1 ≠ a ∧ v.2 ≠ b).card ≤ n) :
    (L - 1) ^ 2 * S.card ≤ L ^ 2 * n := by
  have hh := sum_le_sum (s := univ) (fun p : 𝒱 ↦ fun _ ↦ h p.1 p.2)
  simp only [card_filter] at hh
  rw [sum_comm] at hh
  have he (x : 𝒱) :
      (∑ p : 𝒱, if x.1 ≠ p.1 ∧ x.2 ≠ p.2 then 1 else 0) = (L - 1) ^ 2 := by
    have hs : univ.filter (fun p : 𝒱 ↦ x.1 ≠ p.1 ∧ x.2 ≠ p.2) =
        (univ.erase x.1) ×ˢ (univ.erase x.2) := by ext; simp [ne_comm]
    rw [sum_boole, Nat.cast_id, hs, card_product, card_erase_of_mem (mem_univ _),
      card_erase_of_mem (mem_univ _), card_univ, ZMod.card, sq]
  simpa only [he, sum_const, smul_eq_mul, card_univ, Fintype.card_prod,
    ZMod.card, ← sq, mul_comm S.card] using hh

end LGT.SquareTorus

end

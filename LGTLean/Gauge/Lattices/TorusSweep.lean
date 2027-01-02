/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.TorusCorners

/-!
# Uniformly oriented sweeps with movable breaks

Fixing one row and one column permits one-way propagation from the
other three corners of each incident square. Average over their
positions to retain a fraction `(1-1/L)^2` of arbitrary tests.
-/

open Finset

noncomputable section

namespace LGT.SquareTorus

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable [NeZero L] {D : Finset ((ZMod L × ZMod L) × Bool)}

/-- Induction towards increasing coordinates. -/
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
/-- Propagate off a chosen row and column for a fixed orientation. -/
theorem sweep_square (a b : ZMod L) (P : 𝒱 → Prop)
    (ha : ∀ y, P (a, y)) (hb : ∀ x, P (x, b))
    (f g : ZMod L → ZMod L)
    (hf : ∀ Q : ZMod L → Prop, Q a → (∀ x, Q (f x) → Q x) → ∀ x, Q x)
    (hg : ∀ Q : ZMod L → Prop, Q b → (∀ y, Q (g y) → Q y) → ∀ y, Q y)
    (h : ∀ x y, P (f x, y) → P (x, g y) → P (f x, g y) → P (x, y)) : ∀ v, P v := by
  have hu := hf (fun x ↦ ∀ y, P (x, y)) ha fun x hx ↦
    hg (fun y ↦ P (x, y)) (hb x) fun y hy ↦ h x y (hx y) hy (hx _)
  exact fun v ↦ hu v.1 v.2

/-- Drop one row and one column, allowing all possible choices. -/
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

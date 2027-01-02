/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.TorusBoundary
import LGTLean.Net.Wiring.Diagram

/-!
# From classes of links to the variation of their corner labels

Following two consecutive comparisons via a vertical link detects
a change of horizontal label. The labels can take any finite set of
values.
-/

open Finset QuantumCircuit.Wiring

noncomputable section

namespace LGT.SquareTorus

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable [NeZero L] {D : Finset ((ZMod L × ZMod L) × Bool)}

variable {A : Type*} [Fintype A] [DecidableEq A] (p : ((ZMod L × ZMod L) × Bool) → A)

omit [Fintype A] in
private theorem exit_eq (d : 𝒱 → 𝒱) (f : 𝒱 → A) (a : A) :
    exits (univ.filter fun v ↦ f v = a) d =
      (univ.filter fun v ↦ f v ≠ f (d v)).filter fun v ↦ f v = a := by
  ext v
  simp only [exits, mem_filter, mem_univ, true_and]
  by_cases h : f v = a <;> simp [h, ne_comm]

private theorem exits_total (d : 𝒱 → 𝒱) (f : 𝒱 → A) :
    ∑ a, (exits (univ.filter fun v ↦ f v = a) d).card =
      splits (fun v ↦ (v, d v)) f := by
  simp_rw [exit_eq, splits_eq]
  exact (card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _)).symm

omit [Fintype A] in
variable [Finite A] in
/-- A partition into classes of size at most `r²` forces at least
`2 L² / r` neighbor disagreements. -/
theorem class_variation (f : 𝒱 → A) {r : ℕ}
    (hL : 2 * r ≤ L) (hm : ∀ a, load f a ≤ r ^ 2) :
    2 * L ^ 2 ≤ r * (splits (fun v ↦ (v, prevX v)) f + splits (fun v ↦ (v, prevY v)) f) := by
  let := Fintype.ofFinite A
  simp_rw [load_eq] at hm
  have h := sum_le_sum (s := univ) (fun a _ ↦ exits_area _ hL (hm a))
  rw [← mul_sum, ← mul_sum, sum_add_distrib, exits_total, exits_total,
    ← card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _), card_univ,
    Fintype.card_prod, ZMod.card, ← sq] at h
  exact h

omit [Fintype A] in
private theorem triangle (u v w : 𝒱 → A) :
    splits (fun t ↦ (u t, w t)) id ≤
      splits (fun t ↦ (u t, v t)) id + splits (fun t ↦ (w t, v t)) id := by
  unfold splits
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ ?_
  simp only [id_eq]
  split_ifs <;> grind

omit [Fintype A] in
private theorem crossX :
    splits (fun v ↦ (v, prevX v)) (fun v ↦ p (v, false)) ≤
      splits Bend.start.links p + splits Bend.right.links p :=
  triangle (fun v ↦ p (v, false)) (fun v ↦ p (v, true)) fun v ↦ p (prevX v, false)

omit [Fintype A] in
private theorem crossY :
    splits (fun v ↦ (v, prevY v)) (fun v ↦ p (v, false)) ≤
      splits Bend.top.links p + splits Bend.start.links p := by
  have he := triangle (fun v ↦ p (v, false)) (fun v ↦ p (prevY v, true))
    (fun v ↦ p (prevY v, false))
  refine he.trans_eq (congrArg (_ + ·) ?_)
  let σ : Equiv.Perm 𝒱 := Equiv.subRight (0, 1)
  have he' (v : 𝒱) : σ v = prevY v := by ext <;> simp [σ, prevY]
  unfold splits
  rw [← Equiv.sum_comp σ (fun v ↦ if p (Bend.start.links v).1 =
    p (Bend.start.links v).2 then 0 else 1)]
  exact sum_congr rfl fun v _ ↦ by rw [he']; rfl

omit [Fintype A] in
variable [Finite A] in
/-- Every part contains at most `r²` output terminals. -/
theorem corner_variation {r : ℕ} (hL : 2 * r ≤ L) (hm : ∀ a, load p a ≤ r ^ 2) :
    2 * L ^ 2 ≤ r * ((splits Bend.start.links p + splits Bend.right.links p) +
      (splits Bend.top.links p + splits Bend.start.links p)) := by
  refine (class_variation (fun v ↦ p (v, false)) hL ?_).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add (crossX p) (crossY p)))
  intro a
  refine le_trans ?_ (hm a)
  rw [load_eq, load_eq]
  exact card_le_card_of_injOn (fun v ↦ (v, false))
    (fun _ h ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩)
    fun _ _ _ _ he ↦ (Prod.mk.inj he).1

end LGT.SquareTorus

end

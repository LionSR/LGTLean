/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.TorusBoundary
import LGTLean.Net.Wiring.Diagram

/-!
# The number of corners at which a labelling of the links changes

On the torus `LGT.squareTorus L` with the vertices `(x, y)`, `x, y : ZMod L`, the link
`((x, y), false)` leads to `(x + 1, y)` and the link `((x, y), true)` to `(x, y + 1)`. Let `p`
assign a label from a finite set to each link, and suppose that each label occurs at most `r²`
times, where `2 r ≤ L`. At each vertex three kinds of pairs of links are compared, those that meet
at the lower left, the lower right and the upper left corner of a face (`LGT.SquareTorus.Bend`). If
`a`, `b`, `c` are the numbers of the pairs of these three kinds with different labels, then

  `2 L² ≤ r (2 a + b + c)`

(`LGT.SquareTorus.corner_variation`).

*Proof.* First let a labelling `f` of the vertices be given in which each label occurs at most `r²`
times. The isoperimetric inequality for the set of each label, summed over the labels, gives
`2 L² ≤ r n`, where `n` is the number of the pairs of neighbouring vertices with different labels
(`LGT.SquareTorus.class_variation`). Apply this to the labels of the horizontal links. Two
neighbouring horizontal links are compared through a vertical link, which meets both at corners of
a face.

The number of pairs with different labels is `QuantumCircuit.Wiring.splits`, and the number of
elements with a given label is `QuantumCircuit.Wiring.load`.

## Main results

* `LGT.SquareTorus.class_variation` — labellings of the vertices.
* `LGT.SquareTorus.corner_variation` — labellings of the links.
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
/-- Let `2 r ≤ L`, and let `f` be a labelling of the vertices, with finitely many labels, in which
each label occurs at most `r²` times. Then the number of the vertices whose label differs from that
of their left neighbour, plus the number of those whose label differs from that of their lower
neighbour, is at least `2 L² / r`. -/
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
/-- Let `2 r ≤ L`, and let `p` be a labelling of the links, with finitely many labels, in which
each label occurs at most `r²` times. Let `a`, `b`, `c` be the numbers of the vertices at which the
two links that meet in a lower left, lower right, upper left corner of a face have different
labels. Then `2 L² ≤ r ((a + b) + (c + a))`. -/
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

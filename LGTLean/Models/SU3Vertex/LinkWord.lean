/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CutLoops

/-!
# Restriction of the six-link basis to the loop chart

The exponent at a vertex records the number of links opposite it.
The forward order is 12, 20, 01. The reverse order is 21, 02, 10.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable (x y : Fin 3 → ℕ)

/-- Fill the off-diagonal part of the link array. -/
def triangle := quanta (x 2) (x 0) (x 1) (y 2) (y 0) (y 1)

/-- Cast all three link counts at once. -/
def counts {R : Type*} [NatCast R] : Fin 3 → R := fun i ↦ (x i : R)

theorem counts_add_one {R : Type*} [Semiring R] :
    (counts (x + 1) : Fin 3 → R) = counts x + 1 := by
  ext i
  simp [counts]

/-- The monomial representing a projected ket of any excess. -/
def word : PairPoly := off (monomial (ketExponent false (triangle x y)) 1)

theorem chart_word (t : ℕ) : chart (ket (triangle x y) false t) = word x y := by
  rw [chart_ket, ← pairFun_monomial_ketExponent, chart_pairFun, word]

theorem word_eq :
    word x y = X (1, 2) ^ x 0 * X (2, 0) ^ x 1 * X (0, 1) ^ x 2 *
      (X (2, 1) ^ y 0 * X (0, 2) ^ y 1 * X (1, 0) ^ y 2) := by
  rw [← chart_word x y 0, chart_ket]
  simp [ketProduct, triangle, quanta]
  ring

theorem word_add_left : word (x + 1) y = loop false 0 1 2 * word x y := by
  simp [word_eq, loop, arrow, pow_succ]
  ring

theorem word_add_right : word x (y + 1) = loop true 0 1 2 * word x y := by
  simp [word_eq, loop, arrow, pow_succ]
  ring

theorem Counts.off_of_ne {i j : Fin 3} {z : ℂ} {F : PairPoly} (h : Counts (i, j) z F)
    (hij : i ≠ j) : Counts (i, j) z (off F) := by
  have hh := congrArg off h
  unfold Counts number
  rw [d_off hij]
  simpa [number, hij] using hh

theorem word_powers : Powers false 0 1 2 (counts x) (counts y) (word x y) := by
  have hp (i j : Fin 3) (hij : i ≠ j) :
      Counts (i, j) (triangle x y i j) (word x y) := by
    have h := counts_monomial (i, j) (ketExponent false (triangle x y))
    rw [ketExponent_apply, ite_eq_right hij, ite_eq_left rfl] at h
    exact h.off_of_ne hij
  exact ⟨hp 1 2 (by decide), hp 2 0 (by decide), hp 0 1 (by decide),
    hp 2 1 (by decide), hp 0 2 (by decide), hp 1 0 (by decide)⟩

theorem loop_ne_zero (s : Bool) : loop s 0 1 2 ≠ 0 :=
  mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) (X_ne_zero _)

theorem pred_add_of_volume_ne_zero (h : volume (counts x : Fin 3 → ℂ) ≠ 0) :
    x - 1 + 1 = x := by
  funext i
  apply Nat.sub_add_cancel
  by_contra! hi
  have hz : x i = 0 := by change x i < 1 at hi; omega
  apply h
  rw [volume, ← Fin.prod_univ_three]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [counts, hz])

theorem word_shift :
    shift false (word x y) = C (volume (counts x)) * word (x - 1) (y + 1) := by
  rw [word_add_right, shift, Bool.not_false, mul_left_comm (C _)]
  congr 1
  apply mul_left_cancel₀ (loop_ne_zero false)
  rw [(word_powers x y).loop_cut, mul_left_comm _ (C _), ← word_add_left]
  by_cases h : volume (counts x : Fin 3 → ℂ) = 0
  · simp [h]
  · rw [pred_add_of_volume_ne_zero _ h]

theorem word_shift_rev :
    shift true (word x y) = C (volume (counts y)) * word (x + 1) (y - 1) := by
  rw [word_add_left, shift, Bool.not_true, mul_left_comm (C _)]
  congr 1
  apply mul_left_cancel₀ (loop_ne_zero true)
  have h' : Powers true 0 1 2 (counts y) (counts x) (word x y) := (word_powers x y).flip
  rw [h'.loop_cut, mul_left_comm _ (C _), ← word_add_right]
  by_cases h : volume (counts y : Fin 3 → ℂ) = 0
  · simp [h]
  · rw [pred_add_of_volume_ne_zero _ h]

end LGT.SU3Vertex.LoopChart

end

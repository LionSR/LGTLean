/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LogConcavity.RelativeRatios
import Mathlib.Data.Nat.Log

/-!
# Locating a mode with inexact local comparisons

At the two edges next to a mode either answer is allowed.
Farther away the curvature dominates the error in a log ratio.
The bracket shrinks to at most three consecutive sites.

Move these finite-sequence estimates to QICLean once the
application to vertex truncation has settled.
-/

open Finset

noncomputable section

namespace ManyBody.LogConcavity

variable {N i m : ℕ} {c e : ℝ} {x y : ℕ → ℝ}

/-- The maximum is not strictly to the left of a weakly rising comparison. -/
theorem Edge.rising (h : Edge e x y i) (hc : Curvature N c x) (hm : Mode N x m)
    (hi : i < N) (he : e < 2 * c) (hu : y i ≤ y (i + 1)) : i ≤ m := by
  by_contra! hn
  have hd := hc.step (m := m) (k := i - m) (fun h ↦ hm.max _ h) (by omega)
  rw [Nat.add_sub_of_le hn.le] at hd
  have h₁ : (1 : ℝ) ≤ (i - m : ℕ) := by exact_mod_cast (show 1 ≤ i - m by omega)
  have ht : Real.exp e * Real.exp (-2 * c * ↑(i - m)) < 1 := by
    rw [← Real.exp_add, Real.exp_lt_one_iff]
    linarith only [he, mul_le_mul_of_nonneg_left h₁ hc.nonneg]
  have hh : Real.exp e * x (i + 1) < x i := by
    calc
      _ ≤ Real.exp e * (Real.exp (-2 * c * ↑(i - m)) * x i) :=
        mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le
      _ < _ := by
        rw [← mul_assoc]
        exact mul_lt_of_lt_one_left (hc.pos _ hi.le) ht
  have h' := h.upper
  rw [← mul_assoc] at h'
  exact (mul_lt_mul_of_pos_right hh h.left).not_ge
    (by rw [mul_comm (x i)]; exact (mul_le_mul_of_nonneg_right hu (hc.pos _ hi.le).le).trans h')

theorem Edge.falling (h : Edge e x y i) (hc : Curvature N c x) (hm : Mode N x m)
    (hi : i < N) (he : e < 2 * c) (hu : y (i + 1) ≤ y i) : m ≤ i + 1 := by
  let j := N - (i + 1)
  have ha : N - j = i + 1 := by unfold j; omega
  have hb : N - (j + 1) = i := by unfold j; omega
  have hh : Edge e (fun k ↦ x (N - k)) (fun k ↦ y (N - k)) j := by
    constructor <;> simp only [ha, hb]
    · exact h.right
    · exact h.left
    · rw [mul_comm (y i), mul_comm (x i)]
      exact h.lower
    · rw [mul_comm (x i), mul_comm (y i)]
      exact h.upper
  have hm' := hm.le
  have hj := hh.rising hc.reflect hm.reflect (by omega) he (by rwa [hb, ha])
  omega

/-- One comparison per round. The two candidate intervals
overlap by the tested edge. -/
def locate (up : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => (a + b) / 2
  | k + 1, a, b =>
    if b ≤ a + 2 then (a + b) / 2
    else
      let i := (a + b - 1) / 2
      if up i then locate up k i b else locate up k a (i + 1)

theorem locate_spec (up : ℕ → Bool)
    (ht : ∀ i, i < N → if up i then i ≤ m else m ≤ i + 1)
    {a b k : ℕ} (ha : a ≤ m) (hb : m ≤ b) (hn : b ≤ N) (hk : b ≤ a + 2 ^ k + 1) :
    a ≤ locate up k a b ∧ locate up k a b ≤ b ∧
      locate up k a b ≤ m + 1 ∧ m ≤ locate up k a b + 1 := by
  induction k generalizing a b with
  | zero => simp only [pow_zero] at hk; simp only [locate]; omega
  | succ k ih =>
    simp only [locate]
    split
    · omega
    let i := (a + b - 1) / 2
    have hi : a < i ∧ i + 1 < b := by dsimp [i]; omega
    have hh := ht i (by omega)
    rw [pow_succ] at hk
    split
    next he =>
      rw [ite_eq_left he] at hh
      have := ih hh hb hn (by dsimp [i]; omega)
      dsimp only [i] at *
      omega
    next he =>
      rw [ite_eq_right he] at hh
      have := ih ha hh (by omega) (by dsimp [i]; omega)
      dsimp only [i] at *
      omega

theorem locate_near (hc : Curvature N c x) (hm : Mode N x m) (he : e < 2 * c)
    (Y : ℕ → ℕ → ℝ) (h : ∀ i, i < N → Edge e x (Y i) i) :
    let j := locate (fun i ↦ decide (Y i i ≤ Y i (i + 1))) (Nat.clog 2 N) 0 N
    j ≤ N ∧ j ≤ m + 1 ∧ m ≤ j + 1 := by
  refine (locate_spec (m := m) (fun i ↦ decide (Y i i ≤ Y i (i + 1))) ?_
    (Nat.zero_le _) hm.le le_rfl (k := Nat.clog 2 N) ?_).2
  · intro i hi
    simp only [decide_eq_true_eq]
    split
    next hu => exact (h i hi).rising hc hm hi he hu
    next hu => exact (h i hi).falling hc hm hi he (le_of_not_ge hu)
  · have := Nat.le_pow_clog (by decide : 1 < 2) N
    omega

end ManyBody.LogConcavity

end

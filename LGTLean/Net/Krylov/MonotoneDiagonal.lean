/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Sign propagation for a tridiagonal with a decreasing diagonal

The off-diagonal entries have opposite signs. At any real spectral
value the recurrence propagates a common phase from both ends.
Strict decrease guarantees that at each edge one direction works.

Move this three-term result to QICLean after testing the
interface on the two vertex operators.
-/

open Finset

noncomputable section

namespace ManyBody.ThreeTerm

/-- The second number is a positive real multiple of the first. -/
def Aligned (x y : ℂ) : Prop := ∃ c : ℝ, 0 < c ∧ y = (c : ℂ) * x

variable {x y z : ℂ} {a b d : ℝ}

theorem Aligned.refl (x : ℂ) : Aligned x x := ⟨1, one_pos, by simp⟩

theorem Aligned.symm (h : Aligned x y) : Aligned y x := by
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  rw [Complex.ofReal_inv, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hc.ne')]

theorem Aligned.trans (h : Aligned x y) (h' : Aligned y z) : Aligned x z := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨e, he, rfl⟩ := h'
  exact ⟨e * c, mul_pos he hc, by rw [Complex.ofReal_mul, mul_assoc]⟩

theorem propagate (ha : a = 0 ∨ 0 < a ∧ Aligned y x) (hb : 0 < b) (hd : 0 < d)
    (h : (b : ℂ) * z = (d : ℂ) * y + (a : ℂ) * x) : Aligned y z := by
  have hh : ∃ c : ℝ, 0 ≤ c ∧ (a : ℂ) * x = (c : ℂ) * y := by
    rcases ha with rfl | ⟨ha, c, hc, rfl⟩
    · exact ⟨0, le_rfl, by simp⟩
    · exact ⟨a * c, (mul_pos ha hc).le, by rw [Complex.ofReal_mul, mul_assoc]⟩
  obtain ⟨c, hc, he⟩ := hh
  refine ⟨(d + c) / b, div_pos (add_pos_of_pos_of_nonneg hd hc) hb, ?_⟩
  have hn := Complex.ofReal_ne_zero.mpr hb.ne'
  rw [he, ← add_mul] at h
  rw [Complex.ofReal_div, Complex.ofReal_add, div_mul_eq_mul_div, ← h, mul_div_cancel_left₀ _ hn]

/-- Signed three-term equations with one vanishing outer coefficient at each end. -/
structure Decreasing (n : ℕ) (l r D : ℕ → ℝ) : Prop where
  left : l 0 = 0
  right : r n = 0
  prev : ∀ i, i < n → 0 < l (i + 1)
  next : ∀ i, i < n → 0 < r i
  dec : ∀ i, i < n → D (i + 1) < D i

def EigenRow (n : ℕ) (l r D : ℕ → ℝ) (μ : ℝ) (v : ℕ → ℂ) :=
  ∀ i, i ≤ n → (r i : ℂ) * v (i + 1) =
    ((D i - μ : ℝ) : ℂ) * v i + (l i : ℂ) * v (i - 1)

variable {n : ℕ} {l r D : ℕ → ℝ} {μ : ℝ} {v : ℕ → ℂ}
  (h : Decreasing n l r D) (e : EigenRow n l r D μ v)

include h e

theorem Decreasing.forward {i : ℕ} (hi : i < n) (hd : μ < D i) :
    Aligned (v i) (v (i + 1)) := by
  induction i with
  | zero => exact propagate (.inl h.left) (h.next _ hi) (sub_pos.mpr hd) (e _ hi.le)
  | succ i ih =>
    have ha := ih (by omega) (hd.trans (h.dec i (by omega)))
    exact propagate (.inr ⟨h.prev i (by omega), ha.symm⟩) (h.next _ hi)
      (sub_pos.mpr hd) (e _ hi.le)

theorem Decreasing.backward {i : ℕ} (hi : i < n) (hd : D (i + 1) < μ) :
    Aligned (v (i + 1)) (v i) := by
  have ha : r (i + 1) = 0 ∨ 0 < r (i + 1) ∧ Aligned (v (i + 1)) (v (i + 2)) := by
    rcases (show i + 1 ≤ n from hi).eq_or_lt with he | ht
    · exact .inl (he ▸ h.right)
    · exact .inr ⟨h.next _ ht, (Decreasing.backward ht ((h.dec _ ht).trans hd)).symm⟩
  refine propagate ha (h.prev _ hi) (sub_pos.mpr hd) ?_
  have he := e (i + 1) hi
  rw [Nat.add_sub_cancel, Complex.ofReal_sub] at he
  rw [Complex.ofReal_sub]
  linear_combination -he
termination_by n - i

theorem Decreasing.adjacent {i : ℕ} (hi : i < n) : Aligned (v i) (v (i + 1)) := by
  rcases lt_or_ge μ (D i) with hd | hd
  · exact h.forward e hi hd
  · exact (h.backward e hi ((h.dec _ hi).trans_le hd)).symm

theorem Decreasing.aligned {i : ℕ} (hi : i ≤ n) : Aligned (v 0) (v i) := by
  induction i with
  | zero => exact .refl _
  | succ i ih => exact (ih (by omega)).trans (h.adjacent e hi)

end ManyBody.ThreeTerm

end

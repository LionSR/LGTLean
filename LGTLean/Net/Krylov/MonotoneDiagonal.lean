/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Phases of eigenvectors of tridiagonal matrices with decreasing diagonal

Consider complex sequences `v 0, …, v n` satisfying, for a real number `μ`,

  `r i * v (i + 1) = (D i - μ) * v i + l i * v (i - 1)`,  `0 ≤ i ≤ n`,

with `l 0 = 0`, `r n = 0`, all other `l i`, `r i` positive, and `D` strictly decreasing
(`Decreasing`, `EigenRow`). These are the eigenvectors at `μ` of a tridiagonal matrix whose
off-diagonals have opposite signs. Then all values `v i` are positive multiples of `v 0`
(`Decreasing.aligned`); they have a common phase, and all of them vanish if one does.

As long as `D i > μ` the recurrence propagates the phase from `i` to `i + 1`, starting at the left
end. As long as `D (i + 1) < μ` it propagates the phase from `i + 1` to `i`, starting at the right
end. Since `D` is strictly decreasing, one of the two cases holds on every edge.
-/

open Finset

noncomputable section

namespace ManyBody.ThreeTerm

/-- `y` is a positive real multiple of `x`. -/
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

/-- If `b z = d y + a x` with `b, d > 0`, and `a = 0` or `a > 0` and `x` is a positive multiple of
`y`, then `z` is a positive multiple of `y`. -/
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

/-- The coefficients of the recurrence `r i v (i+1) = (D i - μ) v i + l i v (i-1)` on `0, …, n`:
`l` and `r` are positive except for `l 0 = 0` and `r n = 0`, and `D` is strictly decreasing. -/
structure Decreasing (n : ℕ) (l r D : ℕ → ℝ) : Prop where
  /-- There is no term to the left of site `0`. -/
  left : l 0 = 0
  /-- There is no term to the right of site `n`. -/
  right : r n = 0
  /-- The coefficients of the preceding site are positive. -/
  prev : ∀ i, i < n → 0 < l (i + 1)
  /-- The coefficients of the following site are positive. -/
  next : ∀ i, i < n → 0 < r i
  /-- The diagonal is strictly decreasing. -/
  dec : ∀ i, i < n → D (i + 1) < D i

/-- The sequence `v` satisfies `r i v (i+1) = (D i - μ) v i + l i v (i-1)` for `0 ≤ i ≤ n`. -/
def EigenRow (n : ℕ) (l r D : ℕ → ℝ) (μ : ℝ) (v : ℕ → ℂ) :=
  ∀ i, i ≤ n → (r i : ℂ) * v (i + 1) =
    ((D i - μ : ℝ) : ℂ) * v i + (l i : ℂ) * v (i - 1)

variable {n : ℕ} {l r D : ℕ → ℝ} {μ : ℝ} {v : ℕ → ℂ}
  (h : Decreasing n l r D) (e : EigenRow n l r D μ v)

include h e

/-- If `μ < D i`, then `v (i + 1)` is a positive multiple of `v i`. -/
theorem Decreasing.forward {i : ℕ} (hi : i < n) (hd : μ < D i) :
    Aligned (v i) (v (i + 1)) := by
  induction i with
  | zero => exact propagate (.inl h.left) (h.next _ hi) (sub_pos.mpr hd) (e _ hi.le)
  | succ i ih =>
    have ha := ih (by omega) (hd.trans (h.dec i (by omega)))
    exact propagate (.inr ⟨h.prev i (by omega), ha.symm⟩) (h.next _ hi)
      (sub_pos.mpr hd) (e _ hi.le)

/-- If `D (i + 1) < μ`, then `v i` is a positive multiple of `v (i + 1)`. -/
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

/-- Consecutive values are positive multiples of each other. -/
theorem Decreasing.adjacent {i : ℕ} (hi : i < n) : Aligned (v i) (v (i + 1)) := by
  rcases lt_or_ge μ (D i) with hd | hd
  · exact h.forward e hi hd
  · exact (h.backward e hi ((h.dec _ hi).trans_le hd)).symm

/-- All values `v i`, `i ≤ n`, are positive multiples of `v 0`. -/
theorem Decreasing.aligned {i : ℕ} (hi : i ≤ n) : Aligned (v 0) (v i) := by
  induction i with
  | zero => exact .refl _
  | succ i ih => exact (ih (by omega)).trans (h.adjacent e hi)

end ManyBody.ThreeTerm

end

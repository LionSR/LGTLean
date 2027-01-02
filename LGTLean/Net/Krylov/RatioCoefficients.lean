/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.RatioLocality

/-!
# Balancing the central coefficients

Let X, Y denote the increasing and decreasing volume factors.
For a positive kernel vector z the raw ratio is
`r[i] = X[i+1] z[i+1] / (Y[i] z[i])`. The iteration works with
`q[i] r[i] / p[i]`. Its coupling strengths are local products.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

/-- Factorization of the absolute row entries, in their order along the row,
as `Y[i-1] Y[i], Y[i] p[i], X[i+1] q[i], X[i+1] X[i+2]`.
The two outer entries vanish at the respective boundaries. -/
structure RatioData (n : ℕ) where
  x : ℕ → ℝ
  y : ℕ → ℝ
  p : ℕ → ℝ
  q : ℕ → ℝ
  left : x 0 = 0
  right : y (n + 1) = 0
  xp : ∀ i, i ≤ n → 0 < x (i + 1)
  yp : ∀ i, i ≤ n → 0 < y i
  pp : ∀ i, i ≤ n → 0 < p i
  qp : ∀ i, i ≤ n → 0 < q i
  smallX : ∀ i, i < n → 16 * (x (i + 1) * q i) ≤ p (i + 1) * p i
  smallY : ∀ i, i < n → 16 * (y (i + 1) * p (i + 1)) ≤ q i * q (i + 1)

namespace RatioData

variable {n : ℕ} (D : RatioData n)

/-- The two dimensionless couplings. -/
def weights : Interaction n where
  a i := D.x i * D.q (i - 1) / (D.p i * D.p (i - 1))
  b i := D.y (i + 1) * D.p (min (i + 1) n) / (D.q i * D.q (min (i + 1) n))
  left := by simp [D.left]
  right := by simp [D.right]
  prev i hi := by
    cases i with
    | zero => simp [D.left]
    | succ i =>
      rw [Nat.add_sub_cancel]
      have hh : 0 < D.p (i + 1) * D.p i := mul_pos (D.pp _ hi) (D.pp _ (by omega))
      rw [← mul_div_assoc, div_le_iff₀ hh, one_mul]
      exact ⟨div_nonneg (mul_pos (D.xp _ (by omega)) (D.qp _ (by omega))).le hh.le,
        D.smallX i hi⟩
  next i hi := by
    rcases hi.eq_or_lt with rfl | ht
    · simp [D.right]
    have hh := mul_pos (D.qp _ ht.le) (D.qp (i + 1) ht)
    rw [min_eq_left ht, ← mul_div_assoc, div_le_iff₀ hh, one_mul]
    exact ⟨div_nonneg (mul_pos (D.yp _ ht) (D.pp (i + 1) ht)).le hh.le, D.smallY i ht⟩

/-- Undo the balancing. -/
def raw (u : ℕ → ℝ) (i : ℕ) := D.p i / D.q i * u i

theorem raw_pos {u : ℕ → ℝ} (h : Balanced n u) {i : ℕ} (hi : i ≤ n) :
    0 < D.raw u i := mul_pos (div_pos (D.pp _ hi) (D.qp _ hi)) (h _ hi).1

theorem raw_update (u : ℕ → ℝ) {i : ℕ} (hi : i ≤ n) :
    D.raw (D.weights.update u) i =
      (D.p i + D.x i * (D.raw u (i - 1))⁻¹) /
        (D.q i + D.y (i + 1) * D.raw u (min (i + 1) n)) := by
  have hp := D.pp _ hi
  have hq := D.qp _ hi
  have hn : D.p i * (1 + D.weights.a i * (u (i - 1))⁻¹) =
      D.p i + D.x i * (D.raw u (i - 1))⁻¹ := by
    simp only [raw, weights, mul_inv_rev, inv_div]
    have h := D.pp (i - 1) (by omega)
    rw [mul_add, mul_one]
    congr 1
    field_simp
  have hd : D.q i * (1 + D.weights.b i * u (min (i + 1) n)) =
      D.q i + D.y (i + 1) * D.raw u (min (i + 1) n) := by
    simp only [raw, weights]
    have h := D.qp _ (min_le_right (i + 1) n)
    field_simp
  rw [← hn, ← hd, raw, Interaction.update, Interaction.fraction, div_mul_div_comm]

theorem raw_injective {u v : ℕ → ℝ} {i : ℕ} (hi : i ≤ n) (h : D.raw u i = D.raw v i) :
    u i = v i := mul_left_cancel₀ (div_pos (D.pp _ hi) (D.qp _ hi)).ne' h

end RatioData

end ManyBody.FourTerm

end

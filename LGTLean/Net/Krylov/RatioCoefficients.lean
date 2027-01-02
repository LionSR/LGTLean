/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.RatioLocality

/-!
# Ratios of a four-term recurrence in normalized form

Let `X`, `Y`, `p`, `q` be real sequences, positive except for `X 0 = Y (n+1) = 0`, and consider the
equations

  `Y i Y (i-1) z (i-1) + Y i p i z i = X (i+1) q i z (i+1) + X (i+1) X (i+2) z (i+2)`,  `0 ≤ i ≤ n`.

For a positive solution `z` the numbers `r i = X (i+1) z (i+1) / (Y i z i)` satisfy the nonlinear
equation `r i = (p i + X i / r (i-1)) / (q i + Y (i+1) r (i+1))`. With `r i = p i / q i * u i` it
becomes

  `u i = (1 + a i / u (i-1)) / (1 + b i * u (i+1))`,

where `a i = X i q (i-1) / (p i p (i-1))` and `b i = Y (i+1) p (i+1) / (q i q (i+1))`. The
structure `RatioData` contains the four sequences and the conditions `a i ≤ 1/16`, `b i ≤ 1/16`,
under which this equation is solved by a contracting iteration.

## Main definitions

* `ManyBody.FourTerm.RatioData`: the coefficients.
* `ManyBody.FourTerm.RatioData.weights`: the numbers `a`, `b`, as an `Interaction n`.
* `ManyBody.FourTerm.RatioData.raw`: the passage from `u` to `r`.

## Main results

* `ManyBody.FourTerm.RatioData.raw_update`: the update of `u`, expressed for `r`.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

/-- Coefficients of the four-term equations
`Y i Y (i-1) z (i-1) + Y i p i z i = X (i+1) q i z (i+1) + X (i+1) X (i+2) z (i+2)`, `0 ≤ i ≤ n`.
All are positive except `X 0 = Y (n+1) = 0`, and the two outer terms are small compared with the
inner ones. -/
structure RatioData (n : ℕ) where
  /-- The factors `X i` of the terms on the right-hand side. -/
  x : ℕ → ℝ
  /-- The factors `Y i` of the terms on the left-hand side. -/
  y : ℕ → ℝ
  /-- The factors of the terms `Y i p i z i`. -/
  p : ℕ → ℝ
  /-- The factors of the terms `X (i+1) q i z (i+1)`. -/
  q : ℕ → ℝ
  /-- `X` vanishes at the left end. -/
  left : x 0 = 0
  /-- `Y` vanishes at the right end. -/
  right : y (n + 1) = 0
  /-- The numbers `X 1, …, X (n+1)` are positive. -/
  xp : ∀ i, i ≤ n → 0 < x (i + 1)
  /-- The numbers `Y 0, …, Y n` are positive. -/
  yp : ∀ i, i ≤ n → 0 < y i
  /-- The numbers `p i` are positive. -/
  pp : ∀ i, i ≤ n → 0 < p i
  /-- The numbers `q i` are positive. -/
  qp : ∀ i, i ≤ n → 0 < q i
  /-- The coefficient `X (i+1) q i / (p (i+1) p i)` is at most `1/16`. -/
  smallX : ∀ i, i < n → 16 * (x (i + 1) * q i) ≤ p (i + 1) * p i
  /-- The coefficient `Y (i+1) p (i+1) / (q i q (i+1))` is at most `1/16`. -/
  smallY : ∀ i, i < n → 16 * (y (i + 1) * p (i + 1)) ≤ q i * q (i + 1)

namespace RatioData

variable {n : ℕ} (D : RatioData n)

/-- The coefficients `a i = X i q (i-1) / (p i p (i-1))` and
`b i = Y (i+1) p (i+1) / (q i q (i+1))` of the normalized equation. -/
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

/-- The ratios `r i = p i / q i * u i` belonging to normalized ratios `u`. -/
def raw (u : ℕ → ℝ) (i : ℕ) := D.p i / D.q i * u i

theorem raw_pos {u : ℕ → ℝ} (h : Balanced n u) {i : ℕ} (hi : i ≤ n) :
    0 < D.raw u i := mul_pos (div_pos (D.pp _ hi) (D.qp _ hi)) (h _ hi).1

/-- If `u` is updated, the numbers `r = raw u` become
`(p i + X i / r (i-1)) / (q i + Y (i+1) r (i+1))`. -/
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

/-- The normalized ratio at a site is determined by the ratio `raw u` there. -/
theorem raw_injective {u v : ℕ → ℝ} {i : ℕ} (hi : i ≤ n) (h : D.raw u i = D.raw v i) :
    u i = v i := mul_left_cancel₀ (div_pos (D.pp _ hi) (D.qp _ hi)).ne' h

end RatioData

end ManyBody.FourTerm

end

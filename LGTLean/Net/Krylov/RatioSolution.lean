/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.RatioMonotonicity

/-!
# Strict log-concavity of positive solutions of a four-term recurrence

Let `D : RatioData n` consist of sequences `X, Y, p, q`, positive except for `X 0 = Y (n+1) = 0`,
with `16 X (i+1) q i ≤ p (i+1) p i` and `16 Y (i+1) p (i+1) ≤ q i q (i+1)`, and let
`z 0, …, z (n+1)` be a positive solution of

  `Y i Y (i-1) z (i-1) + Y i p i z i = X (i+1) q i z (i+1) + X (i+1) X (i+2) z (i+2)`,  `0 ≤ i ≤ n`

(`D.Fits z`). The normalized ratios `u i = (q i / p i) * X (i+1) z (i+1) / (Y i z i)` are then the
positive solution of the nonlinear equation `D.weights.Solves u`, which is the limit of an explicit
iteration.

If the coefficients of every two consecutive rows satisfy the polynomial inequalities `D.Regular`,
then for `i < n`

  `X (i+2) z i z (i+2) < X (i+1) z (i+1)²`  and  `Y i z i z (i+2) < Y (i+1) z (i+1)²`.

Since `Regular` implies `X (i+1) < X (i+2)` and `Y (i+1) < Y i`, this is stronger than
log-concavity. The inequalities for the ratios are preserved by the iteration; they pass to the
limit as weak inequalities, and one more application of the map makes them strict.

## Main definitions

* `ManyBody.FourTerm.RatioData.Fits`: positive solutions of the linear equations.
* `ManyBody.FourTerm.RatioData.balancedRatio`: their normalized ratios.

## Main results

* `ManyBody.FourTerm.RatioData.Fits.solves`: the equation for the normalized ratios.
* `ManyBody.FourTerm.RatioData.Fits.log_concave`: the strict inequalities.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace RatioData

variable {n : ℕ} {D : RatioData n} {u : ℕ → ℝ}

/-- Under `D.Regular`, every iterate satisfies the strict inequalities between consecutive
ratios. -/
theorem Regular.iterate (h : D.Regular) (k : ℕ) :
    D.Shape (· < ·) (D.raw (D.weights.iterate k)) := by
  induction k with
  | zero => exact h.start
  | succ k ih => exact h.step (D.weights.iterate_balanced k) ih.weak

/-- Under `D.Regular`, a positive solution of the normalized equation satisfies the weak
inequalities. -/
theorem Regular.limit (h : D.Regular) (hu : D.weights.Solves u) :
    D.Shape (· ≤ ·) (D.raw u) := by
  have ht (i : ℕ) (hi : i ≤ n) : Filter.Tendsto
      (fun k ↦ D.raw (D.weights.iterate k) i) Filter.atTop (nhds (D.raw u i)) :=
    (hu.tendsto hi).const_mul _
  intro i hi
  have ha := ht i hi.le
  have hb := ht (i + 1) hi
  have hs (k : ℕ) := (h.iterate k).weak i hi
  exact ⟨le_of_tendsto_of_tendsto' ha hb (fun k ↦ (hs k).1),
    le_of_tendsto_of_tendsto' (hb.const_mul _) (ha.const_mul _) (fun k ↦ (hs k).2.1),
    le_of_tendsto_of_tendsto' (hb.const_mul _) (ha.const_mul _) (fun k ↦ (hs k).2.2)⟩

/-- Under `D.Regular`, a positive solution of the normalized equation satisfies the strict
inequalities. -/
theorem Regular.strict (h : D.Regular) (hu : D.weights.Solves u) :
    D.Shape (· < ·) (D.raw u) := by
  intro i hi
  have he := h.step hu.balanced (h.limit hu) i hi
  simp only [raw, ← hu.eq _ hi.le, ← hu.eq (i + 1) hi] at he
  exact he

variable (D) (z : ℕ → ℝ)

/-- `z` is positive on `0, …, n + 1` and satisfies the four-term equations with coefficients `D`.
The term with `z (i-1)` is absent for `i = 0`, and the term with `z (i+2)` is absent for `i = n`. -/
structure Fits : Prop where
  /-- The solution is positive. -/
  pos : ∀ i, i ≤ n + 1 → 0 < z i
  /-- The equation in row `i`. -/
  equation : ∀ i, i ≤ n →
    (if i = 0 then 0 else D.y i * D.y (i - 1)) * z (i - 1) +
        D.y i * D.p i * z i =
      D.x (i + 1) * D.q i * z (i + 1) +
        (if i = n then 0 else D.x (i + 1) * D.x (i + 2)) * z (i + 2)

/-- The normalized ratio `(q i / p i) * X (i+1) z (i+1) / (Y i z i)`. -/
def balancedRatio (i : ℕ) :=
  D.q i / D.p i * (D.x (i + 1) * z (i + 1) / (D.y i * z i))

/-- The ratio belonging to the normalized one is `X (i+1) z (i+1) / (Y i z i)`. -/
theorem raw_ratio {i : ℕ} (hi : i ≤ n) :
    D.raw (D.balancedRatio z) i = D.x (i + 1) * z (i + 1) / (D.y i * z i) := by
  have hp := D.pp _ hi
  have hq := D.qp _ hi
  rw [raw, balancedRatio, ← mul_assoc, div_mul_div_comm, mul_comm (D.p i), div_self
    (mul_ne_zero hq.ne' hp.ne'), one_mul]

variable {D z}

namespace Fits

variable (h : D.Fits z)

include h

theorem pos_raw {i : ℕ} (hi : i ≤ n) : 0 < D.raw (D.balancedRatio z) i := by
  rw [raw_ratio _ _ hi]
  exact div_pos (mul_pos (D.xp _ hi) (h.pos _ (by omega)))
    (mul_pos (D.yp _ hi) (h.pos _ (by omega)))

/-- The left-hand side of the equation in row `i`, as the numerator of the ratio map times
`Y i z i`. -/
theorem before {i : ℕ} (hi : i ≤ n) :
    (D.p i + D.x i * (D.raw (D.balancedRatio z) (i - 1))⁻¹) * (D.y i * z i) =
      (if i = 0 then 0 else D.y i * D.y (i - 1)) * z (i - 1) + D.y i * D.p i * z i := by
  cases i with
  | zero => simp only [D.left, zero_mul, add_zero, ite_true, zero_add]; ring
  | succ i =>
    rw [Nat.add_sub_cancel, raw_ratio _ _ (show i ≤ n by omega), inv_div,
      ite_eq_right (Nat.succ_ne_zero i)]
    have hx := D.xp i (by omega)
    have hz := h.pos (i + 1) (by omega)
    field_simp
    ring

/-- The right-hand side of the equation in row `i`, as the denominator of the ratio map times
`X (i+1) z (i+1)`. -/
theorem after {i : ℕ} (hi : i ≤ n) :
    D.x (i + 1) * z (i + 1) * (D.q i +
        D.y (i + 1) * D.raw (D.balancedRatio z) (min (i + 1) n)) =
      D.x (i + 1) * D.q i * z (i + 1) +
        (if i = n then 0 else D.x (i + 1) * D.x (i + 2)) * z (i + 2) := by
  rcases hi.eq_or_lt with rfl | hi
  · simp only [D.right, zero_mul, add_zero, ite_true]; ring
  · rw [min_eq_left hi, raw_ratio _ _ (show i + 1 ≤ n from hi), ite_eq_right hi.ne]
    have hy := D.yp (i + 1) hi
    have hz := h.pos (i + 1) (by omega)
    field_simp

/-- The normalized ratios of a positive solution of the four-term equations solve the nonlinear
equation with coefficients `D.weights`. -/
theorem solves : D.weights.Solves (D.balancedRatio z) where
  pos i hi := by
    have hp := h.pos_raw hi
    rw [raw_ratio _ _ hi] at hp
    exact mul_pos (div_pos (D.qp _ hi) (D.pp _ hi)) hp
  eq i hi := by
    apply D.raw_injective hi
    rw [D.raw_update _ hi, raw_ratio _ _ hi]
    have hv : 0 ≤ D.y (i + 1) := by
      rcases hi.eq_or_lt with rfl | ht
      · exact D.right.ge
      · exact (D.yp _ ht).le
    rw [div_eq_div_iff (mul_pos (D.yp _ hi) (h.pos _ (by omega))).ne'
      (add_pos_of_pos_of_nonneg (D.qp _ hi)
        (mul_nonneg hv (h.pos_raw (min_le_right (i + 1) n)).le)).ne']
    exact (h.after hi).trans ((h.equation _ hi).symm.trans (h.before hi).symm)

/-- **Strict log-concavity.** If consecutive rows satisfy `D.Regular`, a positive solution
satisfies `X (i+2) z i z (i+2) < X (i+1) z (i+1)²` and `Y i z i z (i+2) < Y (i+1) z (i+1)²` for
`i < n`. -/
theorem log_concave (hd : D.Regular) {i : ℕ} (hi : i < n) :
    D.x (i + 2) * (z i * z (i + 2)) < D.x (i + 1) * z (i + 1) ^ 2 ∧
    D.y i * (z i * z (i + 2)) < D.y (i + 1) * z (i + 1) ^ 2 := by
  obtain ⟨-, ha, hb⟩ := hd.strict h.solves i hi
  rw [D.raw_ratio _ hi.le, D.raw_ratio _ (show i + 1 ≤ n from hi)] at ha hb
  have hx := D.xp i hi.le
  have hx' := D.xp (i + 1) hi
  have hy := D.yp i hi.le
  have hy' := D.yp (i + 1) hi
  have hz := h.pos i (by omega)
  have hz' := h.pos (i + 1) (by omega)
  field_simp at ha hb
  constructor <;> linarith only [ha, hb]

end Fits

end RatioData

end ManyBody.FourTerm

end

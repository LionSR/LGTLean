/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.RatioMonotonicity

/-!
# Log-concavity from bounds on two consecutive rows

Pass to the limit only in the closed inequalities. Applying
the update one more time gives strict inequalities for a solution
even when there is no uniform separation in the input data.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace RatioData

variable {n : ℕ} {D : RatioData n} {u : ℕ → ℝ}

theorem Regular.iterate (h : D.Regular) (k : ℕ) :
    D.Shape (· < ·) (D.raw (D.weights.iterate k)) := by
  induction k with
  | zero => exact h.start
  | succ k ih => exact h.step (D.weights.iterate_balanced k) ih.weak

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

theorem Regular.strict (h : D.Regular) (hu : D.weights.Solves u) :
    D.Shape (· < ·) (D.raw u) := by
  intro i hi
  have he := h.step hu.balanced (h.limit hu) i hi
  simp only [raw, ← hu.eq _ hi.le, ← hu.eq (i + 1) hi] at he
  exact he

variable (D) (z : ℕ → ℝ)

/-- A positive solution, with the boundary entries omitted. -/
structure Fits : Prop where
  pos : ∀ i, i ≤ n + 1 → 0 < z i
  equation : ∀ i, i ≤ n →
    (if i = 0 then 0 else D.y i * D.y (i - 1)) * z (i - 1) +
        D.y i * D.p i * z i =
      D.x (i + 1) * D.q i * z (i + 1) +
        (if i = n then 0 else D.x (i + 1) * D.x (i + 2)) * z (i + 2)

/-- Balanced adjacent ratio, with the more rapidly varying factors removed. -/
def balancedRatio (i : ℕ) :=
  D.q i / D.p i * (D.x (i + 1) * z (i + 1) / (D.y i * z i))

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

/-- The positive kernel has exactly the ratios computed by the local iteration. -/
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

/-- Quantitative log-concavity. Either volume ratio supplies a factor
strictly larger than one on the product of the neighbouring terms. -/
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

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.RatioSolution
import LGTLean.Net.Krylov.PositiveContinuants

/-!
# Reconstructing a positive vector from the balanced data

The smallness test on the ratio equation is stronger than
the local dominance needed for the exact continuants.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace RatioData

variable {n : ℕ} (D : RatioData n)

/-- The rectangular four-term equations with zero boundary entries. -/
def row (i : ℕ) : Row ℝ :=
  ⟨if i = 0 then 0 else D.y i * D.y (i - 1), D.y i * D.p i, D.x (i + 1) * D.q i,
    if i = n then 0 else D.x (i + 1) * D.x (i + 2)⟩

theorem inner_gap {i : ℕ} (hi : i < n) :
    D.y (i + 1) * D.x (i + 1) < D.q (i + 1) * D.p i := by
  have hx := D.xp i hi.le
  have hy := D.yp _ hi
  have hp := D.pp _ hi
  have hp' := D.pp i hi.le
  have hq := D.qp i hi.le
  have hm := mul_le_mul (D.smallX _ hi) (D.smallY _ hi) (by positivity) (by positivity)
  apply lt_of_mul_lt_mul_left _ (mul_pos hp hq).le
  have ht := mul_pos (mul_pos hp hq) (mul_pos hy hx)
  linarith only [ht, hm]

theorem dominates : Dominates D.row (n + 1) where
  a i hi := by
    simp only [row]
    split
    · exact le_rfl
    · exact (mul_pos (D.yp _ (by omega)) (D.yp _ (by omega))).le
  b i hi := mul_pos (D.yp _ (by omega)) (D.pp _ (by omega))
  c i hi := mul_pos (D.xp _ (by omega)) (D.qp _ (by omega))
  d i hi := by
    simp only [row]
    split
    · exact le_rfl
    · exact (mul_pos (D.xp i (by omega)) (D.xp (i + 1) (by omega))).le
  gap i hi := by
    simp only [row, Nat.succ_ne_zero, ite_false, show i ≠ n by omega, Nat.add_sub_cancel]
    have hh := mul_lt_mul_of_pos_right (D.inner_gap (i := i) (by omega))
      (mul_pos (D.yp i (by omega)) (D.xp (i + 1) (by omega)))
    linarith only [hh]

/-- Two three-component sweeps without a division. -/
def vector := coefficient D.row (n + 1)

theorem fits : D.Fits D.vector where
  pos := D.dominates.positive
  equation _ hi := ManyBody.FourTerm.equation _ _ (by simp [row]) (by simp [row])
    (Nat.lt_succ_of_le hi)

end RatioData

end ManyBody.FourTerm

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.RatioSolution
import LGTLean.Net.Krylov.PositiveContinuants

/-!
# Existence of a positive solution of the four-term equations

Let `D : RatioData n` be coefficients `X, Y, p, q`, positive except for `X 0 = Y (n+1) = 0`, with
`16 X (i+1) q i ≤ p (i+1) p i` and `16 Y (i+1) p (i+1) ≤ q i q (i+1)`. The `n + 1` equations

  `Y i Y (i-1) z (i-1) + Y i p i z i = X (i+1) q i z (i+1) + X (i+1) X (i+2) z (i+2)`

for `0 ≤ i ≤ n`, with `n + 2` unknowns, where the first term is absent for `i = 0` and the last one
for `i = n`, form a four-term system `D.row`. Its kernel vector `D.vector`, computed by two passes
over the rows without division, is strictly positive: the smallness conditions imply
`Y (i+1) X (i+1) < q (i+1) p i`, which is the criterion `Dominates` for positivity.

## Main definitions

* `ManyBody.FourTerm.RatioData.row`: the rows of the system.
* `ManyBody.FourTerm.RatioData.vector`: its kernel vector.

## Main results

* `ManyBody.FourTerm.RatioData.fits`: `D.vector` is a positive solution.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace RatioData

variable {n : ℕ} (D : RatioData n)

/-- The coefficients of the equation in row `i`, with the outer terms at the two ends set to
zero. -/
def row (i : ℕ) : Row ℝ :=
  ⟨if i = 0 then 0 else D.y i * D.y (i - 1), D.y i * D.p i, D.x (i + 1) * D.q i,
    if i = n then 0 else D.x (i + 1) * D.x (i + 2)⟩

/-- The inner coefficients of two consecutive rows dominate the outer ones. -/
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

/-- The rows satisfy the criterion for a positive kernel vector. -/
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

/-- The kernel vector of the system, computed by two passes over the rows without division. -/
def vector := coefficient D.row (n + 1)

/-- The vector `D.vector` is positive and solves the four-term equations. -/
theorem fits : D.Fits D.vector where
  pos := D.dominates.positive
  equation _ hi := ManyBody.FourTerm.equation _ _ (by simp [row]) (by simp [row])
    (Nat.lt_succ_of_le hi)

end RatioData

end ManyBody.FourTerm

end

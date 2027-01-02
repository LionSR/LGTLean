/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.RegularRatios
import LGTLean.Models.SU3Vertex.AlternatingKernel

/-!
# Strong log-concavity of the integer zero mode

The inequalities are on the naive ket coefficients themselves.
The nonorthogonality of the kets is important when interpreting
the resulting localization estimates.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.FourTerm

/-- The positive integer coefficients of `ground`, viewed over ℝ. -/
def amplitude (i : ℕ) : ℝ := Q.groundMagnitude (n + 1) t i

theorem amplitude_pos {i : ℕ} (hi : i ≤ n + 1) : 0 < Q.amplitude n t i :=
  Int.cast_pos.mpr (Q.groundMagnitude_pos _ _ hi)

theorem amplitude_equation {i : ℕ} (hi : i ≤ n) :
    let u := Q.zeroRow n t i (R := ℝ)
    u.a * Q.amplitude n t (i - 1) + u.b * Q.amplitude n t i =
      u.c * Q.amplitude n t (i + 1) + u.d * Q.amplitude n t (i + 2) := by
  have h := congrArg (Int.castRingHom ℝ) (equation (Q.zeroRow n t (R := ℤ)) (n + 1)
    (Q.row_left n t) (Q.row_right n t) (Nat.lt_succ_of_le hi))
  simp only [map_add, map_mul, map_row_a, map_row_b, map_row_c, map_row_d, Int.coe_castRingHom] at h
  exact h

theorem amplitude_fits : (Q.ratioData n t).Fits (Q.amplitude n t) where
  pos _ := Q.amplitude_pos n t
  equation i hi := by
    have h := Q.amplitude_equation n t hi
    simp only [zeroRow, innerSlot, outerSlot] at h
    have he : n + 1 - i = n - i + 1 := by omega
    by_cases hz : i = 0
    · simp only [ratioData, volAt, ratioP, ratioQ, ite_eq_left hz, he, rise_succ]
      simpa only [hz, ite_true] using h
    · simp only [ratioData, volAt, ratioP, ratioQ, ite_eq_right hz, he,
        show n + 1 - (i - 1) = n - i + 1 + 1 by omega, rise_succ]
      simpa only [hz, ite_false] using h

/-- **Quantitative log-concavity for every chain** of dimension at least two.
Both volume ratios strengthen the comparison with the geometric mean. -/
theorem amplitude_volume {i : ℕ} (hi : i < n) :
    volAt Q.x (i + 2) * (Q.amplitude n t i * Q.amplitude n t (i + 2)) <
      volAt Q.x (i + 1) * (Q.amplitude n t (i + 1)) ^ 2 ∧
    volAt Q.y (n - i + 1) * (Q.amplitude n t i * Q.amplitude n t (i + 2)) <
      volAt Q.y (n - i) * (Q.amplitude n t (i + 1)) ^ 2 := by
  simpa only [ratioData, show n + 1 - i = n - i + 1 by omega, Nat.add_sub_add_right]
    using (Q.amplitude_fits n t).log_concave (Q.ratios_regular n t) hi

/-- Strict log-concavity in the original ket basis, up to the alternating sign. -/
theorem amplitude_log_concave {i : ℕ} (hi : i < n) :
    Q.amplitude n t i * Q.amplitude n t (i + 2) < (Q.amplitude n t (i + 1)) ^ 2 := by
  have h : volAt Q.x (i + 1) < volAt Q.x (i + 2) := by
    simp only [volAt, rise_succ]
    exact Ratios.volume_grows _
  apply lt_of_mul_lt_mul_left _ (volAt_pos Q.x (Nat.succ_pos i)).le
  exact (mul_le_mul_of_nonneg_right h.le
    (mul_pos (Q.amplitude_pos _ _ (by omega)) (Q.amplitude_pos _ _ (by omega))).le).trans_lt
    (Q.amplitude_volume n t hi).1

end LGT.SU3Vertex.LoopChart.LoopChain

end

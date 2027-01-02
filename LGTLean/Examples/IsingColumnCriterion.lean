/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingExitThreshold
import LGTLean.Examples.IsingGaugeWeakElectric

/-!
# An explicit range of the dual Ising criterion

In the two-dimensional `ℤ₂` problem, write `b = 2 |β|`. On a column of physical length
`2 (R + 1)`, the sum in the finite criterion is at most
`4 a/b + 8 a/(m + 1) + 2 exp(-2 b R)` for mesh `1/(m + 1)`. Thus `4 a < b` suffices,
since only a uniform bound below one is needed. This is an application of the finite-set
test of Duminil-Copin and Tassion, arXiv:1502.03050, Section 2, to the normalization of
`docs/conjectures/z2_phase_diagram.md`, Section 1.
-/

open Filter

noncomputable section

namespace LGT.GroupElement

open Ising

private theorem column_space_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (m : ℕ) :
    8 * Real.tanh (a / (m + 1)) / (1 - stepTime b m) ≤
      4 * a / b + 8 * a / (m + 1) := by
  let r := 2 * (b / (m + 1))
  have hr : 0 < r := by unfold r; positivity
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have h : r / (r + 1) ≤ 1 - stepTime b m := by
    change r / (r + 1) ≤ 1 - Real.exp (-r)
    rw [Real.exp_neg, ← one_div]
    have h₁ := one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp r)
    linarith [show r / (r + 1) + 1 / (r + 1) = 1 by
      rw [← add_div, div_self (by positivity)]]
  calc
    _ ≤ 8 * (a / (m + 1)) / (r / (r + 1)) :=
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (tanh_le_self (div_nonneg ha hm.le)) (by norm_num))
        (sub_nonneg.mpr (stepTime_lt_one hb m).le)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) h)
    _ = _ := by unfold r; field_simp; ring

private theorem column_time_le {b : ℝ} (hb : 0 < b) (R m : ℕ) :
    stepTime b m ^ ((R + 1) * (m + 1) - 1) ≤ Real.exp (-(2 * b * R)) := by
  have hn : R * (m + 1) ≤ (R + 1) * (m + 1) - 1 := by
    rw [Nat.add_mul]
    omega
  refine (pow_le_pow_of_le_one (stepTime_pos b m).le (stepTime_lt_one hb m).le hn).trans_eq ?_
  rw [stepTime, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  field_simp

/-- The exit weight from the centre of one column at mesh `1/(m+1)`.
This is the quantitative estimate for the test of arXiv:1502.03050, Section 2,
on the dual lattice in two space dimensions. -/
theorem exitWeight_stepPlane_column_le {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (R m : ℕ) :
    let b := -(2 * β)
    let N := 2 * (R + 1) * (m + 1)
    exitWeight (sides 3 N) (stepPlane a β m) (column N)
      (columnPoint N ((R + 1) * (m + 1))) ≤
        4 * a / b + 8 * a / (m + 1) + 2 * Real.exp (-(2 * b * R)) := by
  intro b N
  have hb : 0 < b := by unfold b; linarith
  have hy : 0 ≤ a / ((m : ℝ) + 1) := by positivity
  rw [stepPlane_eq]
  refine (exitWeight_column_le (u := Real.tanh (a / (m + 1))) (w := stepTime b m)
    (tanh_nonneg hy) (Real.tanh_lt_one _).le (stepTime_pos _ m).le (stepTime_lt_one hb m)
    rfl (fun _ ↦ rfl) (by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
    (by unfold N; rw [mul_assoc])).trans ?_
  exact add_le_add (column_space_le ha hb m)
    (mul_le_mul_of_nonneg_left (column_time_le hb R m) (by norm_num))

/-- The finite criterion of `docs/conjectures/z2_phase_diagram.md` holds if `2 a < |β|`.
The spatial exit weight tends to at most `2 a / |β|`. -/
theorem hasFiniteCriterion_of_two_mul_lt {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0)
    (hab : 2 * a < |β|) : HasFiniteCriterion a β := by
  let b := -(2 * β)
  have hb : 0 < b := by unfold b; linarith
  rw [abs_of_neg hβ] at hab
  have hlt : 4 * a / b < 1 := by rw [div_lt_iff₀ hb]; unfold b; linarith
  let δ := (1 - 4 * a / b) / 3
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨R, hR⟩ := exists_nat_gt ((2 / δ) / (2 * b))
  have hend : 2 * Real.exp (-(2 * b * R)) ≤ δ := by
    rw [div_lt_iff₀ (by positivity), div_lt_iff₀ hδ] at hR
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * b * R)) hδ.le]
  refine hasFiniteCriterion_of_exitWeight_le ha hβ (l := 3) (T := 2 * (R + 1))
    (q := 4 * a / b + 2 * δ) (by unfold δ; linarith) (Eventually.frequently ?_)
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (8 * a / δ)
  filter_upwards [eventually_ge_atTop m₀] with m hm
  have hmesh : 8 * a / (m + 1) ≤ δ := by
    rw [div_lt_iff₀ hδ] at hm₀
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hm) hδ.le]
  let k := (R + 1) * (m + 1)
  have hk : 0 < k := by unfold k; positivity
  have hN : 2 * (R + 1) * (m + 1) = 2 * k := mul_assoc _ _ _
  refine ⟨column _, disjoint_column, columnPoint _ k, columnPoint_mem hk (by omega),
    (exitWeight_stepPlane_column_le ha hβ R m).trans ?_⟩
  change 4 * a / b + 8 * a / (m + 1) + 2 * Real.exp (-(2 * b * R)) ≤ _
  linarith

end LGT.GroupElement

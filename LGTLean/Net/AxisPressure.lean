/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AxisComparison

/-!
# The pressure of the quantum Potts model on the two coupling axes

Let `K` be a finite commutative group and `Z_M(a, b) = tr e^{M H}` the trace without twists of the
quantum Potts model on `(ℤ/M)²` with spins in `K`, with the spatial coupling `a` and the single-site
coupling `b`. `LGT.SpaceTime.cellPressure K M a b` is `log Z_M(a, b) / M³`. This file shows, for
large `M`,

`|log Z_M(a, b) - p M³ - log z| ≤ e^{-M / 64}`

in the two cases where the model has a single term: `a = 0`, `b ≥ 1` with `p = b`, `z = 1`, and
`b = 0`, `a ≥ 1` with `p = 2 a`, `z = |K|`. The number `z` is the number of the ground states. On
the first axis the largest eigenvalue of `H` is `b M²` and is simple, on the second it is `2 a M²`
with the `|K|` constant configurations as eigenvectors.

## Main definitions

* `LGT.SpaceTime.AxisEstimate K a b p z`: the estimate above for all sufficiently large `M`.

## Main results

* `LGT.SpaceTime.axisEstimate_site`, `LGT.SpaceTime.axisEstimate_bond`: the two axes.
* `LGT.SpaceTime.AxisEstimate.tendsto`: the pressure tends to `p`.
-/

open Filter Topology Finset Matrix
open scoped Matrix.Norms.Operator

noncomputable section

namespace LGT.SpaceTime

open PottsTrace

variable {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]

/-- For `0 < c < d`, `C M^p e^{-M / c} ≤ e^{-M / d}` for all large `M`. -/
theorem eventually_exp_div_le {c d : ℝ} (hc : 0 < c) (h : c < d) (C : ℝ) (p : ℕ) :
    ∀ᶠ M : ℕ in atTop, C * (M : ℝ) ^ p * Real.exp (-(M : ℝ) / c) ≤
      Real.exp (-(M : ℝ) / d) := by
  filter_upwards [eventually_mul_pow_le (one_div_lt_one_div_of_lt hc h) C p] with M hM
  simpa only [one_div, ← div_eq_inv_mul, neg_div] using hM

/-- For `0 < c < d`, `C e^{-M / c} ≤ e^{-M / d}` for all large `M`. -/
theorem eventually_exp_const_le {c d : ℝ} (hc : 0 < c) (h : c < d) (C : ℝ) :
    ∀ᶠ M : ℕ in atTop, C * Real.exp (-(M : ℝ) / c) ≤ Real.exp (-(M : ℝ) / d) := by
  simpa only [pow_zero, mul_one] using eventually_exp_div_le hc h C 0

/-- For `c, x > 0`, `e^{-M / c} ≤ x` for all large `M`. -/
theorem eventually_exp_small {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    ∀ᶠ M : ℕ in atTop, Real.exp (-(M : ℝ) / c) ≤ x := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (-(Real.log x * c)))] with M h
  rw [← Real.le_log_iff_exp_le hx, div_le_iff₀ hc]
  linarith

private theorem axis_log_bound {Z A z δ : ℝ} (hZ : 0 < Z) (hz : 0 < z)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 4)
    (h : |Real.exp (-A) * Z - z| ≤ z * (Real.exp δ - 1)) :
    |Real.log Z - A - Real.log z| ≤ 4 * δ := by
  have he : Real.exp δ - 1 ≤ 2 * δ := by
    have h1 := Real.abs_exp_sub_one_le (x := δ) (by rw [abs_of_nonneg hδ]; linarith)
    rw [abs_of_nonneg hδ] at h1
    exact (abs_le.mp h1).2
  have h1 : |1 - Real.exp (Real.log Z - A - Real.log z)| ≤ 2 * δ := by
    rw [Real.exp_sub, Real.exp_log hz, sub_eq_add_neg (Real.log Z) A, Real.exp_add,
    Real.exp_log hZ, mul_comm Z,
      abs_sub_comm, div_sub' hz.ne', mul_one, abs_div, abs_of_pos hz,
    div_le_iff₀ hz, mul_comm (2 * δ)]
    exact h.trans (mul_le_mul_of_nonneg_left he hz.le)
  exact (abs_le_of_abs_one_sub_exp (by linarith : 2 * δ ≤ 1 / 2) h1).trans_eq (by ring)

private theorem normalized_sum {X : Type*} [Fintype X] [DecidableEq X] {H : Matrix X X ℝ}
    (hH : H.IsHermitian) (M s : ℝ) :
    ∑ i, Real.exp (M * (hH.eigenvalues i - s)) =
      Real.exp (-(M * s)) * (NormedSpace.exp (M • H)).trace := by
  rw [hH.trace_exp_smul, mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [← Real.exp_add]; congr 1; ring

/-- For all large `M`, the trace `Z_M(a, b)` without twists satisfies
`|log Z_M(a, b) - p M³ - log z| ≤ e^{-M / 64}`. -/
def AxisEstimate (K : Type*) [CommGroup K] [Fintype K] [DecidableEq K]
    (a b p z : ℝ) : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ [NeZero M],
    |(M : ℝ) ^ 3 * (cellPressure K M a b - p) - Real.log z| ≤ Real.exp (-(M : ℝ) / 64)

private theorem eventually_axis_error {s : ℝ} (hs : 1 ≤ s) (C : ℝ) :
    ∀ᶠ M : ℕ in atTop, 4 * ((M : ℝ) ^ 2 * (C * Real.exp (-(M * s)))) ≤
      Real.exp (-(M : ℝ) / 64) := by
  filter_upwards [eventually_mul_pow_le (show 1 / 64 < s by linarith) (4 * C) 2] with M h
  convert h using 1 <;> ring_nf

/-- Without the spatial coupling, `a = 0`, and for `b ≥ 1`: the pressure is `b` and the ground state
is unique. -/
theorem axisEstimate_site (K : Type*) [CommGroup K] [Fintype K] [DecidableEq K]
    {b : ℝ} (hb : 1 ≤ b) : AxisEstimate K 0 b b 1 := by
  filter_upwards [eventually_axis_error hb (Fintype.card K),
    eventually_exp_small (by norm_num : (0 : ℝ) < 64) zero_lt_one] with M he h1 inst
  have hA := (isHermitian_siteSum (d := 2) (M := M) (K := K)).smul (IsSelfAdjoint.all b)
  have h := abs_sum_exp_siteSum_sub_one_le (by linarith : 0 < b) hA (k := 1) le_rfl
  rw [Nat.cast_one, one_mul, normalized_sum hA] at h
  have hZ : 0 < (NormedSpace.exp ((M : ℝ) • b • siteSum (Fin 2 → ZMod M) K)).trace :=
    (hA.smul (IsSelfAdjoint.all _)).trace_exp_pos
  rw [cellPressure_eq, pottsMatrix, zero_smul, zero_add, mul_sub,
    mul_div_cancel₀ _ (pow_ne_zero 3 (Nat.cast_ne_zero.mpr inst.ne)),
    show (M : ℝ) ^ 3 * b = M * (b * M ^ 2) by ring]
  refine le_trans ?_ he
  apply axis_log_bound hZ zero_lt_one (by positivity) (by linarith only [he, h1])
  rwa [one_mul]

/-- Without the single-site coupling, `b = 0`, and for `a ≥ 1`: the pressure is `2 a` and there are
`|K|` ground states. -/
theorem axisEstimate_bond (K : Type*) [CommGroup K] [Fintype K] [DecidableEq K]
    {a : ℝ} (ha : 1 ≤ a) : AxisEstimate K a 0 (2 * a) (Fintype.card K) := by
  filter_upwards [eventually_axis_error ha (2 * Fintype.card K),
    eventually_exp_small (by norm_num : (0 : ℝ) < 64) zero_lt_one] with M he h1 inst
  have hA := (isHermitian_bondMatrix (M := M) (1 : Fin 2 → K)).smul (IsSelfAdjoint.all a)
  have h := abs_sum_exp_bondMatrix_sub_le (by linarith : 0 < a) hA (k := 1) le_rfl
  rw [Nat.cast_one, one_mul, normalized_sum hA] at h
  push_cast at h
  have hZ : 0 < (NormedSpace.exp ((M : ℝ) • a • bondMatrix (M := M) (1 : Fin 2 → K))).trace :=
    (hA.smul (IsSelfAdjoint.all _)).trace_exp_pos
  rw [cellPressure_eq, pottsMatrix, zero_smul, add_zero, mul_sub,
    mul_div_cancel₀ _ (pow_ne_zero 3 (Nat.cast_ne_zero.mpr inst.ne)),
    show (M : ℝ) ^ 3 * (2 * a) = M * (a * (M ^ 2 * 2)) by ring]
  refine le_trans ?_ he
  apply axis_log_bound hZ (by positivity) (by positivity) (by linarith only [he, h1])
  rw [show (M : ℝ) ^ 2 * (2 * Fintype.card K * Real.exp (-(M * a))) =
    M ^ 2 * 2 * (Fintype.card K * Real.exp (-(M * a))) by ring]
  exact h

/-- Under `AxisEstimate K a b p z` the pressure `log Z_M / M³` tends to `p` along every sequence of
sizes that tends to infinity. -/
theorem AxisEstimate.tendsto {a b p z : ℝ} (h : AxisEstimate K a b p z)
    {L : ℕ → ℕ} [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop) :
    Tendsto (fun n ↦ cellPressure K (L n) a b) atTop (𝓝 p) := by
  have ht := (tendsto_const_nhds (x := 1 + |Real.log z|)).div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hL)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε), hL.eventually h,
    hL.eventually (eventually_exp_small (by norm_num : (0 : ℝ) < 64) zero_lt_one)]
    with n hn he h1
  have hm : 1 ≤ (L n : ℝ) := by exact_mod_cast NeZero.one_le (n := L n)
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ hn
  rw [Function.comp_apply, le_div_iff₀ (by linarith : (0 : ℝ) < L n), mul_comm]
  refine (mul_le_mul_of_nonneg_right (le_self_pow₀ hm (by decide : 3 ≠ 0))
    (abs_nonneg _)).trans ?_
  rw [← abs_of_nonneg (by positivity : 0 ≤ (L n : ℝ) ^ 3), ← abs_mul]
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (he.trans h1))

end LGT.SpaceTime

end

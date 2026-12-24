/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.Coefficients
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Power series in a commutator

For an element `S` of a complex Banach algebra let `ad S = [S, ·]`. This file proves
`e^{ad S} X = e^S X e^{-S}` and the absolute convergence of the power series of
`LGTLean.Net.SchriefferWolff.Coefficients` at `ad S` for `‖S‖ ≤ 1 / 2`, where the powers of `ad S`
are contractions. The equation behind the Schrieffer–Wolff transformation is in
`LGTLean.Net.SchriefferWolff.ClosedDerivation`.

The file states no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, `tanhS`, `transformed1`, `Seq1` and `Sseries` (lines 899–957), `Heff` (line
981). The source divides
by the superoperators `sinh (ad S)` and `cosh (ad S)`; the proof here multiplies convergent
series only.

## Main definitions

* `ManyBody.adMap` — `[S, ·]` as a bounded linear map.

## Main results

* `ManyBody.exp_adMap_apply` — `e^{ad S} X = e^S X e^{-S}`.
* `ManyBody.hasSum_evalSeries_adMap`, `ManyBody.norm_evalSeries_adMap_le` — a power series at
  `ad S`.
-/

open PowerSeries Finset
open scoped Nat

namespace ManyBody

/-! ### Absolute convergence of the series -/

theorem isAbsSummable_cothSeries : IsAbsSummable cothSeries := by
  simpa [IsAbsSummable, cothSeries] using summable_abs_cothCoeff

theorem isAbsSummable_tanhSeries : IsAbsSummable tanhSeries := by
  simpa [IsAbsSummable, tanhSeries] using summable_abs_tanhCoeff

private theorem summable_inv_factorial : Summable fun n : ℕ ↦ (n ! : ℝ)⁻¹ := by
  simpa using Real.summable_pow_div_factorial 1

theorem isAbsSummable_coshSeries : IsAbsSummable coshSeries := by
  refine summable_inv_factorial.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_
  rw [coshSeries, coeff_mk]
  split_ifs <;> simp

theorem isAbsSummable_sinhSeries : IsAbsSummable sinhSeries := by
  refine summable_inv_factorial.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_
  rw [sinhSeries, coeff_mk]
  split_ifs <;> simp

theorem isAbsSummable_exp : IsAbsSummable (exp ℝ) := by
  refine summable_inv_factorial.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_
  simp [coeff_exp]

private theorem isAbsSummable_of_eq_zero {f : ℝ⟦X⟧} (h : ∀ n, 1 < n → coeff n f = 0) :
    IsAbsSummable f :=
  summable_of_ne_finset_zero (s := range 2) fun n hn ↦ by
    rw [h n (by simpa [Nat.lt_iff_add_one_le] using hn), abs_zero]

theorem isAbsSummable_X : IsAbsSummable (X : ℝ⟦X⟧) :=
  isAbsSummable_of_eq_zero fun n hn ↦ by simp [coeff_X, hn.ne']

theorem isAbsSummable_one : IsAbsSummable (1 : ℝ⟦X⟧) :=
  isAbsSummable_of_eq_zero fun n hn ↦ by simp [coeff_one, (Nat.zero_lt_of_lt hn).ne']

section Eval

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] (T : B)

theorem evalSeries_X : evalSeries X T = T := by
  rw [evalSeries, tsum_eq_single 1 fun n hn ↦ by simp [coeff_X, hn]]
  simp

theorem evalSeries_one : evalSeries 1 T = 1 := by
  rw [evalSeries, tsum_eq_single 0 fun n hn ↦ by simp [coeff_one, hn]]
  simp

theorem evalSeries_exp : evalSeries (exp ℝ) T = NormedSpace.exp T := by
  rw [NormedSpace.exp_eq_tsum ℂ, evalSeries]
  refine tsum_congr fun n ↦ ?_
  simp [coeff_exp]

end Eval

/-! ### The commutator as a bounded linear map -/

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The commutator `[S, ·]`. Source: arXiv:1105.0675, lines 876–877 (the superoperator `Ŷ`). -/
noncomputable def adMap (S : A) : A →L[ℂ] A :=
  ContinuousLinearMap.mul ℂ A S - (ContinuousLinearMap.mul ℂ A).flip S

theorem adMap_apply (S X : A) : adMap S X = ⁅S, X⁆ := rfl

omit [NormedAlgebra ℂ A] in
theorem norm_lie_le (X Y : A) : ‖⁅X, Y⁆‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  rw [Ring.lie_def]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq ?_)
  ring

theorem norm_adMap_le (S : A) : ‖adMap S‖ ≤ 2 * ‖S‖ :=
  (adMap S).opNorm_le_bound (by positivity) fun X ↦ norm_lie_le S X

theorem norm_adMap_pow_apply_le {S : A} (h : ‖S‖ ≤ 1 / 2) (n : ℕ) (X : A) :
    ‖(adMap S ^ n) X‖ ≤ ‖X‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    refine ((adMap S).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans ih)
    exact (norm_adMap_le S).trans (by linarith)

theorem norm_adMap_pow_le {S : A} (h : ‖S‖ ≤ 1 / 2) (n : ℕ) : ‖adMap S ^ n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦ by
    rw [one_mul]
    exact norm_adMap_pow_apply_le h n X

variable [CompleteSpace A]

/-- If the powers of `M` act on `X` as those of `u` act on `v` through `g`, so do the
exponentials. -/
private theorem exp_apply_of_pow {M : A →L[ℂ] A} {u X : A} (g : A →L[ℂ] A)
    (h : ∀ n, (M ^ n) X = g (u ^ n)) : NormedSpace.exp M X = g (NormedSpace.exp u) := by
  have h1 := (ContinuousLinearMap.apply ℂ A X).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M)
  have h2 := g.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) u)
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  rw [map_smul, map_smul, ← h]
  rfl

private theorem exp_mul_apply (S X : A) :
    NormedSpace.exp (ContinuousLinearMap.mul ℂ A S) X = NormedSpace.exp S * X := by
  refine exp_apply_of_pow ((ContinuousLinearMap.mul ℂ A).flip X) fun n ↦ ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']
    exact (mul_assoc _ _ _).symm

private theorem exp_flip_apply (S X : A) :
    NormedSpace.exp ((ContinuousLinearMap.mul ℂ A).flip S) X = X * NormedSpace.exp S := by
  refine exp_apply_of_pow (ContinuousLinearMap.mul ℂ A X) fun n ↦ ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ]
    exact mul_assoc _ _ _

/-- `e^{ad S} X = e^S X e^{-S}`. Source: arXiv:1105.0675, `transformed`, line 887. -/
theorem exp_adMap_apply (S X : A) :
    NormedSpace.exp (adMap S) X = NormedSpace.exp S * X * NormedSpace.exp (-S) := by
  have h1 : adMap S =
      ContinuousLinearMap.mul ℂ A S + (ContinuousLinearMap.mul ℂ A).flip (-S) := by
    rw [adMap, map_neg, sub_eq_add_neg]
  have h2 : Commute (ContinuousLinearMap.mul ℂ A S)
      ((ContinuousLinearMap.mul ℂ A).flip (-S)) := by
    ext Y
    exact (mul_assoc _ _ _).symm
  let _ : NormedAlgebra ℚ (A →L[ℂ] A) := NormedAlgebra.restrictScalars ℚ ℂ (A →L[ℂ] A)
  rw [h1, NormedSpace.exp_add_of_commute h2, mul_apply_eq_comp,
    exp_mul_apply, exp_flip_apply, mul_assoc]

/-- The value of a power series at `ad S`, applied to an element. -/
theorem hasSum_evalSeries_adMap {S : A} (h : ‖S‖ ≤ 1 / 2) {f : ℝ⟦X⟧} (hf : IsAbsSummable f)
    (Y : A) :
    HasSum (fun n ↦ ((coeff n f : ℝ) : ℂ) • (adMap S ^ n) Y) (evalSeries f (adMap S) Y) :=
  (ContinuousLinearMap.apply ℂ A Y).hasSum
    (summable_norm_evalSeries (norm_adMap_pow_le h) hf).of_norm.hasSum

/-- `‖f(ad S) Y‖ ≤ (Σ_n |f_n|) ‖Y‖` for `‖S‖ ≤ 1 / 2`. -/
theorem norm_evalSeries_adMap_le {S : A} (h : ‖S‖ ≤ 1 / 2) {f : ℝ⟦X⟧} (hf : IsAbsSummable f)
    (Y : A) : ‖evalSeries f (adMap S) Y‖ ≤ (∑' n, |coeff n f|) * ‖Y‖ := by
  rw [← (hasSum_evalSeries_adMap h hf Y).tsum_eq]
  refine tsum_of_norm_bounded (hf.hasSum.mul_right ‖Y‖) fun n ↦ ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  exact norm_adMap_pow_apply_le h n Y

end ManyBody

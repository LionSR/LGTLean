/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The Taylor coefficients of `x coth x` and `tanh (x / 2)`, and power series in an operator

The Schrieffer–Wolff series is built from the Taylor coefficients of
`x coth x = Σ_n a_n xⁿ`, `a_n = 2ⁿ B_n / n!` for even `n`, and
`tanh (x / 2) = Σ_n b_n xⁿ`, `b_n = 2 (2ⁿ⁺¹ - 1) B_{n+1} / (n + 1)!` for odd `n`, with the
Bernoulli numbers `B_n`. This file proves

* the identities `(x coth x) (sinh x / x) = cosh x`, `tanh (x / 2) sinh x = cosh x - 1` and
  `tanh (x / 2) (cosh x + 1) = sinh x` between formal power series;
* `|a_n| ≤ 3 · 3⁻ⁿ` and `|b_n| ≤ 2 · 3⁻ⁿ` for `n ≥ 1`, from the values `ζ(2 k)`, and hence
  `Σ_n |a_n| ≤ 3 / 2` and `Σ_n |b_n| ≤ 5 / 8`;
* the values `a_0 = 1`, `a_2 = 1 / 3`, `a_4 = -1 / 45`, `b_1 = 1 / 2`, `b_3 = -1 / 24`.

A formal power series with real coefficients is evaluated at an element `T` of a complex Banach
algebra by `ManyBody.evalSeries`, multiplicatively where the series converge absolutely.

The file states no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, `coth` (line 961), `tanh` (line 988) and the table `fig:ab` (line 1048).

## Main definitions

* `ManyBody.cothCoeff`, `ManyBody.tanhCoeff` — `a_n` and `b_n`.
* `ManyBody.evalSeries` — evaluation of a power series in a Banach algebra.
-/

open PowerSeries Finset
open scoped Nat

namespace ManyBody

/-! ### The coefficients -/

/-- The Taylor coefficients of `x coth x`: `a_n = 2ⁿ B_n / n!` for even `n`, and zero for odd
`n`. Source: arXiv:1105.0675, `coth`, line 961. -/
noncomputable def cothCoeff (n : ℕ) : ℝ :=
  if Even n then 2 ^ n * (bernoulli n : ℝ) / n ! else 0

/-- The Taylor coefficients of `tanh (x / 2)`: `b_n = 2 (2ⁿ⁺¹ - 1) B_{n+1} / (n + 1)!` for odd
`n`, and zero for even `n`. Source: arXiv:1105.0675, `tanh`, line 988. -/
noncomputable def tanhCoeff (n : ℕ) : ℝ :=
  if Odd n then 2 * (2 ^ (n + 1) - 1) * (bernoulli (n + 1) : ℝ) / (n + 1)! else 0

/-- The power series of `x coth x`. -/
noncomputable def cothSeries : ℝ⟦X⟧ := .mk cothCoeff

/-- The power series of `tanh (x / 2)`. -/
noncomputable def tanhSeries : ℝ⟦X⟧ := .mk tanhCoeff

/-- The power series of `cosh x`. -/
noncomputable def coshSeries : ℝ⟦X⟧ := .mk fun n ↦ if Even n then (n ! : ℝ)⁻¹ else 0

/-- The power series of `sinh x`. -/
noncomputable def sinhSeries : ℝ⟦X⟧ := .mk fun n ↦ if Even n then 0 else (n ! : ℝ)⁻¹

/-- The power series of `sinh x / x`. -/
noncomputable def sinhcSeries : ℝ⟦X⟧ := .mk fun n ↦ if Even n then ((n + 1)! : ℝ)⁻¹ else 0

theorem coshSeries_add_sinhSeries : coshSeries + sinhSeries = exp ℝ := by
  ext n
  by_cases h : Even n <;> simp [coshSeries, sinhSeries, coeff_exp, h]

theorem coshSeries_sub_sinhSeries : coshSeries - sinhSeries = evalNegHom (exp ℝ) := by
  ext n
  rw [evalNegHom, coeff_rescale]
  by_cases h : Even n
  · simp [coshSeries, sinhSeries, coeff_exp, h]
  · simp [coshSeries, sinhSeries, coeff_exp, h, (Nat.not_even_iff_odd.mp h).neg_one_pow]

theorem X_mul_sinhcSeries : X * sinhcSeries = sinhSeries := by
  ext n
  cases n with
  | zero => simp [sinhSeries]
  | succ n =>
    rw [coeff_succ_X_mul, sinhcSeries, sinhSeries, coeff_mk, coeff_mk]
    by_cases h : Even n <;> simp [h, Nat.even_add_one]

private theorem two_ne : (2 : ℝ⟦X⟧) ≠ 0 := fun h ↦ by
  have h1 := congrArg (coeff 0) h
  rw [show (2 : ℝ⟦X⟧) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm, coeff_C] at h1
  simp at h1

private theorem exp_sq : (exp ℝ) ^ 2 = rescale (2 : ℝ) (exp ℝ) := by
  simpa using exp_pow_eq_rescale_exp (A := ℝ) 2

private theorem cothSeries_eq :
    cothSeries = rescale (2 : ℝ) (bernoulliPowerSeries ℝ) + X := by
  ext n
  rw [map_add, coeff_rescale, cothSeries, coeff_mk, bernoulliPowerSeries, coeff_mk, coeff_X,
    cothCoeff]
  rcases Nat.even_or_odd n with h | h
  · have h1 : n ≠ 1 := fun h1 ↦ by simp [h1] at h
    simp [h, h1, mul_div_assoc]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr h)]
    by_cases h1 : n = 1
    · subst h1
      simp [bernoulli_one]
    · rw [bernoulli_eq_zero_of_odd h (by have := h.pos; omega)]
      simp [h1]

private theorem cothSeries_mul :
    cothSeries * ((exp ℝ) ^ 2 - 1) = X * ((exp ℝ) ^ 2 + 1) := by
  have h := congrArg (rescale (2 : ℝ)) (bernoulliPowerSeries_mul_exp_sub_one ℝ)
  rw [map_mul, map_sub, map_one, ← exp_sq, rescale_X, map_ofNat] at h
  rw [cothSeries_eq, add_mul, h]
  ring

/-- `(x coth x) (sinh x / x) = cosh x`. -/
theorem sinhcSeries_mul_cothSeries : sinhcSeries * cothSeries = coshSeries := by
  have h := cothSeries_mul
  have he := exp_mul_exp_neg_eq_one (A := ℝ)
  rw [← coshSeries_sub_sinhSeries, ← coshSeries_add_sinhSeries] at he
  rw [← coshSeries_add_sinhSeries, ← X_mul_sinhcSeries] at h
  rw [← X_mul_sinhcSeries] at he
  set C := coshSeries
  set S := sinhcSeries
  set K := cothSeries
  have hX : (X : ℝ⟦X⟧) ≠ 0 := X_ne_zero
  have h1 : (2 * X) * (S * K) = (2 * X) * C := by
    linear_combination (C - X * S) * h - (K * (C + X * S) - X * (C + X * S)) * he
  exact mul_left_cancel₀ (mul_ne_zero two_ne hX) h1

private theorem tanhSeries_mul_X :
    X * tanhSeries = 2 * cothSeries - 2 * rescale (1 / 2 : ℝ) cothSeries := by
  have h2 : (2 : ℝ⟦X⟧) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
  ext n
  rw [h2, map_sub, coeff_C_mul, coeff_C_mul, coeff_rescale]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, tanhSeries, cothSeries, coeff_mk, coeff_mk, tanhCoeff, cothCoeff]
    by_cases h : Odd n
    · have h' : Even (n + 1) := h.add_one
      simp only [h, h', ite_true]
      have : (1 / 2 : ℝ) ^ (n + 1) * 2 ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
      linear_combination (2 * (bernoulli (n + 1) : ℝ) / (n + 1)!) * this
    · have h' : ¬ Even (n + 1) := by
        rw [Nat.not_even_iff_odd]
        exact (Nat.not_odd_iff_even.mp h).add_one
      simp [h, h']

private theorem tanhSeries_mul_exp : tanhSeries * (exp ℝ + 1) = exp ℝ - 1 := by
  have h1 := cothSeries_mul
  have h2 := congrArg (rescale (1 / 2 : ℝ)) h1
  rw [exp_sq, map_mul, map_sub, map_mul, map_add, map_one, rescale_rescale, rescale_X] at h2
  have h3 : rescale ((2 : ℝ) * (1 / 2)) (exp ℝ) = exp ℝ := by norm_num
  have h4 : (2 : ℝ⟦X⟧) * PowerSeries.C (1 / 2 : ℝ) = 1 := by
    have h2 : (2 : ℝ⟦X⟧) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
    rw [h2, ← map_mul, mul_one_div_cancel two_ne_zero, map_one]
  rw [h3] at h2
  have h5 := tanhSeries_mul_X
  have hne : exp ℝ - 1 ≠ 0 := fun h ↦ by
    have := congrArg (coeff 1) h
    simp [coeff_exp, coeff_one] at this
  refine mul_left_cancel₀ (mul_ne_zero (X_ne_zero (R := ℝ)) hne) ?_
  linear_combination (exp ℝ ^ 2 - 1) * h5 + 2 * h1 - 2 * (exp ℝ + 1) * h2 -
    X * (exp ℝ + 1) ^ 2 * h4

private theorem exp_mul_neg : (coshSeries + sinhSeries) * (coshSeries - sinhSeries) = 1 := by
  rw [coshSeries_sub_sinhSeries, coshSeries_add_sinhSeries]
  exact exp_mul_exp_neg_eq_one

/-- `tanh (x / 2) sinh x = cosh x - 1`. -/
theorem tanhSeries_mul_sinhSeries : tanhSeries * sinhSeries = coshSeries - 1 := by
  have h := tanhSeries_mul_exp
  rw [← coshSeries_add_sinhSeries] at h
  have he := exp_mul_neg
  refine mul_left_cancel₀ two_ne ?_
  linear_combination (1 - (coshSeries - sinhSeries)) * h + (tanhSeries - 1) * he

/-- `tanh (x / 2) (cosh x + 1) = sinh x`. -/
theorem tanhSeries_mul_coshSeries : tanhSeries * coshSeries = sinhSeries - tanhSeries := by
  have h := tanhSeries_mul_exp
  rw [← coshSeries_add_sinhSeries] at h
  have he := exp_mul_neg
  refine mul_left_cancel₀ two_ne ?_
  linear_combination (1 + (coshSeries - sinhSeries)) * h + (1 - tanhSeries) * he

/-! ### Bounds and values -/

theorem cothCoeff_zero : cothCoeff 0 = 1 := by simp [cothCoeff]

theorem cothCoeff_one : cothCoeff 1 = 0 := by simp [cothCoeff]

theorem cothCoeff_two : cothCoeff 2 = 1 / 3 := by
  simp [cothCoeff, bernoulli_two, Nat.factorial]
  norm_num

theorem cothCoeff_three : cothCoeff 3 = 0 := by
  simp [cothCoeff, show ¬ Even 3 by decide]

theorem cothCoeff_four : cothCoeff 4 = -1 / 45 := by
  simp [cothCoeff, bernoulli_four, Nat.factorial, show Even 4 by decide]
  norm_num

theorem tanhCoeff_zero : tanhCoeff 0 = 0 := by simp [tanhCoeff]

theorem tanhCoeff_one : tanhCoeff 1 = 1 / 2 := by
  simp [tanhCoeff, bernoulli_two, Nat.factorial]
  norm_num

theorem tanhCoeff_two : tanhCoeff 2 = 0 := by
  simp [tanhCoeff, show ¬ Odd 2 by decide]

theorem tanhCoeff_three : tanhCoeff 3 = -1 / 24 := by
  simp [tanhCoeff, bernoulli_four, Nat.factorial, show Odd 3 by decide]
  norm_num

/-- `|a_{2 k}| ≤ (π² / 3) / π^{2 k}`, with equality for `k = 1`. -/
theorem abs_cothCoeff_two_mul_le {k : ℕ} (hk : k ≠ 0) :
    |cothCoeff (2 * k)| ≤ (Real.pi ^ 2 / 3) / Real.pi ^ (2 * k) := by
  have h1 := hasSum_zeta_nat hk
  have h2 := hasSum_zeta_two
  have h3 : ∀ n : ℕ, 1 / (n : ℝ) ^ (2 * k) ≤ 1 / (n : ℝ) ^ 2 := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hk]
    · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      gcongr
      omega
  have h4 := hasSum_le h3 h1 h2
  have h5 : 0 ≤ (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
      bernoulli (2 * k) / (2 * k)! := h1.nonneg fun n ↦ by positivity
  have h6 : (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
      bernoulli (2 * k) / (2 * k)! =
        (-1 : ℝ) ^ (k + 1) * (cothCoeff (2 * k) * Real.pi ^ (2 * k) / 2) := by
    have h7 : (2 : ℝ) ^ (2 * k) = 2 ^ (2 * k - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    rw [cothCoeff, ite_eq_left (even_two_mul k), h7]
    ring
  have hpi : 0 < Real.pi ^ (2 * k) := by positivity
  rw [h6] at h4 h5
  have h8 : |cothCoeff (2 * k)| * Real.pi ^ (2 * k) / 2 ≤ Real.pi ^ 2 / 6 := by
    have h9 : |(-1 : ℝ) ^ (k + 1) * (cothCoeff (2 * k) * Real.pi ^ (2 * k) / 2)| =
        |cothCoeff (2 * k)| * Real.pi ^ (2 * k) / 2 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div, abs_mul,
        abs_of_pos hpi, abs_two]
    rw [← h9, abs_of_nonneg h5]
    exact h4
  rw [le_div_iff₀ hpi]
  linarith

/-- `|a_n| ≤ 3 · 3⁻ⁿ` for `n ≥ 1`. -/
theorem abs_cothCoeff_le {n : ℕ} (hn : n ≠ 0) : |cothCoeff n| ≤ 3 * (1 / 3) ^ n := by
  by_cases h : Even n
  · obtain ⟨k, rfl⟩ := h
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [← two_mul]
    refine (abs_cothCoeff_two_mul_le (by omega)).trans ?_
    have hpi : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
    have h1 : Real.pi ^ (2 * (j + 1)) = Real.pi ^ 2 * Real.pi ^ (2 * j) := by ring
    have h2 : (3 : ℝ) * (1 / 3) ^ (2 * (j + 1)) = 1 / 3 * (1 / 3 ^ (2 * j)) := by
      rw [← one_div_pow]
      ring
    have h3 : Real.pi ^ 2 / 3 / (Real.pi ^ 2 * Real.pi ^ (2 * j)) =
        1 / 3 * (1 / Real.pi ^ (2 * j)) := by field_simp
    rw [h1, h2, h3]
    gcongr
  · rw [cothCoeff, ite_eq_right h, abs_zero]
    positivity

/-- `|b_n| ≤ 2 · 3⁻ⁿ`. -/
theorem abs_tanhCoeff_le (n : ℕ) : |tanhCoeff n| ≤ 2 * (1 / 3) ^ n := by
  by_cases h : Odd n
  · have h1 : tanhCoeff n = 2 * (1 - (1 / 2) ^ (n + 1)) * cothCoeff (n + 1) := by
      rw [tanhCoeff, cothCoeff, ite_eq_left h, ite_eq_left h.add_one]
      have : (1 / 2 : ℝ) ^ (n + 1) * 2 ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
      linear_combination (2 * (bernoulli (n + 1) : ℝ) / (n + 1)!) * this
    have h2 : (0 : ℝ) ≤ (1 / 2) ^ (n + 1) := by positivity
    have h3 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [h1, abs_mul, abs_of_nonneg (by linarith)]
    calc 2 * (1 - (1 / 2 : ℝ) ^ (n + 1)) * |cothCoeff (n + 1)|
        ≤ 2 * 1 * (3 * (1 / 3) ^ (n + 1)) := by
          gcongr
          · linarith
          · exact abs_cothCoeff_le n.succ_ne_zero
      _ = 2 * (1 / 3) ^ n := by ring
  · rw [tanhCoeff, ite_eq_right h, abs_zero]
    positivity

private theorem hasSum_third (c : ℝ) (m : ℕ) :
    HasSum (fun n : ℕ ↦ c * (1 / 3 : ℝ) ^ (n + m)) (c * (1 / 3) ^ m * (3 / 2)) := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (c * (1 / 3) ^ m)
  convert h using 1
  · ext n
    ring
  · norm_num

theorem summable_abs_cothCoeff : Summable fun n ↦ |cothCoeff n| := by
  rw [← summable_nat_add_iff 1]
  exact (hasSum_third 3 1).summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    fun n ↦ abs_cothCoeff_le n.succ_ne_zero

theorem summable_abs_tanhCoeff : Summable fun n ↦ |tanhCoeff n| :=
  (hasSum_third 2 0).summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) abs_tanhCoeff_le

/-- `Σ_n |a_n| ≤ 3 / 2`; the exact value is `2 - cot 1 = 1.358`. -/
theorem tsum_abs_cothCoeff_le : ∑' n, |cothCoeff n| ≤ 3 / 2 := by
  rw [← summable_abs_cothCoeff.sum_add_tsum_nat_add 2, sum_range_succ, sum_range_one,
    cothCoeff_zero, cothCoeff_one, abs_one, abs_zero, add_zero]
  have h := ((summable_nat_add_iff 2).mpr summable_abs_cothCoeff).hasSum
  have h1 := hasSum_le (fun n ↦ abs_cothCoeff_le (n := n + 2) (by omega)) h (hasSum_third 3 2)
  norm_num at h1 ⊢
  linarith

/-- `Σ_n |b_n| ≤ 5 / 8`; the exact value is `tan (1 / 2) = 0.546`. -/
theorem tsum_abs_tanhCoeff_le : ∑' n, |tanhCoeff n| ≤ 5 / 8 := by
  rw [← summable_abs_tanhCoeff.sum_add_tsum_nat_add 3, sum_range_succ, sum_range_succ,
    sum_range_one, tanhCoeff_zero, tanhCoeff_one, tanhCoeff_two]
  have h := ((summable_nat_add_iff 3).mpr summable_abs_tanhCoeff).hasSum
  have h1 := hasSum_le (fun n ↦ abs_tanhCoeff_le (n + 3)) h (hasSum_third 2 3)
  norm_num [abs_of_pos] at h1 ⊢
  linarith

/-! ### Evaluation in a Banach algebra -/

section Eval

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

/-- The value `Σ_n f_n Tⁿ` of a power series with real coefficients at an element of a complex
Banach algebra. -/
noncomputable def evalSeries (f : ℝ⟦X⟧) (T : B) : B :=
  ∑' n, ((coeff n f : ℝ) : ℂ) • T ^ n

/-- Absolute convergence of the power series `f` at radius one. -/
def IsAbsSummable (f : ℝ⟦X⟧) : Prop :=
  Summable fun n ↦ |coeff n f|

private theorem norm_term (f : ℝ⟦X⟧) (T : B) (n : ℕ) :
    ‖((coeff n f : ℝ) : ℂ) • T ^ n‖ = |coeff n f| * ‖T ^ n‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

variable {T : B} (hT : ∀ n, ‖T ^ n‖ ≤ 1)
include hT

/-- The series converges absolutely at `T` when the powers of `T` are bounded by one. -/
theorem summable_norm_evalSeries {f : ℝ⟦X⟧} (hf : IsAbsSummable f) :
    Summable fun n ↦ ‖((coeff n f : ℝ) : ℂ) • T ^ n‖ :=
  hf.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
    rw [norm_term]
    exact mul_le_of_le_one_right (abs_nonneg _) (hT n)

theorem evalSeries_add [CompleteSpace B] {f g : ℝ⟦X⟧} (hf : IsAbsSummable f)
    (hg : IsAbsSummable g) :
    evalSeries (f + g) T = evalSeries f T + evalSeries g T := by
  rw [evalSeries, evalSeries, evalSeries,
    ← (summable_norm_evalSeries hT hf).of_norm.tsum_add (summable_norm_evalSeries hT hg).of_norm]
  refine tsum_congr fun n ↦ ?_
  rw [map_add, Complex.ofReal_add, add_smul]

theorem evalSeries_mul [CompleteSpace B] {f g : ℝ⟦X⟧} (hf : IsAbsSummable f)
    (hg : IsAbsSummable g) :
    evalSeries (f * g) T = evalSeries f T * evalSeries g T := by
  rw [evalSeries, evalSeries, evalSeries, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_evalSeries hT hf) (summable_norm_evalSeries hT hg)]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_mul, Complex.ofReal_sum, sum_smul]
  refine sum_congr rfl fun ij hij ↦ ?_
  rw [smul_mul_smul_comm, ← pow_add, mem_antidiagonal.mp hij, Complex.ofReal_mul]

end Eval

end ManyBody

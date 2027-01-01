/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The largest eigenvalues from one trace

* `Matrix.IsHermitian.trace_exp_smul` — `tr e^{u A} = Σ_i e^{u λ_i}`.
* `LGT.TraceSpectrum.sum_exp_le_of_pow_le` — if `S(T)^q ≤ e^{q δ} S(q T)` for all `q ≥ 1`,
  `S(T) = Σ_i e^{T λ_i}`, then `S(T) ≤ e^{δ + T Λ}`, `Λ` the largest of the `λ_i`.
* `LGT.TraceSpectrum.exists_top_of_trace_le` — if `S'(T) ≤ e^{δ + T Λ}` and
  `S'(T) ≥ e^{-Δ T} e^{T Λ}` for `S'(T) = Σ_i e^{T μ_i}` at one time `T` with
  `e^δ - e^{-Δ' T} ≤ e^{-g T}`, then all `μ_i` but one are at most `Λ - g`.
* `LGT.TraceSpectrum.exists_time` — such a time exists for `δ = l² C e^{-c T}`,
  `Δ' = C l e^{-c l}` and all large `l`, with `g > 0` independent of `l`: `T` is of the order of
  `log l`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Filter Matrix
open scoped Topology Matrix.Norms.Operator

noncomputable section

/-- **The trace of an exponential** is a sum over the eigenvalues. -/
theorem Matrix.IsHermitian.trace_exp_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (u : ℝ) :
    (NormedSpace.exp (u • A)).trace = ∑ i, Real.exp (u * hA.eigenvalues i) := by
  set U : (Matrix n n ℝ)ˣ := Unitary.toUnits hA.eigenvectorUnitary with hU
  have h1 : u • A = U * (diagonal fun i ↦ u * hA.eigenvalues i) * (U⁻¹ : (Matrix n n ℝ)ˣ) := by
    have h2 := hA.spectral_theorem
    have h3 : (diagonal fun i ↦ u * hA.eigenvalues i) = u • diagonal hA.eigenvalues := by
      rw [← diagonal_smul]
      rfl
    rw [h3, mul_smul_comm, smul_mul_assoc]
    congr 1
  rw [h1, Matrix.exp_units_conj, trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul,
    Matrix.exp_diagonal, trace_diagonal]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]

namespace LGT.TraceSpectrum

variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
/-- **One term is left at long times.** -/
theorem sum_exp_le_of_pow_le {μ : ι → ℝ} {Λ T δ : ℝ} (hT : 0 ≤ T) (hΛ : ∀ i, μ i ≤ Λ)
    (h : ∀ q : ℕ, 0 < q → (∑ i, Real.exp (T * μ i)) ^ q ≤
      Real.exp (q * δ) * ∑ i, Real.exp (q * T * μ i)) :
    ∑ i, Real.exp (T * μ i) ≤ Real.exp (δ + T * Λ) := by
  have hD : 0 < Real.exp (δ + T * Λ) := Real.exp_pos _
  rw [← div_le_one hD]
  by_contra! h1
  obtain ⟨q, hq⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h1).eventually_gt_atTop
    (Fintype.card ι : ℝ)).and (eventually_gt_atTop 0) |>.exists
  have h2 : ∑ i, Real.exp (q * T * μ i) ≤ Fintype.card ι * Real.exp (q * T * Λ) := by
    refine (sum_le_sum (g := fun _ ↦ Real.exp (q * T * Λ)) fun i _ ↦ Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (hΛ i) (by positivity))).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
  have h3 := (h q hq.2).trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  have h4 : Real.exp (δ + T * Λ) ^ q = Real.exp (q * δ) * Real.exp (q * T * Λ) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    ring
  have h5 := hq.1
  rw [div_pow, lt_div_iff₀ (pow_pos hD q), h4] at h5
  linarith

omit [Nonempty ι] in
/-- **One level near the top and a gap.** -/
theorem exists_top_of_trace_le {μ : ι → ℝ} {Λ T δ Δ g : ℝ} (hT : 0 < T)
    (hup : ∑ i, Real.exp (T * μ i) ≤ Real.exp (δ + T * Λ)) (hlow : ∃ i, Λ - Δ ≤ μ i)
    (hg : Real.exp δ - Real.exp (-(Δ * T)) ≤ Real.exp (-(g * T))) :
    ∃ i₀, Λ - Δ ≤ μ i₀ ∧ ∀ i, i ≠ i₀ → μ i ≤ Λ - g := by
  classical
  obtain ⟨i₀, hi₀⟩ := hlow
  refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩
  have h1 : Real.exp (T * μ i) + Real.exp (T * μ i₀) ≤ ∑ i, Real.exp (T * μ i) := by
    rw [← sum_pair (f := fun i ↦ Real.exp (T * μ i)) hi]
    exact sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
  have h2 : Real.exp (-(Δ * T)) * Real.exp (T * Λ) ≤ Real.exp (T * μ i₀) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right hg (Real.exp_pos (T * Λ)).le
  rw [sub_mul, ← Real.exp_add] at h3
  have h4 : Real.exp (T * μ i) ≤ Real.exp (-(g * T)) * Real.exp (T * Λ) := by linarith
  rw [← Real.exp_add, Real.exp_le_exp] at h4
  have h5 : T * μ i ≤ T * (Λ - g) := by linarith
  exact le_of_mul_le_mul_left h5 hT

/-- The largest value from the traces at long times. -/
theorem exists_ge_of_trace_ge {μ : ι → ℝ} {Λ Δ : ℝ} (T₀ : ℕ)
    (h : ∀ T : ℕ, T₀ ≤ T → Real.exp (-(Δ * T)) * Real.exp (T * Λ) ≤ ∑ i, Real.exp (T * μ i)) :
    ∃ i, Λ - Δ ≤ μ i := by
  by_contra! h1
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max μ
  set η := Λ - Δ - μ i₀ with hη
  have hη0 : 0 < η := sub_pos.2 (h1 i₀)
  obtain ⟨T, hT⟩ := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    ((Fintype.card ι : ℝ) / η)).and (eventually_ge_atTop T₀) |>.exists
  have h2 : ∑ i, Real.exp (T * μ i) ≤ Fintype.card ι * Real.exp (T * μ i₀) := by
    refine (sum_le_sum (g := fun _ ↦ Real.exp (T * μ i₀)) fun i _ ↦ Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (hi₀ i) (Nat.cast_nonneg _))).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
  have h3 := (h T hT.2).trans h2
  have h4 : Real.exp (-(Δ * T)) * Real.exp (T * Λ) = Real.exp (T * η) * Real.exp (T * μ i₀) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hη]
    ring
  rw [h4] at h3
  have h5 := le_of_mul_le_mul_right h3 (Real.exp_pos _)
  have h6 := Real.add_one_le_exp (T * η)
  have h7 := (div_lt_iff₀ hη0).1 hT.1
  linarith

/-- **A time of the order of `log l`** at which one term is left. -/
theorem exists_time {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (T₀ : ℕ) :
    ∃ g : ℝ, 0 < g ∧ ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∃ T : ℕ, 0 < T ∧ T₀ ≤ T ∧
      Real.exp (l ^ 2 * (C * Real.exp (-(c * T)))) - Real.exp (-(C * l * Real.exp (-(c * l)) * T)) ≤
        Real.exp (-(g * T)) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (3 / c) T₀)
  have hk1 : 3 < c * k := by
    have := (le_max_left _ _).trans_lt hk
    rw [div_lt_iff₀ hc] at this
    linarith
  have hk2 : T₀ ≤ k := by exact_mod_cast ((le_max_right _ _).trans_lt hk).le
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hk1
      norm_num at hk1
    · exact h
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  refine ⟨1 / (4 * k), by positivity, ?_⟩
  -- the largeness of `l`
  have e1 : ∀ᶠ x : ℝ in atTop, x ^ 4 ≤ Real.exp (c * x) := by
    have h1 := (isLittleO_pow_exp_pos_mul_atTop 4 hc).bound one_pos
    filter_upwards [h1, eventually_ge_atTop 0] with x hx hx0
    rwa [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le]
      at hx
  have hev : ∀ᶠ x : ℝ in atTop, 3 ≤ x ∧ 2 * C ≤ x ∧ (2 * C + 2 * k * C) ^ 2 ≤ x ∧
      x ^ 4 ≤ Real.exp (c * x) :=
    (eventually_ge_atTop _).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and e1))
  have hev' : ∀ᶠ l : ℕ in atTop, 3 ≤ (l : ℝ) ∧ 2 * C ≤ l ∧ (2 * C + 2 * k * C) ^ 2 ≤ l ∧
      (l : ℝ) ^ 4 ≤ Real.exp (c * l) := tendsto_natCast_atTop_atTop.eventually hev
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.1 hev'
  refine ⟨l₀, fun l hl ↦ ?_⟩
  obtain ⟨h3, h2C, hbig, h4⟩ := hl₀ l hl
  set x : ℝ := (l : ℝ) with hx
  have hx0 : 0 < x := by linarith
  set j := ⌈Real.log x⌉₊ with hj
  have hlog1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    linarith [Real.exp_one_lt_d9]
  have hj1 : Real.log x ≤ j := Nat.le_ceil _
  have hj2 : (j : ℝ) ≤ 2 * Real.log x := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans hlog1)
    linarith
  have hj0 : 0 < j := Nat.ceil_pos.2 (by linarith)
  refine ⟨k * j, Nat.mul_pos hk0 hj0, hk2.trans (Nat.le_mul_of_pos_right k hj0), ?_⟩
  have hxl : Real.exp (Real.log x) = x := Real.exp_log hx0
  -- the first exponent
  have a1 : x ^ 2 * (C * Real.exp (-(c * (k * j : ℕ)))) ≤ C / x := by
    have h5 : Real.exp (-(c * (k * j : ℕ))) ≤ (x ^ 3)⁻¹ := by
      rw [Real.exp_neg]
      refine inv_anti₀ (by positivity) ?_
      rw [← hxl, ← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      push_cast
      have h6 : 3 * (j : ℝ) ≤ c * k * j := mul_le_mul_of_nonneg_right hk1.le (Nat.cast_nonneg _)
      nlinarith
    calc _ ≤ x ^ 2 * (C * (x ^ 3)⁻¹) := by gcongr
      _ = C / x := by field_simp
  -- the second exponent
  have a2 : C * x * Real.exp (-(c * x)) * (k * j : ℕ) ≤ 2 * k * C / x := by
    have h5 : Real.exp (-(c * x)) ≤ (x ^ 4)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) h4
    have h6 : (j : ℝ) ≤ 2 * x := hj2.trans (by linarith [Real.log_le_sub_one_of_pos hx0])
    push_cast
    calc _ ≤ C * x * (x ^ 4)⁻¹ * (k * (2 * x)) := by gcongr
      _ = 2 * k * C / x / x := by field_simp
      _ ≤ _ := div_le_self (by positivity) (by linarith)
  set ε := x ^ 2 * (C * Real.exp (-(c * (k * j : ℕ)))) with hε
  set ε' := C * x * Real.exp (-(c * x)) * (k * j : ℕ) with hε'
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 / 2 := a1.trans (by rw [div_le_iff₀ hx0]; linarith)
  have b1 : Real.exp ε ≤ 1 + 2 * ε := by
    have h5 := Real.add_one_le_exp (-ε)
    have h6 : Real.exp ε * Real.exp (-ε) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos ε]
  have b2 := Real.add_one_le_exp (-ε')
  have b3 : 2 * ε + ε' ≤ (2 * C + 2 * k * C) / x := by
    rw [add_div, mul_div_assoc]
    linarith
  -- the right side
  have b4 : (2 * C + 2 * k * C) / x ≤ Real.exp (-(Real.log x / 2)) := by
    have h5 : Real.exp (-(Real.log x / 2)) ^ 2 = x⁻¹ := by
      rw [← Real.exp_natCast_mul, ← hxl, ← Real.exp_neg, hxl]
      congr 1
      push_cast
      ring
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    rw [h5, div_pow, div_le_iff₀ (by positivity)]
    calc _ ≤ x := hbig
      _ = _ := by field_simp
  have b5 : Real.exp (-(Real.log x / 2)) ≤ Real.exp (-(1 / (4 * k) * (k * j : ℕ))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    push_cast
    have h5 : 1 / (4 * (k : ℝ)) * (k * j) = j / 4 := by field_simp
    rw [h5]
    linarith
  linarith

end LGT.TraceSpectrum

end

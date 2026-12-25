/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.ClosedForm

/-!
# The coefficients of `h² / 4 - P(x)` solve the limiting recursion

Equation `Px_def` of arXiv:2008.00773 is
`P(x) = Σ_{m ≥ 1} x^m (-1)^{m+1} Σ_{k ≥ 0} (h/2)^{2k+2} Ω(k, m) / (k + 1)`, with `Ω` a quotient of
Gamma functions (`LGT.OneLink.omega`). For `n = k + 1` let `LGT.OneLink.limitSeries n` be the
coefficient of `(h/2)^{2n}` in `h² / 4 - P(x)`, a formal power series `G_n(x)`.

Let `G = Σ_n N^{2 - 2n} t^n G_n(q / N)`. `LGT.OneLink.exists_limitSeries_rec` proves, coefficient by
coefficient, that `(t ∂_t)² G = N / (N + q) · t · exp(∂_N² G)`: the Toda equation
`LGT.OneLink.seriesHt_toda` with the second difference in `N` replaced by the second derivative.
On a homogeneous function `N^d s(q / N)` the derivative `∂_N` is `d - x d/dx`
(`LGT.OneLink.eulerD`).
-/

open Finset PowerSeries

open scoped Nat

namespace LGT.OneLink

/-- `Ω(k, m)` of arXiv:2008.00773, the display after equation `Px_def`. -/
noncomputable def omega (k m : ℕ) : ℝ :=
  4 ^ k * Real.Gamma (m / 2 + k + 1) * Real.Gamma (m + 2 * k) /
    (Real.Gamma (m / 2 + 1) * Real.Gamma m * Real.Gamma (k + 2) * Real.Gamma (2 * k + 2))

theorem gamma_add_nat {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Real.Gamma (a + k) = (∏ i ∈ range k, (a + i)) * Real.Gamma a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : a + ((k + 1 : ℕ) : ℝ) = a + k + 1 := by push_cast; ring
    rw [this, Real.Gamma_add_one (by positivity), ih, prod_range_succ]
    ring

theorem omega_succ (k j : ℕ) :
    omega k (j + 1) = 4 ^ k * (∏ i ∈ range k, ((j + 3 : ℝ) / 2 + i)) * (2 * k + j)! /
      (j ! * (k + 1)! * (2 * k + 1)!) := by
  have h1 : (((j + 1 : ℕ) : ℝ) / 2 + k + 1) = (j + 3 : ℝ) / 2 + k := by push_cast; ring
  have h2 : (((j + 1 : ℕ) : ℝ) / 2 + 1) = (j + 3 : ℝ) / 2 := by push_cast; ring
  have h3 : ((j + 1 : ℕ) : ℝ) + 2 * k = ((2 * k + j : ℕ) : ℝ) + 1 := by push_cast; ring
  have h4 : (k : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have h5 : 2 * (k : ℝ) + 2 = ((2 * k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have h6 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  rw [omega, h1, h2, h3, h4, h5, h6, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, gamma_add_nat (by positivity)]
  have : Real.Gamma ((j + 3 : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp

/-- The coefficient of `(h/2)^{2n}`, `n ≥ 1`, in `h² / 4 - P(x)`, equation `Px_def` of
arXiv:2008.00773, as a formal power series in `x`:
`δ_{n,1} + Σ_{m ≥ 1} (-1)^m x^m Ω(n - 1, m) / n`. -/
noncomputable def limitSeries (n : ℕ) : ℝ⟦X⟧ :=
  mk fun m ↦ if m = 0 then (if n = 1 then 1 else 0) else (-1) ^ m * omega (n - 1) m / n

/-- `d - x d/dx`: the derivative `∂/∂N` at fixed `q` acting on the homogeneous function
`N^d f(q / N)` of degree `d`. -/
noncomputable def eulerD (d : ℝ) (f : ℝ⟦X⟧) : ℝ⟦X⟧ := C d * f - X * d⁄dX f

@[simp]
theorem coeff_eulerD (d : ℝ) (f : ℝ⟦X⟧) (m : ℕ) :
    coeff m (eulerD d f) = (d - m) * coeff m f := by
  rw [eulerD, map_sub, coeff_C_mul]
  cases m with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

namespace Param

variable (P : Param)

theorem coeff_coeff_W_eq (k j : ℕ) :
    coeff j (coeff (k + 1) P.W) = (-1) ^ j * (2 * k + j + 1) * omega k (j + 1) := by
  rw [omega_succ]
  cases j with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_coeff_W]
    rw [Nat.factorial_succ (2 * k)]
    push_cast
    simp only [zero_add, add_zero]
    field_simp
    simp
  | succ m =>
    rw [coeff_coeff_W]
    have h1 : ((2 * k + (m + 1))! : ℝ) * (2 * k + m + 2) =
        (2 * k + 2)! * ∏ i ∈ range m, (2 * (k + 1) + i + 1 : ℝ) := by
      induction m with
      | zero =>
        rw [Nat.factorial_succ (2 * k + 1)]
        push_cast
        simp only [prod_range_zero, add_zero]
        ring
      | succ m ih =>
        have : 2 * k + (m + 1 + 1) = 2 * k + (m + 1) + 1 := by ring
        rw [prod_range_succ, ← mul_assoc, ← ih, this, Nat.factorial_succ]
        push_cast
        ring
    have h2 : (∏ i ∈ range m, (2 * (k + 1) + i + 1 : ℝ)) =
        (2 * k + (m + 1))! * (2 * k + m + 2) / (2 * k + 2)! := by
      rw [h1]; field_simp
    have h3 : ∏ i ∈ range k, ((((m + 1 : ℕ) : ℝ) + 3) / 2 + i) =
        ∏ i ∈ range k, ((m + 4 : ℝ) / 2 + i) :=
      prod_congr rfl fun i _ ↦ by push_cast; ring
    rw [h2, h3, Nat.factorial_succ (2 * k + 1), Nat.factorial_succ k]
    push_cast
    field_simp
    ring

/-- `n (∂/∂N) G_n = V_n`. -/
theorem eulerD_limitSeries (k : ℕ) :
    C ((k + 1 : ℕ) : ℝ) * eulerD (2 - 2 * (k + 1 : ℕ)) (limitSeries (k + 1)) =
      X * coeff (k + 1) P.W := by
  ext m
  rw [coeff_C_mul, coeff_eulerD, limitSeries, coeff_mk]
  cases m with
  | zero =>
    rw [coeff_zero_X_mul]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · simp [hk.ne']
  | succ j =>
    rw [coeff_succ_X_mul, coeff_coeff_W_eq]
    have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    field_simp
    push_cast
    ring

theorem coeff_zero_u : (1 + X) * coeff 0 P.u = 1 := by
  have h := congrArg constantCoeff P.hr
  simp only [map_mul, map_add, map_sub, map_one, P.K_zero, sub_zero, add_zero, mul_one] at h
  have : constantCoeff xx = (X : ℝ⟦X⟧) := by simp [xx]
  rw [this] at h
  rw [coeff_zero_eq_constantCoeff_apply, u, map_mul, map_sub, map_one, P.K_zero, sub_zero,
    one_mul, mul_comm, h]

/-- `n² G_n = u_{n-1}`. -/
theorem sq_mul_limitSeries (n : ℕ) :
    C ((n + 1 : ℝ) ^ 2) * limitSeries (n + 1) = coeff n P.u := by
  have h := congrArg (coeff (n + 1)) P.identities.1
  have h2 : (2 : Biv) = C (C 2) := by rw [map_ofNat, map_ofNat]
  rw [map_neg, coeff_succ_X_mul, map_add, h2, coeff_C_mul, coeff_dT, xx, coeff_C_mul, coeff_C_mul,
    coeff_dx, coeff_dT, mul_left_comm X, ← P.eulerD_limitSeries n] at h
  have h3 : coeff 0 (coeff 0 P.u) = 1 := by
    have := congrArg (coeff 0) P.coeff_zero_u
    simpa using this
  ext m
  by_cases h0 : n = 0 ∧ m = 0
  · obtain ⟨rfl, rfl⟩ := h0
    rw [h3]
    simp [limitSeries]
  · have h4 := congrArg (coeff m) h
    have h5 : (((n + 1 : ℕ) : ℝ⟦X⟧)) = C (n + 1 : ℝ) := by simp
    have h6 : ((n : ℕ) : ℝ⟦X⟧) = C (n : ℝ) := by simp
    have h7 : -(C 2 * ((n : ℝ⟦X⟧) * coeff n P.u) + X * d⁄dX (coeff n P.u)) =
        eulerD (-(2 * n)) (coeff n P.u) := by
      rw [eulerD, h6, map_neg, map_mul]; ring
    rw [h7, h5, coeff_C_mul, coeff_C_mul, coeff_eulerD, coeff_eulerD] at h4
    rw [coeff_C_mul]
    have h8 : (-(2 * (n : ℝ)) - m) ≠ 0 := by
      have : (0 : ℝ) < 2 * n + m := by
        rcases not_and_or.mp h0 with h | h
        · have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
          positivity
        · have : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero h
          positivity
      linarith
    apply mul_left_cancel₀ h8
    rw [h4]
    push_cast
    ring

theorem coeff_u_rec (n : ℕ) :
    (n : ℝ⟦X⟧) * coeff n P.u = ∑ p ∈ antidiagonal n, (p.1 : ℝ⟦X⟧) *
      eulerD (1 - 2 * p.1) (eulerD (2 - 2 * p.1) (limitSeries p.1)) * coeff p.2 P.u := by
  have h := congrArg (coeff n) P.identities.2
  rw [coeff_dT, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap] at h
  rw [h]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [mul_comm]
  congr 1
  have h2 : (2 : Biv) = C (C 2) := by rw [map_ofNat, map_ofNat]
  rw [map_sub, map_sub, h2, coeff_C_mul, coeff_dT, xx, coeff_C_mul, coeff_C_mul, coeff_dx,
    coeff_C_mul]
  rcases p with ⟨a, b⟩
  cases a with
  | zero =>
    have : coeff 0 P.W = 0 := by
      simp [W, P.K_zero]
    simp [this]
  | succ k =>
    dsimp only
    rw [← P.eulerD_limitSeries k]
    ext m
    have h5 : (((k + 1 : ℕ) : ℝ⟦X⟧)) = C ((k + 1 : ℕ) : ℝ) := by simp
    have h7 (f : ℝ⟦X⟧) : f - C 2 * (C ((k + 1 : ℕ) : ℝ) * f) - X * d⁄dX f =
        eulerD (1 - 2 * ((k + 1 : ℕ) : ℝ)) f := by
      rw [eulerD, map_sub, map_mul, map_one]; ring
    rw [h5, h7]
    simp only [coeff_eulerD, coeff_C_mul]
    ring

end Param

/-- **The limiting recursion.** The coefficients of `h² / 4 - P(x)` solve the equation
`(t ∂_t)² G = (N / (N + q)) t exp(∂_N² G)` for the homogeneous function
`G = Σ_n N^{2 - 2n} t^n G_n(q / N)`; `ε_n` are the coefficients of the exponential. -/
theorem exists_limitSeries_rec : ∃ ε : ℕ → ℝ⟦X⟧, ε 0 = 1 ∧
    (∀ n : ℕ, (1 + X) * (C ((n + 1 : ℝ) ^ 2) * limitSeries (n + 1)) = ε n) ∧
    ∀ n : ℕ, (n : ℝ⟦X⟧) * ε n = ∑ p ∈ antidiagonal n, (p.1 : ℝ⟦X⟧) *
      eulerD (1 - 2 * p.1) (eulerD (2 - 2 * p.1) (limitSeries p.1)) * ε p.2 := by
  obtain ⟨P⟩ := nonempty_param
  refine ⟨fun n ↦ (1 + X) * coeff n P.u, P.coeff_zero_u, fun n ↦ ?_, fun n ↦ ?_⟩
  · dsimp only
    rw [P.sq_mul_limitSeries]
  · rw [mul_left_comm, P.coeff_u_rec, mul_sum]
    exact sum_congr rfl fun p _ ↦ by ring

end LGT.OneLink

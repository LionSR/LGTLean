/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.HankelToda
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Log

/-!
# The `SU(N)` one-link integral: the function `H_N(h, q)` and its recursion in `N`

Borisenko, Chelnokov and Voloshyn (arXiv:2008.00773) expand the one-link integral
`∫_{SU(N)} dU exp[(N h / 2) (e^μ Tr C U + e^{-μ} Tr C⁻¹ U†)]` over the determinant charge `q ≥ 0`.
The charge-`q` term is governed by the coefficients `B_N(r, q)` (equations `BNrs`, `ANqdet`)
and the function `H_N(h, q) = Σ_r (N h / 2)^{2r} B_N(r, q) / r!` (equation `Hfunct1`). This file

* defines them: `LGT.OneLink.coeffA`, `LGT.OneLink.coeffB`, `LGT.OneLink.seriesH`; the last is
  a formal power series in `h`, and `LGT.OneLink.seriesHt` is the same in `t = (N h / 2)²`;
* evaluates `A_N(q)`, equation `ANq` (`LGT.OneLink.coeffA_succ`, `LGT.OneLink.coeffA_ne_zero`);
* identifies `A_N(q) H_N` with the Toeplitz determinant of the series
  `I_ν = Σ_k t^k / (k! (k + ν)!)` (`LGT.OneLink.toeplitz_eq`);
* proves the Toda equation in `N` at fixed `q` (`LGT.OneLink.seriesHt_toda`):
  with `θ = t d/dt`,
  `H_N θ² H_N - (θ H_N)² = N / (N + q) · t · H_{N+1} H_{N-1}`.

The equation holds for every `N ≥ 1`; no restriction `r ≤ N` is needed for `B_N(r, q)`.
-/

open Finset PowerSeries

open scoped Nat Matrix

namespace LGT.OneLink

/-! ### Definitions -/

/-- `1 / m!`, which is zero for a negative integer `m`. -/
noncomputable def rfac (m : ℤ) : ℝ := if 0 ≤ m then ((m.toNat)! : ℝ)⁻¹ else 0

/-- `A_N(κ) = det 1 / (κ_i + i - j)!`, equation `ANqdet` of arXiv:2008.00773, where
`κ_i = k_i + q`. -/
noncomputable def detA (N : ℕ) (κ : Fin N → ℕ) : ℝ :=
  (Matrix.of fun i j : Fin N ↦ rfac (κ i + i - j)).det

/-- `A_N(q)`, equation `ANq` of arXiv:2008.00773. -/
noncomputable def coeffA (N q : ℕ) : ℝ := detA N fun _ ↦ q

/-- `B_N(r, q)`, equation `BNrs` of arXiv:2008.00773:
`Σ_{k_1 + ⋯ + k_N = r} r! / (k_1! ⋯ k_N!) A_N(k_i + q) / A_N(q)`. -/
noncomputable def coeffB (N r q : ℕ) : ℝ :=
  ∑ k ∈ piAntidiag (univ : Finset (Fin N)) r,
    (r ! : ℝ) / (∏ i, ((k i)! : ℝ)) * (detA N (fun i ↦ k i + q) / coeffA N q)

/-- `H_N` as a formal power series in `t = (N h / 2)²`: `Σ_r t^r B_N(r, q) / r!`. -/
noncomputable def seriesHt (N q : ℕ) : ℝ⟦X⟧ := mk fun r ↦ coeffB N r q / r !

/-- `H_N(h, q) = Σ_r (N h / 2)^{2r} B_N(r, q) / r!`, equation `Hfunct1` of arXiv:2008.00773, as
a formal power series in `h`. -/
noncomputable def seriesH (N q : ℕ) : ℝ⟦X⟧ :=
  mk fun n ↦ if 2 ∣ n then (N / 2 : ℝ) ^ n / (n / 2)! * coeffB N (n / 2) q else 0

/-- The series `I_ν = Σ_k t^k / (k! (k + ν)!)`, so that `(z/2)^ν I_ν((z/2)²)` is the modified
Bessel function. -/
noncomputable def bessel (ν : ℤ) : ℝ⟦X⟧ := mk fun k ↦ (k ! : ℝ)⁻¹ * rfac (k + ν)

/-- The Toeplitz determinant `det I_{q + i - j}`. -/
noncomputable def toeplitz (N q : ℕ) : ℝ⟦X⟧ :=
  (Matrix.of fun i j : Fin N ↦ bessel (q + i - j)).det

/-- The derivation `θ = t d/dt`. -/
noncomputable def theta : Derivation ℝ ℝ⟦X⟧ ℝ⟦X⟧ := (X : ℝ⟦X⟧) • derivative

theorem theta_apply (f : ℝ⟦X⟧) : theta f = X * d⁄dX f := rfl

@[simp]
theorem coeff_theta (f : ℝ⟦X⟧) (n : ℕ) : coeff n (theta f) = n * coeff n f := by
  cases n with
  | zero => simp [theta_apply]
  | succ n => rw [theta_apply, coeff_succ_X_mul, coeff_derivative]; push_cast; ring

/-! ### Reciprocal factorials -/

@[simp]
theorem rfac_natCast (n : ℕ) : rfac n = (n ! : ℝ)⁻¹ := by simp [rfac]

theorem rfac_of_neg {m : ℤ} (h : m < 0) : rfac m = 0 := by simp [rfac, h]

theorem rfac_sub_one (m : ℤ) : rfac (m - 1) = m * rfac m := by
  rcases lt_trichotomy m 0 with h | rfl | h
  · rw [rfac_of_neg h, rfac_of_neg (by omega), mul_zero]
  · rw [rfac_of_neg (by omega)]; simp
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = (n + 1 : ℕ) := ⟨(m - 1).toNat, by omega⟩
    have h1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℕ) := by push_cast; ring
    rw [h1, rfac_natCast, rfac_natCast, Nat.factorial_succ]
    push_cast
    have : (n ! : ℝ) ≠ 0 := by positivity
    have h2 : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp

theorem rfac_sub (m : ℤ) (j : ℕ) : rfac (m - j) = (descPochhammer ℝ j).eval (m : ℝ) * rfac m := by
  induction j with
  | zero => simp
  | succ j ih =>
    have : m - ((j + 1 : ℕ) : ℤ) = m - j - 1 := by push_cast; ring
    rw [this, rfac_sub_one, ih, descPochhammer_succ_right]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast]
    push_cast
    ring

/-! ### Evaluation of `A_N` -/

/-- `det 1 / (κ_i + i - j)!` as a product of reciprocal factorials and a Vandermonde
determinant. This is the content of equation `dim_l` of arXiv:2008.00773. -/
theorem detA_eq (N : ℕ) (κ : Fin N → ℕ) :
    detA N κ = (∏ i, ((κ i + i)! : ℝ)⁻¹) *
      (Matrix.vandermonde fun i : Fin N ↦ ((κ i + i : ℕ) : ℝ)).det := by
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _
      (fun j : Fin N ↦ descPochhammer ℝ j) (fun j ↦ descPochhammer_natDegree ℝ j)
      (fun j ↦ monic_descPochhammer ℝ j), ← Matrix.det_mul_column, detA]
  congr 1
  ext i j
  have : (κ i : ℤ) + (i : ℕ) - (j : ℕ) = ((κ i + i : ℕ) : ℤ) - (j : ℕ) := by push_cast; ring
  rw [Matrix.of_apply, Matrix.of_apply, this, rfac_sub, rfac_natCast, mul_comm, Matrix.of_apply]
  push_cast
  rfl

/-- The recursion for `A_N(q) = G(N+1) G(q+1) / G(N+q+1)`, `G` the Barnes function: equation
`ANq` of arXiv:2008.00773 in the form `A_N(q) = ∏_{i < N} i! / (i + q)!`. -/
theorem coeffA_eq (N q : ℕ) : coeffA N q = ∏ i ∈ range N, ((i ! : ℝ) / (q + i)!) := by
  have hv : (Matrix.vandermonde fun i : Fin N ↦ ((q + i : ℕ) : ℝ)).det =
      ∏ i ∈ range N, (i ! : ℝ) := by
    have : (fun i : Fin N ↦ ((q + i : ℕ) : ℝ)) = fun i : Fin N ↦ ((i : ℕ) : ℝ) + q := by
      ext i; push_cast; ring
    rw [this, Matrix.det_vandermonde_add]
    cases N with
    | zero => simp
    | succ n =>
      rw [Matrix.det_vandermonde_id_eq_superFactorial]
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.superFactorial, prod_range_succ, Nat.cast_mul,
          ih (by ext i; push_cast; ring), mul_comm]
  rw [coeffA, detA_eq, hv, Finset.prod_range fun i ↦ ((i ! : ℝ) / (q + i)!),
    Finset.prod_range fun i ↦ (i ! : ℝ), ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by rw [div_eq_mul_inv, mul_comm]

theorem coeffA_pos (N q : ℕ) : 0 < coeffA N q := by
  rw [coeffA_eq]
  exact prod_pos fun i _ ↦ by positivity

theorem coeffA_ne_zero (N q : ℕ) : coeffA N q ≠ 0 := (coeffA_pos N q).ne'

theorem coeffA_succ (N q : ℕ) : coeffA (N + 1) q = coeffA N q * (N ! / (q + N)!) := by
  rw [coeffA_eq, coeffA_eq, prod_range_succ]

theorem coeffA_toda (n q : ℕ) :
    coeffA (n + 2) q * coeffA n q = (n + 1) / (n + 1 + q) * coeffA (n + 1) q ^ 2 := by
  rw [coeffA_succ (n + 1), coeffA_succ n, ← add_assoc q n 1, Nat.factorial_succ,
    Nat.factorial_succ]
  have h1 : ((q + n)! : ℝ) ≠ 0 := by positivity
  have h2 : (n + 1 + q : ℝ) ≠ 0 := by positivity
  push_cast
  have h3 : (q + n + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-! ### The Toeplitz determinant -/

theorem coeffB_zero (N q : ℕ) : coeffB N 0 q = 1 := by
  rw [coeffB, piAntidiag_zero, sum_singleton]
  simp only [Pi.zero_apply, zero_add, Nat.factorial_zero, Nat.cast_one, prod_const_one, div_one,
    one_mul]
  exact div_self (coeffA_ne_zero N q)

/-- `A_N(q) H_N` is the Toeplitz determinant of the series `I_ν`. -/
theorem toeplitz_eq (N q : ℕ) : toeplitz N q = C (coeffA N q) * seriesHt N q := by
  ext r
  rw [coeff_C_mul, seriesHt, coeff_mk, coeffB, toeplitz, ← Matrix.det_transpose, Matrix.det_apply',
    map_sum, sum_div, mul_sum]
  have hσ (σ : Equiv.Perm (Fin N)) :
      coeff r (((Equiv.Perm.sign σ : ℤ) : ℝ⟦X⟧) *
        ∏ i, (Matrix.of fun i j : Fin N ↦ bessel (q + i - j))ᵀ (σ i) i) =
      ∑ k ∈ piAntidiag (univ : Finset (Fin N)) r, (∏ i, ((k i)! : ℝ)⁻¹) *
        ((Equiv.Perm.sign σ : ℤ) * ∏ i, rfac (k i + q + i - σ i)) := by
    have : ((Equiv.Perm.sign σ : ℤ) : ℝ⟦X⟧) = C ((Equiv.Perm.sign σ : ℤ) : ℝ) := by simp
    rw [this, coeff_C_mul, coeff_prod, mul_sum]
    refine sum_bij' (fun l _ ↦ ⇑l) (fun k _ ↦ Finsupp.equivFunOnFinite.symm k) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      simpa [mem_finsuppAntidiag, mem_piAntidiag] using hl
    · intro k hk
      simpa [mem_finsuppAntidiag, mem_piAntidiag] using hk
    · intro l _; ext; simp
    · intro k _; ext; simp
    · intro l _
      simp only [Matrix.transpose_apply, Matrix.of_apply, bessel, coeff_mk, prod_mul_distrib]
      have (i : Fin N) : ((l i : ℕ) : ℤ) + (q + (i : ℕ) - (σ i : ℕ)) = l i + q + i - σ i := by ring
      simp_rw [this]
      ring
  simp_rw [hσ]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← mul_sum]
  have hd : detA N (fun i ↦ k i + q) = ∑ σ : Equiv.Perm (Fin N),
      (Equiv.Perm.sign σ : ℤ) * ∏ i, rfac (k i + q + i - σ i) := by
    rw [detA, ← Matrix.det_transpose, Matrix.det_apply']
    simp
  rw [← hd, prod_inv_distrib]
  have h1 := coeffA_ne_zero N q
  have h2 : (r ! : ℝ) ≠ 0 := by positivity
  have h3 : (∏ i, ((k i)! : ℝ)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ by positivity
  field_simp

theorem derivative_bessel (ν : ℤ) : d⁄dX (bessel ν) = bessel (ν + 1) := by
  ext k
  rw [coeff_derivative, bessel, bessel, coeff_mk, coeff_mk, Nat.factorial_succ]
  have h : (k ! : ℝ) ≠ 0 := by positivity
  have h' : (k + 1 : ℝ) ≠ 0 := by positivity
  have : ((k + 1 : ℕ) : ℤ) + ν = k + (ν + 1) := by push_cast; ring
  rw [this]
  push_cast
  field_simp

theorem bessel_sub_one (ν : ℤ) : bessel (ν - 1) = (ν : ℝ) • bessel ν + theta (bessel ν) := by
  ext k
  rw [map_add, map_smul, coeff_theta, bessel, bessel, coeff_mk, coeff_mk]
  have : (k : ℤ) + (ν - 1) = k + ν - 1 := by ring
  rw [this, rfac_sub_one, smul_eq_mul]
  push_cast
  ring

private noncomputable abbrev thetaL : Module.End ℝ ℝ⟦X⟧ := theta.toLinearMap

private theorem X_pow_mul_iterate (f : ℝ⟦X⟧) (i : ℕ) :
    X ^ i * (d⁄dX)^[i] f = Polynomial.aeval thetaL (descPochhammer ℝ i) f := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [descPochhammer_succ_right, mul_comm (descPochhammer ℝ i), map_mul, Module.End.mul_apply,
      ← ih, map_sub, Polynomial.aeval_X, Polynomial.aeval_natCast, LinearMap.sub_apply,
      Module.End.natCast_apply, Function.iterate_succ_apply']
    change _ = theta _ - _
    rw [theta_apply, Derivation.leibniz, derivative_pow, derivative_X]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_one]
    cases i with
    | zero => simp
    | succ i => simp only [Nat.add_sub_cancel]; push_cast; ring

private noncomputable def shiftPoch (q : ℝ) (j : ℕ) : Polynomial ℝ :=
  (descPochhammer ℝ j).comp (Polynomial.X + Polynomial.C q)

private theorem bessel_sub (ν : ℤ) (j : ℕ) :
    bessel (ν - j) = Polynomial.aeval thetaL (shiftPoch ν j) (bessel ν) := by
  induction j with
  | zero => simp [shiftPoch]
  | succ j ih =>
    have h1 : ν - ((j + 1 : ℕ) : ℤ) = ν - j - 1 := by push_cast; ring
    have h2 : shiftPoch ν (j + 1) =
        (Polynomial.X + Polynomial.C ((ν : ℝ) - j)) * shiftPoch ν j := by
      simp only [shiftPoch, descPochhammer_succ_right, Polynomial.mul_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.natCast_comp, map_sub, Polynomial.C_eq_natCast]
      ring
    rw [h1, bessel_sub_one, h2, map_mul, Module.End.mul_apply, ← ih, map_add, Polynomial.aeval_X,
      Polynomial.aeval_C, LinearMap.add_apply, Module.algebraMap_end_apply, add_comm]
    push_cast
    rfl

/-- The Toeplitz determinant is, up to a power of `t`, the Hankel determinant of the iterated
derivatives `θ^{i+j} I_q`. -/
theorem X_pow_mul_toeplitz (N q : ℕ) :
    X ^ (∑ i : Fin N, (i : ℕ)) * toeplitz N q = Matrix.hankelDet theta (bessel q) N := by
  let P : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ (descPochhammer ℝ j).coeff i
  let Q : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ (shiftPoch q j).coeff i
  have hdQ (j : ℕ) : (shiftPoch q j).natDegree = j := by
    rw [shiftPoch, Polynomial.natDegree_comp, descPochhammer_natDegree,
      Polynomial.natDegree_X_add_C, mul_one]
  have hP : P.det = 1 := Matrix.det_matrixOfPolynomials _
    (fun j ↦ descPochhammer_natDegree ℝ j) fun j ↦ monic_descPochhammer ℝ j
  have hQ : Q.det = 1 := Matrix.det_matrixOfPolynomials _ (fun j ↦ hdQ j) fun j ↦
    (monic_descPochhammer ℝ j).comp (Polynomial.monic_X_add_C _)
      (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)
  have hP' : ((C : ℝ →+* ℝ⟦X⟧).mapMatrix P).det = 1 := by rw [← RingHom.map_det, hP, map_one]
  have hQ' : ((C : ℝ →+* ℝ⟦X⟧).mapMatrix Q).det = 1 := by rw [← RingHom.map_det, hQ, map_one]
  rw [toeplitz, ← Finset.prod_pow_eq_pow_sum, ← Matrix.det_mul_column, Matrix.hankelDet,
    ← one_mul (Matrix.det (Matrix.of fun i j : Fin N ↦ theta^[_] _)), ← hP', ← Matrix.det_transpose
      ((C : ℝ →+* ℝ⟦X⟧).mapMatrix P), ← Matrix.det_mul, ← mul_one (Matrix.det (_ * _)), ← hQ',
    ← Matrix.det_mul]
  congr 1
  ext1 i j
  have h1 : bessel ((q : ℤ) + (i : ℕ) - (j : ℕ)) = (d⁄dX)^[(i : ℕ)] (bessel (q - (j : ℕ))) := by
    generalize (i : ℕ) = k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih, derivative_bessel]
      congr 1
      push_cast
      ring
  rw [Matrix.of_apply, Matrix.of_apply, h1, X_pow_mul_iterate, bessel_sub,
    Polynomial.aeval_eq_sum_range' (n := N) (by rw [descPochhammer_natDegree]; exact i.2),
    Polynomial.aeval_eq_sum_range' (n := N) (by exact_mod_cast (hdQ j).trans_lt j.2),
    Finset.sum_range, Finset.sum_range, Matrix.mul_apply]
  simp only [Matrix.mul_apply, sum_mul, LinearMap.sum_apply, map_sum, LinearMap.smul_apply,
    map_smul]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [smul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  have h2 : (thetaL ^ (l : ℕ)) ((thetaL ^ (k : ℕ)) (bessel q)) =
      theta^[(l : ℕ) + k] (bessel q) := by
    rw [Function.iterate_add_apply, Module.End.pow_apply, Module.End.pow_apply]
    rfl
  rw [Int.cast_natCast, h2, smul_eq_C_mul, smul_eq_C_mul]
  simp only [Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    P, Q]
  ring

/-! ### The Toda equation -/

private theorem theta_X_pow_mul (e : ℕ) (f : ℝ⟦X⟧) :
    theta (X ^ e * f) = X ^ e * ((e : ℝ⟦X⟧) * f + theta f) := by
  ext n
  rw [coeff_theta, coeff_X_pow_mul', coeff_X_pow_mul']
  split_ifs with h
  · have h1 : (e : ℝ⟦X⟧) * f = C (e : ℝ) * f := by simp
    rw [map_add, h1, coeff_C_mul, coeff_theta]
    push_cast [Nat.cast_sub h]
    ring
  · simp

/-- **Toda equation** for the Toeplitz determinants of the series `I_ν`, in `N` at fixed `q`. -/
theorem toeplitz_toda (n q : ℕ) :
    X * (toeplitz (n + 2) q * toeplitz n q) =
      toeplitz (n + 1) q * theta (theta (toeplitz (n + 1) q)) -
        theta (toeplitz (n + 1) q) ^ 2 := by
  have h := Matrix.hankelDet_toda theta (bessel q) n
  rw [← X_pow_mul_toeplitz, ← X_pow_mul_toeplitz, ← X_pow_mul_toeplitz, theta_X_pow_mul,
    theta_X_pow_mul] at h
  have e1 : ∑ i : Fin (n + 1), (i : ℕ) = ∑ i : Fin n, (i : ℕ) + n := by
    rw [Fin.sum_univ_castSucc]; simp
  have e2 : ∑ i : Fin (n + 2), (i : ℕ) = ∑ i : Fin n, (i : ℕ) + n + (n + 1) := by
    rw [Fin.sum_univ_castSucc, ← e1]; simp
  rw [e2, e1] at h
  generalize ∑ i : Fin n, (i : ℕ) = e at h
  have h0 : (X : ℝ⟦X⟧) ^ (2 * (e + n)) ≠ 0 := pow_ne_zero _ X_ne_zero
  apply mul_left_cancel₀ h0
  have hc : theta (((e + n : ℕ) : ℝ⟦X⟧) * toeplitz (n + 1) q) =
      ((e + n : ℕ) : ℝ⟦X⟧) * theta (toeplitz (n + 1) q) := by
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  rw [map_add, hc] at h
  linear_combination h

theorem constantCoeff_seriesHt (N q : ℕ) : constantCoeff (seriesHt N q) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, seriesHt, coeff_mk, coeffB_zero]
  simp

/-- **The recursion in `N`** at fixed charge `q`: with `θ = t d/dt`, `t = (N h / 2)²`,
`H_N θ² H_N - (θ H_N)² = N / (N + q) · t · H_{N+1} H_{N-1}` for `N = n + 1 ≥ 1`. -/
theorem seriesHt_toda (n q : ℕ) :
    seriesHt (n + 1) q * theta (theta (seriesHt (n + 1) q)) - theta (seriesHt (n + 1) q) ^ 2 =
      C ((n + 1) / (n + 1 + q) : ℝ) * (X * (seriesHt (n + 2) q * seriesHt n q)) := by
  have h := toeplitz_toda n q
  have hC (a : ℝ) (f : ℝ⟦X⟧) : theta (C a * f) = C a * theta f := by
    rw [← smul_eq_C_mul, Derivation.map_smul, smul_eq_C_mul]
  rw [toeplitz_eq, toeplitz_eq, toeplitz_eq, hC, hC] at h
  have h1 : (C (coeffA (n + 1) q) : ℝ⟦X⟧) ^ 2 ≠ 0 :=
    pow_ne_zero _ (by simpa using coeffA_ne_zero (n + 1) q)
  apply mul_left_cancel₀ h1
  have h2 : (C (coeffA (n + 2) q) : ℝ⟦X⟧) * C (coeffA n q) =
      C ((n + 1) / (n + 1 + q) : ℝ) * C (coeffA (n + 1) q) ^ 2 := by
    rw [← map_mul, coeffA_toda, map_mul, map_pow]
  linear_combination -h + X * seriesHt (n + 2) q * seriesHt n q * h2

end LGT.OneLink

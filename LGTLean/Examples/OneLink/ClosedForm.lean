/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp

/-!
# The implicit function solving the planar one-link equation

In the ring `ℝ⟦x⟧⟦T⟧` with the derivations `∂/∂x` (`LGT.OneLink.dx`) and `θ = T ∂/∂T`
(`LGT.OneLink.dT`), let `K = O(T)` solve
`K ((1 - K) + x (1 + K))² = T (1 - K²)²`, that is `T = K (1 / (1 + K) + x / (1 - K))²`
(`LGT.OneLink.exists_param`, a contraction for the `T`-adic distance). Put
`W = K / (1 - K)`, `w = (1 + K) / ((1 - K) + x (1 + K))`, `u = (1 - K) / ((1 - K) + x (1 + K))`.

* `∂W/∂x = -2 w θW` and `∂w/∂x = -w (w + 2 θw)`, which give all `x`-derivatives of `W` in
  Laplace's form of the Lagrange inversion (`LGT.OneLink.Param.coeff_iterate_dx_W`).
* At `x = 0`, `w` is `z = (1 - 4 T)^{-1/2}` and `2 W = z - 1`. Hence every coefficient of `W` is a
  product (`LGT.OneLink.Param.constantCoeff_coeff_W`, `LGT.OneLink.Param.coeff_coeff_W`).
* `-T (2 θ + x ∂/∂x) u = x θW` and `θu = u (1 - 2 θ - x ∂/∂x) (x W)`
  (`LGT.OneLink.Param.identities`).

`LGTLean.Examples.OneLink.LimitCoeff` reads these identities as the solution of the large-`N`
limit of the Toda equation. Nothing here mentions a gauge theory: `LGT.OneLink.mapCoeffDer` and
`LGT.OneLink.exists_fixedPoint` belong in QICLean once a second use fixes their interface.
-/

open Finset PowerSeries

open scoped Nat

namespace LGT.OneLink

/-! ### Two derivations of `ℝ⟦x⟧⟦T⟧` -/

/-- The derivation of `A⟦T⟧` applying a derivation of `A` to every coefficient. -/
noncomputable def mapCoeffDer {A : Type*} [CommRing A] [Algebra ℝ A] (δ : Derivation ℝ A A) :
    Derivation ℝ A⟦X⟧ A⟦X⟧ :=
  Derivation.mk' { toFun := fun f ↦ mk fun n ↦ δ (coeff n f)
                   map_add' := fun f g ↦ by ext n; simp
                   map_smul' := fun c f ↦ by ext n; simp } fun f g ↦ by
    ext n
    simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, coeff_mul, map_sum, Derivation.leibniz,
      smul_eq_mul, map_add, sum_add_distrib]
    congr 1
    rw [← Finset.Nat.sum_antidiagonal_swap]
    rfl

@[simp]
theorem coeff_mapCoeffDer {A : Type*} [CommRing A] [Algebra ℝ A] (δ : Derivation ℝ A A)
    (f : A⟦X⟧) (n : ℕ) : coeff n (mapCoeffDer δ f) = δ (coeff n f) := by
  simp [mapCoeffDer]

/-- The ring `ℝ⟦x⟧⟦T⟧`. -/
abbrev Biv := ℝ⟦X⟧⟦X⟧

/-- `∂/∂x` on `ℝ⟦x⟧⟦T⟧`. -/
noncomputable def dx : Derivation ℝ Biv Biv := mapCoeffDer (derivative.restrictScalars ℝ)

/-- `T ∂/∂T` on `ℝ⟦x⟧⟦T⟧`. -/
noncomputable def dT : Derivation ℝ Biv Biv :=
  Derivation.mk' { toFun := fun f ↦ mk fun n ↦ (n : ℝ⟦X⟧) * coeff n f
                   map_add' := fun f g ↦ by ext1 n; simp [mul_add]
                   map_smul' := fun c f ↦ by ext1 n; simp } fun f g ↦ by
    ext1 n
    simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, coeff_mul, smul_eq_mul, map_add,
      mul_sum]
    rw [← Finset.Nat.sum_antidiagonal_swap (f := fun p ↦ coeff p.1 g * _), ← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [← mem_antidiagonal.mp hp]
    push_cast
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring

/-- The variable `x` of `ℝ⟦x⟧⟦T⟧`. -/
noncomputable def xx : Biv := C X

theorem coeff_dx (f : Biv) (n : ℕ) : coeff n (dx f) = d⁄dX (coeff n f) := by simp [dx]

theorem coeff_dT (f : Biv) (n : ℕ) : coeff n (dT f) = (n : ℝ⟦X⟧) * coeff n f := by
  simp [dT]

theorem dx_dT (f : Biv) : dx (dT f) = dT (dx f) := by
  ext1 n
  rw [coeff_dx, coeff_dT, coeff_dT, coeff_dx, Derivation.leibniz]
  simp

@[simp] theorem dx_X : dx (X : Biv) = 0 := by
  ext1 n; rw [coeff_dx, coeff_X]; split_ifs <;> simp

@[simp] theorem dT_X : dT (X : Biv) = X := by
  ext1 n; rw [coeff_dT, coeff_X]; split_ifs with h <;> simp [h]

@[simp] theorem dx_xx : dx xx = 1 := by
  ext1 n; rw [coeff_dx, xx, coeff_C, coeff_one]; split_ifs <;> simp

@[simp] theorem dT_xx : dT xx = 0 := by
  ext1 n; rw [coeff_dT, xx, coeff_C]; split_ifs with h <;> simp [h]

/-! ### The implicit function -/

/-- A map of `A⟦T⟧` that is contracting for the `T`-adic distance has a fixed point. -/
theorem exists_fixedPoint {A : Type*} [CommRing A] (Φ : A⟦X⟧ → A⟦X⟧)
    (hΦ : ∀ (k : ℕ) (f g : A⟦X⟧), X ^ k ∣ f - g → X ^ (k + 1) ∣ Φ f - Φ g) :
    ∃ f, Φ f = f := by
  have h1 (k : ℕ) : X ^ k ∣ Φ^[k + 1] 0 - Φ^[k] 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := hΦ k _ _ ih
      rwa [← Function.iterate_succ_apply' Φ, ← Function.iterate_succ_apply' Φ] at this
  have h2 (k m : ℕ) : X ^ k ∣ Φ^[k + m] 0 - Φ^[k] 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have := dvd_add ((pow_dvd_pow X (Nat.le_add_right k m)).trans (h1 (k + m))) ih
      rwa [sub_add_sub_cancel] at this
  let f : A⟦X⟧ := mk fun n ↦ coeff n (Φ^[n + 1] 0)
  have h3 (k : ℕ) : X ^ k ∣ f - Φ^[k] 0 := by
    rw [X_pow_dvd_iff]
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, k = n + 1 + m := ⟨k - (n + 1), by omega⟩
    have := X_pow_dvd_iff.mp (h2 (n + 1) m) n (by omega)
    rw [map_sub, sub_eq_zero] at this ⊢
    rw [this, coeff_mk]
  refine ⟨f, ?_⟩
  ext n
  have h4 := dvd_sub (hΦ n _ _ (h3 n)) (h3 (n + 1))
  rw [Function.iterate_succ_apply'] at h4
  have h5 := X_pow_dvd_iff.mp h4 n (by omega)
  have h6 : Φ f - Φ (Φ^[n] 0) - (f - Φ (Φ^[n] 0)) = Φ f - f := by ring
  rwa [h6, map_sub, sub_eq_zero] at h5

/-- The solution `K` of `K ((1 - K) + x (1 + K))² = T (1 - K²)²` with `K = O(T)`. -/
theorem exists_param : ∃ K : Biv, constantCoeff K = 0 ∧
    K * ((1 - K) + xx * (1 + K)) ^ 2 = X * (1 - K ^ 2) ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u : Biv, u * (1 + xx) = 1 := by
    refine ⟨C (1 + X)⁻¹, ?_⟩
    have : (1 + xx : Biv) = C (1 + X) := by simp [xx]
    rw [this, ← map_mul, PowerSeries.inv_mul_cancel _ (by simp), map_one]
  -- `K = T L`, `L = u² ((1 - T² L²)² - T L² (2 (1 + x) (x - 1) + (x - 1)² T L))`
  obtain ⟨L, hL⟩ := exists_fixedPoint (fun L : Biv ↦ u ^ 2 * ((1 - X ^ 2 * L ^ 2) ^ 2 -
      X * L ^ 2 * (2 * (1 + xx) * (xx - 1) + (xx - 1) ^ 2 * X * L))) (by
    rintro k f g ⟨c, hc⟩
    obtain rfl : f = g + X ^ k * c := by rw [← hc]; ring
    rw [pow_succ]
    refine ⟨u ^ 2 * (c * (-(X * (2 * g + X ^ k * c)) *
      (2 - X ^ 2 * g ^ 2 - X ^ 2 * (g + X ^ k * c) ^ 2) -
      (2 * (1 + xx) * (xx - 1) * (2 * g + X ^ k * c) + (xx - 1) ^ 2 * X *
        (3 * g ^ 2 + 3 * g * (X ^ k * c) + (X ^ k * c) ^ 2)))), ?_⟩
    ring)
  refine ⟨X * L, by simp, ?_⟩
  linear_combination (-(X * (1 + xx) ^ 2)) * hL + X * ((1 - X ^ 2 * L ^ 2) ^ 2 -
      X * L ^ 2 * (2 * (1 + xx) * (xx - 1) + (xx - 1) ^ 2 * X * L)) * (u * (1 + xx) + 1) * hu


private theorem two_ne_zero' : (2 : ℝ⟦X⟧) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  rw [map_ofNat, map_zero] at this
  norm_num at this

/-- The implicit function together with the inverses of `1 - K` and `(1 - K) + x (1 + K)` and the
two derivatives of these three series. -/
structure Param where
  /-- The implicit function. -/
  K : Biv
  /-- `1 / (1 - K)`. -/
  p : Biv
  /-- `1 / ((1 - K) + x (1 + K))`. -/
  r : Biv
  K_zero : constantCoeff K = 0
  eq : K * ((1 - K) + xx * (1 + K)) ^ 2 = X * (1 - K ^ 2) ^ 2
  hp : p * (1 - K) = 1
  hr : r * ((1 - K) + xx * (1 + K)) = 1

theorem nonempty_param : Nonempty Param := by
  obtain ⟨K, h0, hK⟩ := exists_param
  have hp : IsUnit (1 - K) := by simp [isUnit_iff_constantCoeff, h0]
  have hr : IsUnit ((1 - K) + xx * (1 + K)) := by
    rw [isUnit_iff_constantCoeff]
    have : constantCoeff ((1 - K) + xx * (1 + K)) = 1 + X := by simp [h0, xx]
    rw [this, isUnit_iff_constantCoeff]
    simp
  obtain ⟨p, hp⟩ := hp.exists_left_inv
  obtain ⟨r, hr⟩ := hr.exists_left_inv
  exact ⟨⟨K, p, r, h0, hK, hp, hr⟩⟩

theorem der_inv (δ : Derivation ℝ Biv Biv) {a b : Biv} (h : a * b = 1) :
    δ a = -(a ^ 2 * δ b) := by
  have h1 := congrArg δ h
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h1
  linear_combination a * h1 - δ a * h

namespace Param

variable (P : Param)

/-- The coefficient of the derivatives of `K` in the differentiated implicit equation. -/
noncomputable def Y : Biv :=
  ((1 - P.K) + xx * (1 + P.K)) ^ 2 + 2 * P.K * ((1 - P.K) + xx * (1 + P.K)) * (xx - 1) +
    4 * X * P.K * (1 - P.K ^ 2)

theorem Y_ne_zero : P.Y ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : Biv ↦ constantCoeff (constantCoeff f)) h
  simp [Y, P.K_zero, xx] at h1

theorem dT_K : dT P.K * P.Y = P.K * ((1 - P.K) + xx * (1 + P.K)) ^ 2 := by
  have h := congrArg dT P.eq
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub,
    Derivation.map_one_eq_zero, dT_X, dT_xx, smul_eq_mul, nsmul_eq_mul] at h
  rw [Y]
  push_cast at h
  linear_combination h - P.eq

theorem dx_K : dx P.K * P.Y = -(2 * P.K * ((1 - P.K) + xx * (1 + P.K)) * (1 + P.K)) := by
  have h := congrArg dx P.eq
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub,
    Derivation.map_one_eq_zero, dx_X, dx_xx, smul_eq_mul, nsmul_eq_mul] at h
  rw [Y]
  push_cast at h
  linear_combination h

/-- `w = (1 + K) / ((1 - K) + x (1 + K))`. -/
noncomputable def w : Biv := (1 + P.K) * P.r

/-- `W = K / (1 - K)`. -/
noncomputable def W : Biv := P.K * P.p

/-- `u = (1 - K) / ((1 - K) + x (1 + K))`. -/
noncomputable def u : Biv := (1 - P.K) * P.r

theorem dx_K' : dx P.K = -(2 * P.w * dT P.K) := by
  apply mul_right_cancel₀ P.Y_ne_zero
  rw [w]
  linear_combination P.dx_K + 2 * (1 + P.K) * P.r * P.dT_K +
    2 * P.K * (1 + P.K) * ((1 - P.K) + xx * (1 + P.K)) * P.hr

theorem dx_W : dx P.W = -(2 * P.w * dT P.W) := by
  have h1 := der_inv dx P.hp
  have h2 := der_inv dT P.hp
  simp only [W, Derivation.leibniz, smul_eq_mul, h1, h2, map_sub, Derivation.map_one_eq_zero,
    P.dx_K']
  ring

theorem dx_w : dx P.w = -(P.w * (P.w + 2 * dT P.w)) := by
  have h1 := der_inv dx P.hr
  have h2 := der_inv dT P.hr
  simp only [w, Derivation.leibniz, smul_eq_mul, h1, h2, map_sub, map_add,
    Derivation.map_one_eq_zero, dx_xx, dT_xx, P.dx_K']
  ring

/-- Laplace's form of the Lagrange inversion: the step of the induction. -/
theorem dx_w_pow_mul (m : ℕ) :
    dx (P.w ^ m * dT P.W) =
      -(2 * dT (P.w ^ (m + 1) * dT P.W) + (m : Biv) * (P.w ^ (m + 1) * dT P.W)) := by
  have h3 : dT (2 : Biv) = 0 := by simpa using dT.map_natCast 2
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, dx_dT,
    P.dx_W, P.dx_w, map_neg, h3]
  cases m with
  | zero => simp; ring
  | succ m => simp only [Nat.add_sub_cancel]; push_cast; ring

theorem coeff_iterate_dx_W (m n : ℕ) :
    (d⁄dX)^[m + 1] (coeff n P.W) =
      C (((-1) ^ (m + 1) * 2 * ∏ i ∈ range m, (2 * n + i + 1 : ℝ))) *
        coeff n (P.w ^ (m + 1) * dT P.W) := by
  induction m with
  | zero =>
    have h2 : (2 : Biv) = C (C 2) := by rw [map_ofNat, map_ofNat]
    rw [zero_add, Function.iterate_one, ← coeff_dx, dx_W, pow_one, mul_assoc, h2, map_neg,
      coeff_C_mul]
    simp
  | succ m ih =>
    have h2 : (2 : Biv) = C (C 2) := by rw [map_ofNat, map_ofNat]
    have h3 : ((m + 1 : ℕ) : Biv) = C (C (m + 1 : ℝ)) := by simp
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, derivative_C, smul_zero, add_zero,
      smul_eq_mul, ← coeff_dx, dx_w_pow_mul, map_neg, map_add, h2, h3, coeff_C_mul, coeff_C_mul,
      coeff_dT, prod_range_succ, pow_succ (-1 : ℝ) (m + 1)]
    have h4 : (n : ℝ⟦X⟧) = C (n : ℝ) := by simp
    rw [h4]
    simp only [map_mul, map_add, map_neg, map_one]
    ring

/-! ### The value at `x = 0` -/

/-- The value at `x = 0` of a series in `ℝ⟦x⟧⟦T⟧`. -/
noncomputable def ev : Biv →+* ℝ⟦X⟧ := PowerSeries.map constantCoeff

theorem ev_dT (f : Biv) (n : ℕ) : coeff n (ev (dT f)) = n * coeff n (ev f) := by
  simp [ev, coeff_dT]

/-- `z = w |_{x = 0} = (1 - 4 T)^{-1/2}`. -/
noncomputable def z : ℝ⟦X⟧ := ev P.w

theorem ev_K_ne : (1 - ev P.K) ≠ 0 := by
  have h := congrArg ev P.hp
  rw [map_mul, map_sub, map_one] at h
  exact right_ne_zero_of_mul_eq_one h

theorem ev_xx : ev xx = 0 := by ext n; simp [ev, xx]

theorem z_mul : P.z * (1 - ev P.K) = 1 + ev P.K := by
  have h := congrArg ev P.hr
  simp only [map_mul, map_sub, map_one, map_add, ev_xx, zero_mul, add_zero] at h
  rw [z, w, map_mul, map_add, map_one]
  linear_combination (1 + ev P.K) * h

theorem z_sq : P.z ^ 2 * (1 - 4 * X) = 1 := by
  have h := congrArg ev P.eq
  have hX : ev X = X := by simp [ev]
  simp only [map_mul, map_sub, map_one, map_add, ev_xx, zero_mul, add_zero, map_pow, hX] at h
  have h1 : ev P.K = X * (1 + ev P.K) ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 P.ev_K_ne)
    linear_combination h
  apply mul_right_cancel₀ (pow_ne_zero 2 P.ev_K_ne)
  linear_combination (1 - 4 * X) * (P.z * (1 - ev P.K) + 1 + ev P.K) * P.z_mul + 4 * h1

theorem ev_W : 2 * ev P.W = P.z - 1 := by
  have h := congrArg ev P.hp
  simp only [map_mul, map_sub, map_one] at h
  apply mul_right_cancel₀ P.ev_K_ne
  rw [W, map_mul]
  linear_combination 2 * ev P.K * h - P.z_mul

theorem constantCoeff_z : constantCoeff P.z = 1 := by
  have h := congrArg constantCoeff P.z_mul
  have : constantCoeff (ev P.K) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ev, coeff_map, coeff_zero_eq_constantCoeff_apply,
      P.K_zero, map_zero]
  simpa [this] using h

theorem X_mul_derivative_z : X * d⁄dX P.z = 2 * X * P.z ^ 3 := by
  have h := congrArg (d⁄dX : Derivation ℝ ℝ⟦X⟧ ℝ⟦X⟧) P.z_sq
  have h4 : (d⁄dX : Derivation ℝ ℝ⟦X⟧ ℝ⟦X⟧) (4 : ℝ⟦X⟧) = 0 := by
    simpa using (d⁄dX : Derivation ℝ ℝ⟦X⟧ ℝ⟦X⟧).map_natCast 4
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
    derivative_X, h4, smul_eq_mul, nsmul_eq_mul] at h
  push_cast at h
  apply mul_left_cancel₀ two_ne_zero'
  linear_combination X * P.z * h - 2 * X * d⁄dX P.z * P.z_sq

/-- The coefficients of `z^p = (1 - 4 T)^{-p/2}`. -/
theorem coeff_z_pow (p n : ℕ) :
    coeff n (P.z ^ p) = 4 ^ n * (∏ i ∈ range n, ((p : ℝ) / 2 + i)) / n ! := by
  have hrec (n : ℕ) :
      (n + 1 : ℝ) * coeff (n + 1) (P.z ^ p) = (4 * n + 2 * p) * coeff n (P.z ^ p) := by
    have h1 : (1 - 4 * X) * (X * d⁄dX (P.z ^ p)) = 2 * (p : ℝ⟦X⟧) * (X * P.z ^ p) := by
      rw [derivative_pow]
      cases p with
      | zero => simp
      | succ p =>
        simp only [Nat.add_sub_cancel]
        linear_combination (1 - 4 * X) * ((p + 1 : ℕ) : ℝ⟦X⟧) * P.z ^ p * P.X_mul_derivative_z +
          2 * X * ((p + 1 : ℕ) : ℝ⟦X⟧) * P.z ^ (p + 1) * P.z_sq
    have h2 := congrArg (coeff (n + 1)) h1
    have e1 : (1 - 4 * X) * (X * d⁄dX (P.z ^ p)) =
        X * (d⁄dX (P.z ^ p) - C 4 * (X * d⁄dX (P.z ^ p))) := by
      rw [map_ofNat]; ring
    have e2 : 2 * (p : ℝ⟦X⟧) * (X * P.z ^ p) = X * (C (2 * p : ℝ) * P.z ^ p) := by
      rw [map_mul, map_ofNat, map_natCast]; ring
    rw [e1, e2, coeff_succ_X_mul, coeff_succ_X_mul, map_sub, coeff_C_mul, coeff_C_mul,
      coeff_derivative] at h2
    have h3 : coeff n (X * d⁄dX (P.z ^ p)) = n * coeff n (P.z ^ p) := by
      cases n with
      | zero => simp
      | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
    rw [h3] at h2
    linear_combination h2
  induction n with
  | zero => simp [P.constantCoeff_z]
  | succ n ih =>
    have h1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (n ! : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ h1
    rw [hrec, ih, prod_range_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- The coefficients of `W` at `x = 0`. -/
theorem constantCoeff_coeff_W (n : ℕ) :
    constantCoeff (coeff (n + 1) P.W) =
      4 ^ n * (∏ i ∈ range n, ((3 : ℝ) / 2 + i)) / (n + 1)! := by
  have h := congrArg (coeff (n + 1)) P.ev_W
  have h1 : (2 : ℝ⟦X⟧) * ev P.W = C 2 * ev P.W := by rw [map_ofNat]
  have h2 := P.coeff_z_pow 1 (n + 1)
  rw [pow_one] at h2
  rw [h1, coeff_C_mul, map_sub, h2, prod_range_succ'] at h
  have h3 : coeff (n + 1) (ev P.W) = constantCoeff (coeff (n + 1) P.W) := by simp [ev]
  have h4 : ∏ k ∈ range n, (((1 : ℕ) : ℝ) / 2 + ((k + 1 : ℕ) : ℝ)) =
      ∏ i ∈ range n, ((3 : ℝ) / 2 + i) :=
    prod_congr rfl fun i _ ↦ by push_cast; ring
  rw [h3, h4, coeff_one, ite_eq_right (Nat.succ_ne_zero n)] at h
  push_cast at h
  linear_combination h / 2

/-- The coefficients of `W` of positive order in `x`. -/
theorem coeff_coeff_W (n m : ℕ) :
    coeff (m + 1) (coeff (n + 1) P.W) =
      (-1) ^ (m + 1) * 2 * (∏ i ∈ range m, (2 * (n + 1) + i + 1 : ℝ)) / (m + 1)! *
        (4 ^ n * (∏ i ∈ range n, ((m + 4 : ℝ) / 2 + i)) / n !) := by
  have h := congrArg constantCoeff (P.coeff_iterate_dx_W m (n + 1))
  rw [constantCoeff_iterate_derivative, map_mul, constantCoeff_C] at h
  have h1 : constantCoeff (coeff (n + 1) (P.w ^ (m + 1) * dT P.W)) =
      coeff n (P.z ^ (m + 4)) := by
    have e1 : constantCoeff (coeff (n + 1) (P.w ^ (m + 1) * dT P.W)) =
        coeff (n + 1) (P.z ^ (m + 1) * ev (dT P.W)) := by
      rw [z, ← map_pow, ← map_mul, ev, coeff_map]
    have e2 : ev (dT P.W) = X * P.z ^ 3 := by
      have : ev (dT P.W) = X * d⁄dX (ev P.W) := by
        ext k
        rw [ev_dT]
        cases k with
        | zero => simp
        | succ k => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
      have h5 := congrArg (d⁄dX : Derivation ℝ ℝ⟦X⟧ ℝ⟦X⟧) P.ev_W
      have h6 : (d⁄dX : Derivation ℝ ℝ⟦X⟧ ℝ⟦X⟧) (2 : ℝ⟦X⟧) = 0 := by
        simpa using (d⁄dX : Derivation ℝ ℝ⟦X⟧ ℝ⟦X⟧).map_natCast 2
      rw [Derivation.leibniz, h6, map_sub, Derivation.map_one_eq_zero, smul_zero, add_zero,
        sub_zero, smul_eq_mul] at h5
      rw [this]
      apply mul_left_cancel₀ two_ne_zero'
      linear_combination X * h5 + P.X_mul_derivative_z
    have e3 : P.z ^ (m + 1) * (X * P.z ^ 3) = X * P.z ^ (m + 4) := by ring
    rw [e1, e2, e3, coeff_succ_X_mul]
  rw [h1, P.coeff_z_pow] at h
  have h2 : ((m + 1)! : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ h2
  rw [h]
  push_cast
  field_simp

/-! ### The two differential identities -/

/-- The two identities behind the limiting recursion: with `G` the generating function of
`LGT.OneLink.limitSeries`, they say `θ² G = T u` and `θ (∂²G/∂N²) = θu / u`. -/
theorem identities : -(X * (2 * dT P.u + xx * dx P.u)) = xx * dT P.W ∧
    dT P.u = P.u * (xx * P.W - 2 * dT (xx * P.W) - xx * dx (xx * P.W)) := by
  have h1 := der_inv dT P.hp
  have h2 := der_inv dT P.hr
  have h3 := der_inv dx P.hp
  have h4 := der_inv dx P.hr
  simp only [u, W, Derivation.leibniz, smul_eq_mul, h1, h2, h3, h4, map_sub, map_add,
    Derivation.map_one_eq_zero, dx_xx, dT_xx]
  let g : Biv →+* FractionRing Biv := algebraMap _ _
  have hg : Function.Injective g := IsFractionRing.injective _ _
  have a1 := congrArg g P.eq
  have a2 := congrArg g P.hp
  have a3 := congrArg g P.hr
  have a4 := congrArg g P.dT_K
  have a5 := congrArg g P.dx_K
  have a6 : g P.Y ≠ 0 := (map_ne_zero_iff g hg).mpr P.Y_ne_zero
  have a7 : (1 + P.K) ≠ 0 := by
    intro h
    have := congrArg (fun f : Biv ↦ constantCoeff f) h
    simp [P.K_zero] at this
  have a8 : g (1 + P.K) ≠ 0 := (map_ne_zero_iff g hg).mpr a7
  rw [Y] at a4 a5 a6
  constructor <;> apply hg <;>
  · simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_one, map_ofNat, map_zero]
      at a1 a2 a3 a4 a5 a6 a8 ⊢
    generalize g P.K = K at *
    generalize g P.p = p at *
    generalize g P.r = r at *
    generalize g (dT P.K) = a at *
    generalize g (dx P.K) = b at *
    generalize g X = T at *
    generalize g xx = x at *
    have c1 : 1 - K ≠ 0 := right_ne_zero_of_mul_eq_one a2
    have c2 : 1 - K + x * (1 + K) ≠ 0 := right_ne_zero_of_mul_eq_one a3
    have c3 : 1 - K ^ 2 ≠ 0 := by
      have : 1 - K ^ 2 = (1 - K) * (1 + K) := by ring
      rw [this]; exact mul_ne_zero c1 a8
    obtain rfl : p = 1 / (1 - K) := by field_simp; exact a2
    obtain rfl : r = 1 / (1 - K + x * (1 + K)) := by field_simp; exact a3
    obtain rfl : T = K * (1 - K + x * (1 + K)) ^ 2 / (1 - K ^ 2) ^ 2 := by
      field_simp; exact a1.symm
    obtain ⟨D, hD⟩ : ∃ D, D = (1 - K) ^ 3 + x * (1 + K) ^ 3 := ⟨_, rfl⟩
    have hY : (1 - K + x * (1 + K)) ^ 2 + 2 * K * (1 - K + x * (1 + K)) * (x - 1) +
        4 * (K * (1 - K + x * (1 + K)) ^ 2 / (1 - K ^ 2) ^ 2) * K * (1 - K ^ 2) =
        (1 - K + x * (1 + K)) * D / (1 - K ^ 2) := by
      rw [hD]
      field_simp
      ring
    rw [hY] at a4 a5 a6
    have hD0 : D ≠ 0 := by
      rintro rfl
      simp at a6
    obtain rfl : a = K * (1 - K + x * (1 + K)) * (1 - K ^ 2) / D := by
      apply mul_right_cancel₀ a6
      rw [a4]
      field_simp
    obtain rfl : b = -(2 * K * (1 + K) * (1 - K ^ 2)) / D := by
      apply mul_right_cancel₀ a6
      rw [a5]
      field_simp
    clear a1 a2 a3 a4 a5 a6 hY
    field_simp
    rw [hD]
    ring

end Param

end LGT.OneLink

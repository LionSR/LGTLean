/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
draft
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
    rw [← sum_antidiagonal_swap]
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
  ((X : Biv) • (derivative : Derivation ℝ⟦X⟧ Biv Biv)).restrictScalars ℝ

/-- The variable `x` of `ℝ⟦x⟧⟦T⟧`. -/
noncomputable def xx : Biv := C X

theorem coeff_dx (f : Biv) (n : ℕ) : coeff n (dx f) = d⁄dX (coeff n f) := by simp [dx]

theorem coeff_dT (f : Biv) (n : ℕ) : coeff n (dT f) = (n : ℝ⟦X⟧) * coeff n f := by
  change coeff n (X * d⁄dX f) = _
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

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
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' Φ k]
      exact hΦ k _ _ ih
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

end LGT.OneLink

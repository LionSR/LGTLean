/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The shift operator on formal genus expansions

The coefficients of the genus expansion of the Gross–Witten–Wadia model in the gapped phase are
Laurent polynomials in `s = √(1 - ξ)`, `ξ = 1/g`. On these `d/dξ` is the derivation
`LGT.OneLink.Genus.dxi`, `s^k ↦ -(k/2) s^{k-2}`. A formal genus expansion is a power series
`f(ξ, h)` in `h` with such coefficients. Its shift `f(ξ + c h, h)`, `c` a real number, is defined
by Taylor's formula, `∑_j (c h)^j / j! ∂_ξ^j f`.

## Main definitions

* `LGT.OneLink.Genus.Lau`, `LGT.OneLink.Genus.Ser`: the coefficients and the formal series.
* `LGT.OneLink.Genus.dxi`: the derivation `d/dξ`.
* `LGT.OneLink.Genus.shiftHom`: the shift, as a ring homomorphism.

## Main results

* `LGT.OneLink.Genus.dxi_mul`: Leibniz's rule.
* `LGT.OneLink.Genus.shiftHom_shiftHom`: the shifts by `c h` and `c' h` compose to that by
  `(c + c') h`.
-/

open Finset

open scoped Nat LaurentPolynomial

namespace LGT.OneLink.Genus

/-- Laurent polynomials in `s = √(1 - ξ)`. -/
abbrev Lau : Type := ℝ[T;T⁻¹]

open LaurentPolynomial (T)

/-- `d/dξ` on Laurent polynomials in `s = √(1 - ξ)`, as a linear map. -/
noncomputable def dxi : Lau →ₗ[ℝ] Lau :=
  (Finsupp.lsum ℝ fun k : ℤ ↦ LinearMap.toSpanSingleton ℝ Lau
    (LaurentPolynomial.C (-(k : ℝ) / 2) * T (k - 2))) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

theorem dxi_C_mul_T (r : ℝ) (k : ℤ) : dxi (LaurentPolynomial.C r * T k) =
    LaurentPolynomial.C (r * (-(k : ℝ) / 2)) * T (k - 2) := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, dxi, LinearMap.comp_apply]
  change Finsupp.lsum ℝ _ (Finsupp.single k r) = _
  rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, LaurentPolynomial.smul_eq_C_mul,
    ← mul_assoc, ← map_mul]

theorem dxi_T (k : ℤ) : dxi (T k) = LaurentPolynomial.C (-(k : ℝ) / 2) * T (k - 2) := by
  have h := dxi_C_mul_T 1 k
  rwa [map_one, one_mul, one_mul] at h

/-- Leibniz's rule for `d/dξ`. -/
theorem dxi_mul (f g : Lau) : dxi (f * g) = dxi f * g + f * dxi g := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add]; ring
  | C_mul_T k r =>
    induction g using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add]; ring
    | C_mul_T l t =>
      have e : LaurentPolynomial.C r * T k * (LaurentPolynomial.C t * T l) =
          LaurentPolynomial.C (r * t) * T (k + l) := by
        rw [map_mul, LaurentPolynomial.T_add]; ring
      rw [e, dxi_C_mul_T, dxi_C_mul_T, dxi_C_mul_T]
      have e1 : (T (k + l - 2) : Lau) = T k * T l * T (-2) := by
        rw [LaurentPolynomial.T_sub, LaurentPolynomial.T_add]
      have e2 : (T (k - 2) : Lau) = T k * T (-2) := LaurentPolynomial.T_sub _ _
      have e3 : (T (l - 2) : Lau) = T l * T (-2) := LaurentPolynomial.T_sub _ _
      rw [e1, e2, e3]
      have e4 : r * t * (-((k + l : ℤ) : ℝ) / 2) = r * (-(k : ℝ) / 2) * t +
          r * (t * (-(l : ℝ) / 2)) := by push_cast; ring
      rw [e4, map_add, map_mul, map_mul LaurentPolynomial.C r (t * _)]
      ring

/-- The Taylor coefficient `c^j / j! · d^j/dξ^j`, as a linear map on Laurent polynomials in `s`. -/
noncomputable def taylor (c : ℝ) (j : ℕ) : Lau →ₗ[ℝ] Lau := (c ^ j / j !) • dxi ^ j

theorem taylor_zero (c : ℝ) (f : Lau) : taylor c 0 f = f := by simp [taylor]

theorem taylor_succ (c : ℝ) (j : ℕ) (f : Lau) :
    ((j : ℝ) + 1) • taylor c (j + 1) f = c • dxi (taylor c j f) := by
  rw [taylor, taylor, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, pow_succ' dxi,
    smul_smul, smul_smul, Module.End.mul_apply]
  congr 1
  rw [Nat.factorial_succ, pow_succ]
  have : (j ! : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Leibniz's rule for the Taylor coefficients: `T_j(f g) = ∑_{i + k = j} T_i(f) T_k(g)`. -/
theorem taylor_mul (c : ℝ) (j : ℕ) (f g : Lau) :
    taylor c j (f * g) = ∑ p ∈ antidiagonal j, taylor c p.1 f * taylor c p.2 g := by
  induction j with
  | zero => simp [taylor_zero]
  | succ j ih =>
    have h0 : ((j : ℝ) + 1) ≠ 0 := by positivity
    apply smul_right_injective Lau h0
    simp only
    rw [taylor_succ, ih, map_sum, smul_sum, smul_sum]
    have h1 : ∀ p ∈ antidiagonal j, c • dxi (taylor c p.1 f * taylor c p.2 g) =
        ((p.1 : ℝ) + 1) • (taylor c (p.1 + 1) f * taylor c p.2 g) +
          ((p.2 : ℝ) + 1) • (taylor c p.1 f * taylor c (p.2 + 1) g) := fun p _ ↦ by
      have a1 := taylor_succ c p.1 f
      have a2 := taylor_succ c p.2 g
      rw [dxi_mul, smul_add, ← smul_mul_assoc c, ← a1, smul_mul_assoc, ← mul_smul_comm c, ← a2,
        mul_smul_comm]
    have h2 : ∀ p ∈ antidiagonal (j + 1), ((j : ℝ) + 1) • (taylor c p.1 f * taylor c p.2 g) =
        (p.1 : ℝ) • (taylor c p.1 f * taylor c p.2 g) +
          (p.2 : ℝ) • (taylor c p.1 f * taylor c p.2 g) := fun p hp ↦ by
      rw [← add_smul]
      congr 1
      have := mem_antidiagonal.1 hp
      exact_mod_cast this.symm
    rw [sum_congr rfl h1, sum_congr rfl h2, sum_add_distrib, sum_add_distrib,
      Finset.Nat.sum_antidiagonal_succ
        (f := fun p ↦ (p.1 : ℝ) • (taylor c p.1 f * taylor c p.2 g)),
      Finset.Nat.sum_antidiagonal_succ'
        (f := fun p ↦ (p.2 : ℝ) • (taylor c p.1 f * taylor c p.2 g))]
    simp

/-! ### Power series -/

open PowerSeries (coeff X)

/-- Formal power series in `h` with coefficients in the Laurent polynomials in `s`. -/
abbrev Ser : Type := PowerSeries Lau

/-- The shift `f(ξ, h) ↦ f(ξ + c h, h)`, as an additive map: the coefficient of `h^m` is
`∑_{j + i = m} c^j / j! · d^j f_i / dξ^j`. -/
noncomputable def shiftAdd (c : ℝ) : Ser →+ Ser where
  toFun f := PowerSeries.mk fun m ↦ ∑ p ∈ antidiagonal m, taylor c p.1 (coeff p.2 f)
  map_zero' := by ext m : 1; simp
  map_add' f g := by ext m : 1; simp [sum_add_distrib]

theorem coeff_shiftAdd (c : ℝ) (m : ℕ) (f : Ser) :
    coeff m (shiftAdd c f) = ∑ p ∈ antidiagonal m, taylor c p.1 (coeff p.2 f) := by
  change coeff m (PowerSeries.mk fun m ↦ ∑ p ∈ antidiagonal m, taylor c p.1 (coeff p.2 f)) = _
  rw [PowerSeries.coeff_mk]

theorem shiftAdd_X_mul (c : ℝ) (f : Ser) : shiftAdd c (X * f) = X * shiftAdd c f := by
  ext m : 1
  cases m with
  | zero => simp [coeff_shiftAdd]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_shiftAdd, coeff_shiftAdd,
      Finset.Nat.sum_antidiagonal_succ']
    simp [PowerSeries.coeff_succ_X_mul]

/-- Two additive maps on the formal series which commute with the multiplication by `h` and agree on
constant series are equal. -/
theorem ext_of_X {Φ Ψ : Ser → Ser} (aΦ : ∀ f g, Φ (f + g) = Φ f + Φ g)
    (aΨ : ∀ f g, Ψ (f + g) = Ψ f + Ψ g) (hΦ : ∀ f, Φ (X * f) = X * Φ f)
    (hΨ : ∀ f, Ψ (X * f) = X * Ψ f)
    (h : ∀ a, Φ (PowerSeries.C a) = Ψ (PowerSeries.C a)) (f : Ser) : Φ f = Ψ f := by
  ext m : 1
  induction m generalizing f with
  | zero =>
    obtain ⟨f', hf⟩ : ∃ f', f = PowerSeries.C (coeff 0 f) + X * f' :=
      ⟨PowerSeries.mk fun m ↦ coeff (m + 1) f, by
        ext n : 1; cases n <;> simp [PowerSeries.coeff_succ_X_mul]⟩
    rw [hf, aΦ, aΨ, hΦ, hΨ, h]; simp
  | succ m ih =>
    obtain ⟨f', hf⟩ : ∃ f', f = PowerSeries.C (coeff 0 f) + X * f' :=
      ⟨PowerSeries.mk fun m ↦ coeff (m + 1) f, by
        ext n : 1; cases n <;> simp [PowerSeries.coeff_succ_X_mul]⟩
    rw [hf, aΦ, aΨ, hΦ, hΨ, h, map_add, map_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, ih]

theorem coeff_shiftAdd_C (c : ℝ) (m : ℕ) (a : Lau) :
    coeff m (shiftAdd c (PowerSeries.C a)) = taylor c m a := by
  rw [coeff_shiftAdd, sum_eq_single (m, 0)]
  · simp
  · rintro ⟨i, j⟩ hp hne
    have : j ≠ 0 := by
      rintro rfl
      exact hne (by have := mem_antidiagonal.1 hp; simp_all)
    simp [PowerSeries.coeff_C, this]
  · simp

/-- The shift is multiplicative. -/
theorem shiftAdd_mul (c : ℝ) (f g : Ser) : shiftAdd c (f * g) = shiftAdd c f * shiftAdd c g := by
  -- constants
  have h1 : ∀ a b : Lau, shiftAdd c (PowerSeries.C a * PowerSeries.C b) =
      shiftAdd c (PowerSeries.C a) * shiftAdd c (PowerSeries.C b) := fun a b ↦ by
    ext m : 1
    rw [← map_mul, coeff_shiftAdd_C, PowerSeries.coeff_mul, taylor_mul]
    exact sum_congr rfl fun p _ ↦ by rw [coeff_shiftAdd_C, coeff_shiftAdd_C]
  have h2 : ∀ (a : Lau) (g : Ser), shiftAdd c (PowerSeries.C a * g) =
      shiftAdd c (PowerSeries.C a) * shiftAdd c g := fun a g ↦ by
    refine ext_of_X (Φ := fun g ↦ shiftAdd c (PowerSeries.C a * g))
      (Ψ := fun g ↦ shiftAdd c (PowerSeries.C a) * shiftAdd c g) (fun f g ↦ ?_) (fun f g ↦ ?_)
      (fun f ↦ ?_) (fun f ↦ ?_) (h1 a) g
    · rw [mul_add, map_add]
    · rw [map_add, mul_add]
    · rw [mul_left_comm, shiftAdd_X_mul]
    · rw [shiftAdd_X_mul, mul_left_comm]
  refine ext_of_X (Φ := fun f ↦ shiftAdd c (f * g)) (Ψ := fun f ↦ shiftAdd c f * shiftAdd c g)
    (fun f f' ↦ ?_) (fun f f' ↦ ?_) (fun f ↦ ?_) (fun f ↦ ?_) (fun a ↦ h2 a g) f
  · rw [add_mul, map_add]
  · rw [map_add, add_mul]
  · rw [mul_assoc, shiftAdd_X_mul]
  · rw [shiftAdd_X_mul, mul_assoc]

theorem dxi_one : dxi (1 : Lau) = 0 := by
  rw [← LaurentPolynomial.T_zero, dxi_T]; simp

/-- **The shift** `ξ ↦ ξ + c h` is a ring homomorphism. -/
noncomputable def shiftHom (c : ℝ) : Ser →+* Ser :=
  { shiftAdd c with
    map_one' := by
      change shiftAdd c 1 = 1
      ext m : 1
      rw [← map_one PowerSeries.C, coeff_shiftAdd_C, PowerSeries.coeff_C]
      cases m with
      | zero => simp [taylor_zero]
      | succ m => simp [taylor, pow_succ, dxi_one]
    map_mul' := shiftAdd_mul c }

theorem coeff_shiftHom (c : ℝ) (m : ℕ) (f : Ser) :
    coeff m (shiftHom c f) = ∑ p ∈ antidiagonal m, taylor c p.1 (coeff p.2 f) :=
  coeff_shiftAdd c m f

theorem shiftHom_X_mul (c : ℝ) (f : Ser) : shiftHom c (X * f) = X * shiftHom c f :=
  shiftAdd_X_mul c f

/-- The shifts by `c' h` and `c h` compose to the shift by `(c + c') h`. -/
theorem shiftHom_shiftHom (c c' : ℝ) (f : Ser) :
    shiftHom c (shiftHom c' f) = shiftHom (c + c') f := by
  refine ext_of_X (Φ := fun f ↦ shiftAdd c (shiftAdd c' f)) (Ψ := shiftAdd (c + c'))
    (fun f g ↦ ?_) (map_add _) (fun f ↦ ?_) (shiftAdd_X_mul _) (fun a ↦ ?_) f
  · rw [map_add, map_add]
  · rw [shiftAdd_X_mul, shiftAdd_X_mul]
  · ext m : 1
    rw [coeff_shiftAdd, coeff_shiftAdd_C]
    have h1 : ∀ p ∈ antidiagonal m, taylor c p.1 (coeff p.2 (shiftAdd c' (PowerSeries.C a))) =
        ((c ^ p.1 / p.1 !) * (c' ^ p.2 / p.2 !)) • (dxi ^ m) a := fun p hp ↦ by
      rw [coeff_shiftAdd_C, taylor, taylor, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
        smul_smul, ← Module.End.mul_apply, ← pow_add, mem_antidiagonal.1 hp]
    rw [sum_congr rfl h1, ← sum_smul, taylor, LinearMap.smul_apply]
    congr 1
    rw [(Commute.all c c').add_pow', sum_div]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [nsmul_eq_mul, ← mem_antidiagonal.1 hp]
    have h5 : (((p.1 + p.2).choose p.1 : ℕ) : ℝ) * p.1 ! * p.2 ! = (p.1 + p.2)! := by
      rw [Nat.choose_symm_add]
      exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
    have h2 : ((p.1 + p.2)! : ℝ) ≠ 0 := by positivity
    have h3 : (p.1 ! : ℝ) ≠ 0 := by positivity
    have h4 : (p.2 ! : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination -(c ^ p.1 * c' ^ p.2) * h5

/-- The shift by `0` is the identity. -/
theorem shiftHom_zero (f : Ser) : shiftHom 0 f = f := by
  ext m : 1
  rw [coeff_shiftHom, sum_eq_single (0, m)]
  · simp [taylor_zero]
  · rintro ⟨i, j⟩ hp hne
    have : i ≠ 0 := by
      rintro rfl
      exact hne (by have := mem_antidiagonal.1 hp; simp_all)
    simp [taylor, this]
  · simp

end LGT.OneLink.Genus

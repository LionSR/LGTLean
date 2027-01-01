/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.GenusExpansion
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# The form of the genus expansion of the Wilson loop in the gapped phase

The Wilson loop of the one-plaquette integral of `U(N)` is
`⟨Tr U⟩ = (x / 2)(1 - α_N²)(1 + α_{N+1} α_{N-1})`, exactly at finite `N`
(`LGT.OneLink.integral_re_trace` in `LGTLean.Examples.OneLink.PlaquettePainleve`).  With
`h = 1/x`, `ξ = N/x = 1/g` and the formal solution `α` of discrete Painlevé II, the coefficient of
`N^{-m}` in `⟨Tr U⟩ / N` is `(ξ^{m-1} / 2) Y_m`, where
`Y = (1 - α²)(1 + α(ξ + h) α(ξ - h)) = ∑ Y_m h^m`.

* `genus_form` : for `p ≥ 2` there is a polynomial `P` of degree at most `p - 2` such that the
  coefficient of `N^{-2p}` equals `P(g) / (g - 1)^{3p-2}` for every `g > 1`.
* `genus_zero`, `genus_one`, `genus_odd` : the coefficients of `N^0` and `N^{-2}` are
  `1 - 1/(2g)` and `-1/(8 g (g - 1))`, and those of odd order vanish.

Together these are Eq. (3.43) of E. Alfinito and M. Beccaria, arXiv:1707.09625, stated there as an
observation on the first terms and used as an ansatz; the end of Section 3.3 says that "such
expressions should be proved rigorously".  As in the source, `W_1` is the formal series obtained
from the recursion of Periwal and Shevitz.  That this series is asymptotic to the integral as
`N → ∞` at fixed `g > 1` is proved in `LGTLean.Examples.OneLink.GenusAsymptotics`.

The mechanism is a cancellation: `u = α(ξ) α(ξ + h)` equals `1 - ξ - h/2` up to terms of lower
weight (`IsGenusSolution.bd_u`), so that `α² α(ξ + h) α(ξ - h)` contributes no term of top weight
of order larger than two.
-/

open Finset

open scoped LaurentPolynomial Polynomial

namespace LGT.OneLink.Genus

open LaurentPolynomial (T)

open PowerSeries (coeff X)

variable {lo hi e lo' hi' e' : ℤ} {f g : Ser}

/-! ### Cancellation of the top weight -/

/-- Division by a series with leading term `s` respects the weights. -/
theorem Bd.of_mul {A v : Ser} (hA : Bd 1 1 1 A) (h0 : coeff 0 A = T 1)
    (h : Bd (lo + 1) (hi + 1) (e + 1) (A * v)) : Bd lo hi e v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have h1 := h m
    have h2 : (T (-1) : Lau) * T 1 = 1 := by rw [← LaurentPolynomial.T_add]; simp
    have key : ∃ R ∈ lau (lo + 1 - 3 * m) (hi + 1 - 2 * m) (e + 1),
        coeff m (A * v) = T 1 * coeff m v + R := by
      rw [PowerSeries.coeff_mul]
      cases m with
      | zero => exact ⟨0, Submodule.zero_mem _, by simp [h0]⟩
      | succ m =>
        rw [Finset.Nat.sum_antidiagonal_succ, h0]
        refine ⟨_, Submodule.sum_mem _ fun p hp ↦ ?_, rfl⟩
        have := mem_antidiagonal.1 hp
        exact lau_mono (by push_cast; omega) (by push_cast; omega) (by simp [add_comm])
          (mul_mem_lau (hA (p.1 + 1)) (ih p.2 (by omega)))
    obtain ⟨R, hR, e1⟩ := key
    have e2 : coeff m v = T (-1) * (coeff m (A * v) - R) := by
      rw [e1]; linear_combination -coeff m v * h2
    rw [e2]
    exact lau_mono (by omega) (by omega) (by simp)
      (mul_mem_lau (T_mem_lau (le_refl (-1)) (le_refl (-1)) (by norm_num : (2 : ℤ) ∣ -1 - (-1)))
        (Submodule.sub_mem _ h1 hR))

/-- The operator `1 + S_c` respects the weights in both directions. -/
theorem Bd.of_add_shift {w : Ser} (c : ℝ) (h : Bd lo hi e (w + shiftHom c w)) : Bd lo hi e w := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have h1 := h m
    have key : ∃ R ∈ lau (lo - 3 * m) (hi - 2 * m) e,
        coeff m (w + shiftHom c w) = (2 : ℝ) • coeff m w + R := by
      rw [map_add, coeff_shiftHom]
      cases m with
      | zero => exact ⟨0, Submodule.zero_mem _, by simp [taylor_zero, two_smul]⟩
      | succ m =>
        rw [Finset.Nat.sum_antidiagonal_succ, taylor_zero, ← add_assoc, two_smul]
        refine ⟨_, Submodule.sum_mem _ fun p hp ↦ ?_, rfl⟩
        have := mem_antidiagonal.1 hp
        exact lau_mono (by push_cast; omega) (by push_cast; omega) (by simp)
          (taylor_mem_lau c (p.1 + 1) (ih p.2 (by omega)))
    obtain ⟨R, hR, e1⟩ := key
    have e2 : coeff m w = (1 / 2 : ℝ) • (coeff m (w + shiftHom c w) - R) := by
      rw [e1, add_sub_cancel_right, smul_smul]; norm_num
    rw [e2]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ h1 hR)

/-- The constant `1/2`. -/
noncomputable def half : Ser := PowerSeries.C (LaurentPolynomial.C (1 / 2))

theorem two_mul_half : 2 * half = 1 := by
  have h : (2 : Ser) = PowerSeries.C (LaurentPolynomial.C 2) := by
    rw [map_ofNat, map_ofNat]
  rw [half, h, ← map_mul, ← map_mul]
  norm_num

theorem shiftHom_half (c : ℝ) : shiftHom c half = half := by
  have h1 : shiftHom c (2 * half) = 2 * half := by rw [two_mul_half, map_one]
  rw [map_mul, map_ofNat] at h1
  linear_combination half * h1 - (shiftHom c half - half) * two_mul_half

theorem shiftHom_y : shiftHom (-1) y = y + X := by
  ext m : 1
  rw [coeff_shiftHom, y, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
  have h1 : taylor (-1) 1 (T 2) = 1 := by
    simp [taylor, dxi_T]
  match m with
  | 0 => simp [taylor_zero]
  | 1 => simp [Finset.Nat.antidiagonal_succ, h1, PowerSeries.coeff_C]
  | m + 2 =>
    simp only [Nat.reduceEqDiff, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ite_false,
      add_zero]
    refine sum_eq_zero fun p hp ↦ ?_
    have := mem_antidiagonal.1 hp
    rw [PowerSeries.coeff_C]
    split_ifs with h
    · have h2 : p.1 = m + 2 := by omega
      rw [h2, taylor, LinearMap.smul_apply, pow_succ dxi, pow_succ dxi, Module.End.mul_apply,
        Module.End.mul_apply, dxi_T]
      have : dxi (LaurentPolynomial.C (-((2 : ℤ) : ℝ) / 2) * T (2 - 2)) = 0 := by
        rw [dxi_C_mul_T]; simp
      rw [this, map_zero, smul_zero]
    · rw [map_zero]

theorem bd_X_half : Bd 2 2 0 (X * half) := fun m ↦ by
  have h1 : (X : Ser) * half = X ^ 1 * half := by rw [pow_one]
  rw [h1, half, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C]
  split_ifs with h h'
  · obtain rfl : m = 1 := by omega
    rw [← mul_one (LaurentPolynomial.C _), ← LaurentPolynomial.smul_eq_C_mul,
      ← LaurentPolynomial.T_zero]
    exact Submodule.smul_mem _ _ (T_mem_lau (by simp) (by simp) (by simp))
  · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

/-- **The cancellation**: `α(ξ) α(ξ + h) = 1 - ξ - h/2` up to terms of lower weight. -/
theorem IsGenusSolution.bd_u (hf : IsGenusSolution f) :
    Bd 2 0 0 (f * shiftHom 1 f - (y - X * half)) := by
  have hb := hf.bd
  have hE := hf.eq
  rw [painleve] at hE
  have hss : shiftHom (-1) (shiftHom 1 f) = f := by
    rw [shiftHom_shiftHom]; simp [shiftHom_zero]
  have hSX : shiftHom (-1) (X * half) = X * half := by rw [shiftHom_X_mul, shiftHom_half]
  refine Bd.of_add_shift (-1) ?_
  refine Bd.of_mul hb hf.init ?_
  have e1 : f * (f * shiftHom 1 f - (y - X * half) +
      shiftHom (-1) (f * shiftHom 1 f - (y - X * half))) =
        shiftHom 1 f + shiftHom (-1) f - 2 * f := by
    rw [map_sub, map_sub, map_mul, hss, hSX, shiftHom_y]
    linear_combination -hE + f * X * two_mul_half
  rw [e1]
  exact hb.diff_two

/-- `Y = (1 - α²)(1 + α(ξ + h) α(ξ - h))`, so that `⟨Tr U⟩ = Y / (2 h)`. -/
noncomputable def wilsonSer (f : Ser) : Ser := (1 - f ^ 2) * (1 + shiftHom 1 f * shiftHom (-1) f)

/-- `Y = 1 - (1 - ξ)² + h²/4` up to terms of lower weight. -/
theorem IsGenusSolution.bd_wilson (hf : IsGenusSolution f) :
    Bd 4 2 0 (wilsonSer f - (1 - y ^ 2 + (X * half) ^ 2)) := by
  have hb := hf.bd
  have hu := hf.bd_u
  have hss : shiftHom (-1) (shiftHom 1 f) = f := by
    rw [shiftHom_shiftHom]; simp [shiftHom_zero]
  have hSX : shiftHom (-1) (X * half) = X * half := by rw [shiftHom_X_mul, shiftHom_half]
  set w := f * shiftHom 1 f - (y - X * half) with hw
  have hw' : shiftHom (-1) w = f * shiftHom (-1) f - (y + X * half) := by
    rw [hw, map_sub, map_sub, map_mul, hss, hSX, shiftHom_y]
    linear_combination X * two_mul_half
  have hu' := hu.shift (-1)
  have e : wilsonSer f - (1 - y ^ 2 + (X * half) ^ 2) =
      (f * (shiftHom 1 f + shiftHom (-1) f - 2 * f) + (shiftHom 1 f - f) * (shiftHom (-1) f - f)) -
        (w * (y + X * half) + (y - X * half) * shiftHom (-1) w + w * shiftHom (-1) w) := by
    rw [hw', hw, wilsonSer]; ring
  rw [e]
  refine Bd.sub (Bd.add ?_ ?_) (Bd.add (Bd.add ?_ ?_) ?_)
  · exact (hb.mul hb.diff_two).mono (by norm_num) (by norm_num) (by norm_num)
  · exact ((hb.diff 1).mul (hb.diff (-1))).mono (by norm_num) (by norm_num) (by norm_num)
  · exact (hu.mul (bd_y.add bd_X_half)).mono (by norm_num) (by norm_num) (by norm_num)
  · exact ((bd_y.sub bd_X_half).mul hu').mono (by norm_num) (by norm_num) (by norm_num)
  · exact (hu.mul hu').mono (by norm_num) (by norm_num) (by norm_num)

/-! ### The value at `ξ = 0` -/

/-- The value of a Laurent polynomial in `s` at `s`. -/
noncomputable def ev (u : ℝˣ) : Lau →+* ℝ := LaurentPolynomial.eval₂ (RingHom.id ℝ) u

theorem ev_T (u : ℝˣ) (k : ℤ) : ev u (T k) = (u : ℝ) ^ k := by
  rw [ev, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val]

theorem ev_C (u : ℝˣ) (r : ℝ) : ev u (LaurentPolynomial.C r) = r := by
  rw [ev, LaurentPolynomial.eval₂_C, RingHom.id_apply]

/-- `Y` vanishes at `ξ = 0`, to all orders. -/
theorem IsGenusSolution.ev_one (hf : IsGenusSolution f) (m : ℕ) :
    ev 1 (coeff m (wilsonSer f)) = 0 := by
  let φ : Ser →+* PowerSeries ℝ := PowerSeries.map (ev 1)
  have hy : φ y = 1 := by
    rw [y, PowerSeries.map_C, ev_T]; simp
  have hE := congrArg φ hf.eq
  rw [painleve] at hE
  simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, map_zero, hy] at hE
  rw [sub_self, mul_zero, zero_mul, sub_zero] at hE
  have h1 : 1 - φ f ^ 2 = 0 := by
    refine (mul_eq_zero.1 hE).resolve_right fun h ↦ ?_
    have h2 := congrArg (coeff 0) h
    rw [map_add, PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_shiftHom, coeff_shiftHom,
      map_zero] at h2
    simp only [Finset.Nat.antidiagonal_zero, sum_singleton, taylor_zero, hf.init, ev_T] at h2
    norm_num at h2
  have h2 : φ (wilsonSer f) = 0 := by
    rw [wilsonSer, map_mul, map_sub, map_one, map_pow, h1, zero_mul]
  have h3 := congrArg (coeff m) h2
  rwa [PowerSeries.coeff_map, map_zero] at h3

/-! ### The coefficients as polynomials -/

theorem exists_polynomial {a : ℤ} {n : ℕ} {F : Lau} (hF : F ∈ lau a (a + 2 * n) a) :
    ∃ q : ℝ[X], q.natDegree ≤ n ∧ ∀ u : ℝˣ, ev u F = (u : ℝ) ^ a * q.eval ((u : ℝ) ^ 2) := by
  induction hF using Submodule.span_induction with
  | zero => exact ⟨0, by simp, fun u ↦ by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp, hp'⟩ := hx
    obtain ⟨q, hq, hq'⟩ := hy
    exact ⟨p + q, Polynomial.natDegree_add_le_of_degree_le hp hq, fun u ↦ by
      rw [map_add, hp', hq', Polynomial.eval_add, mul_add]⟩
  | smul r x _ hx =>
    obtain ⟨p, hp, hp'⟩ := hx
    refine ⟨Polynomial.C r * p, (Polynomial.natDegree_C_mul_le _ _).trans hp, fun u ↦ ?_⟩
    rw [LaurentPolynomial.smul_eq_C_mul, map_mul, ev_C, hp', Polynomial.eval_mul,
      Polynomial.eval_C]
    ring
  | mem x hx =>
    obtain ⟨k, h1, h2, ⟨i, h3⟩, rfl⟩ := hx
    refine ⟨Polynomial.X ^ i.toNat, ?_, fun u ↦ ?_⟩
    · rw [Polynomial.natDegree_X_pow]; omega
    · have e : k = a + ((2 * i.toNat : ℕ) : ℤ) := by push_cast; omega
      rw [ev_T, Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul, e, zpow_add₀ u.ne_zero,
        zpow_natCast]

/-- `s = √(1 - 1/g)` for `g > 1`. -/
noncomputable def sUnit (g : ℝ) (hg : 1 < g) : ℝˣ :=
  Units.mk0 √(1 - 1 / g) (Real.sqrt_ne_zero'.2 (sub_pos.2 ((div_lt_one (by linarith)).2 hg)))

/-- A Laurent polynomial in `s` with even exponents between `-2 b` and `2 (n + 1 - b)` that vanishes
at `s = 1` is `(g / (g - 1))^b P(g) / g^{n+1}` with a polynomial `P` of degree at most `n`. -/
theorem exists_form {F : Lau} {b n : ℕ} {a c : ℤ} (hF : F ∈ lau a c 0) (ha : -2 * (b : ℤ) ≤ a)
    (hc : c ≤ 2 * ((n : ℤ) + 1 - b)) (h1 : ev 1 F = 0) :
    ∃ P : ℝ[X], P.natDegree ≤ n ∧ ∀ g (hg : 1 < g),
      ev (sUnit g hg) F = (g / (g - 1)) ^ b * (P.eval g / g ^ (n + 1)) := by
  have h2 : F ∈ lau (-2 * b) (-2 * b + 2 * ((n + 1 : ℕ) : ℤ)) (-2 * b) :=
    lau_mono ha (by push_cast; omega) (by omega) hF
  obtain ⟨q, hq, hq'⟩ := exists_polynomial h2
  have hq1 : q.IsRoot 1 := by
    have := hq' 1
    rw [h1] at this
    simpa using this.symm
  obtain ⟨r, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hq1
  have hr : r.natDegree ≤ n := by
    rcases eq_or_ne r 0 with rfl | h0
    · simp
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero 1) h0,
      Polynomial.natDegree_X_sub_C] at hq
    omega
  refine ⟨∑ i ∈ range (n + 1), Polynomial.C (-r.coeff i) *
    ((Polynomial.X - Polynomial.C 1) ^ i * Polynomial.X ^ (n - i)), ?_, fun g hg ↦ ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
    have := mem_range.1 hi
    omega
  · have hg0 : 0 < g := by linarith
    have hg1 : 0 < g - 1 := by linarith
    have hs : 0 < 1 - 1 / g := sub_pos.2 ((div_lt_one hg0).2 hg)
    have hs' : 1 - 1 / g = (g - 1) / g := by field_simp
    have e1 : √(1 - 1 / g) ^ (-2 * (b : ℤ)) = (g / (g - 1)) ^ b := by
      rw [show (-2 * (b : ℤ)) = 2 * (-(b : ℤ)) by ring, zpow_mul,
        zpow_ofNat, Real.sq_sqrt hs.le, zpow_neg, zpow_natCast, hs', ← inv_pow, inv_div]
    rw [hq', sUnit, Units.val_mk0, Real.sq_sqrt hs.le, e1, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hr), hs']
    have e3 : g ^ n * ∑ i ∈ range (n + 1), r.coeff i * ((g - 1) / g) ^ i =
        ∑ i ∈ range (n + 1), r.coeff i * ((g - 1) ^ i * g ^ (n - i)) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      have : g ^ n = g ^ i * g ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hi))]
      rw [this, div_pow]
      field_simp
    have e4 : ∑ i ∈ range (n + 1), (Polynomial.C (-r.coeff i) *
        ((Polynomial.X - Polynomial.C 1) ^ i * Polynomial.X ^ (n - i))).eval g =
          -∑ i ∈ range (n + 1), r.coeff i * ((g - 1) ^ i * g ^ (n - i)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X]
      ring
    rw [e4, ← e3]
    set R := ∑ i ∈ range (n + 1), r.coeff i * ((g - 1) / g) ^ i
    field_simp
    ring

/-- The coefficient of `N^{-m}` in `F / (2 N h)`, `F = ∑ F_m h^m`, at coupling `g = 1/ξ`; note that
`h = 1/(N g)`. -/
noncomputable def traceCoeff (F : Ser) (m : ℕ) (g : ℝ) (hg : 1 < g) : ℝ :=
  (1 / g) ^ ((m : ℤ) - 1) / 2 * ev (sUnit g hg) (coeff m F)

/-- The coefficient of `N^{-m}` in `⟨Tr U⟩ / N` at coupling `g = 1/ξ`, for a formal solution `f` of
discrete Painlevé II. -/
noncomputable def wilsonCoeff (f : Ser) : ℕ → ∀ g : ℝ, 1 < g → ℝ := traceCoeff (wilsonSer f)

theorem coeff_rest {m : ℕ} (hm : 3 ≤ m) : coeff m (1 - y ^ 2 + (X * half) ^ 2 : Ser) = 0 := by
  have h1 : (X * half) ^ 2 = X ^ 2 * PowerSeries.C (LaurentPolynomial.C (1 / 2) ^ 2) := by
    rw [mul_pow, half, map_pow]
  rw [h1, y, ← map_pow, map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
  simp

/-- **The form of the genus expansion**: for `p ≥ 2` the coefficient of `N^{-2p}` in the formal
expansion of `⟨Tr U⟩ / N` at coupling `g > 1` is `P(g) / (g - 1)^{3p-2}` with a polynomial `P` of
degree at most `p - 2`.  This is the ansatz of arXiv:1707.09625, Eq. (3.43). -/
theorem genus_form (hf : IsGenusSolution f) {p : ℕ} (hp : 2 ≤ p) :
    ∃ P : ℝ[X], P.natDegree ≤ p - 2 ∧ ∀ g (hg : 1 < g),
      wilsonCoeff f (2 * p) g hg = P.eval g / (g - 1) ^ (3 * p - 2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have h1 := hf.bd_wilson (2 * (n + 2))
  rw [map_sub, coeff_rest (by omega), sub_zero] at h1
  obtain ⟨P, hP, hP'⟩ := exists_form (b := 3 * n + 4) (n := n) h1 (by push_cast; omega)
    (by push_cast; omega) (hf.ev_one _)
  refine ⟨Polynomial.C (1 / 2) * P, (Polynomial.natDegree_C_mul_le _ _).trans hP, fun g hg ↦ ?_⟩
  have hg0 : 0 < g := by linarith
  have hg1 : 0 < g - 1 := by linarith
  have e2 : (1 / g) ^ (((2 * (n + 2) : ℕ) : ℤ) - 1) = (1 / g) ^ (2 * n + 3) := by
    rw [show ((2 * (n + 2) : ℕ) : ℤ) - 1 = ((2 * n + 3 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [wilsonCoeff, traceCoeff, hP', e2, Polynomial.eval_mul, Polynomial.eval_C,
    show 3 * (n + 2) - 2 = 3 * n + 4 by omega, div_pow, div_pow, one_pow]
  field_simp
  ring

/-- The coefficients of odd order vanish. -/
theorem genus_odd (hf : IsGenusSolution f) {m : ℕ} (hm : Odd m) (g : ℝ) (hg : 1 < g) :
    wilsonCoeff f m g hg = 0 := by
  have hf' := hf.unique isGenusSolution_genusSol
  have h1 : refl f = f := by
    ext i : 1
    rw [coeff_refl]
    rcases Nat.even_or_odd i with h | h
    · rw [h.neg_one_pow, one_mul]
    · rw [hf', coeff_genusSol_odd h, mul_zero]
  have h2 : refl (wilsonSer f) = wilsonSer f := by
    rw [wilsonSer]
    simp only [map_sub, map_mul, map_add, map_pow, map_one]
    have h3 : ∀ c, refl (shiftHom c f) = shiftHom (-c) f := fun c ↦ by
      conv_rhs => rw [← h1]
      rw [shiftHom_refl, neg_neg]
    rw [h1, h3, h3, neg_neg]
    ring
  have h3 := congrArg (coeff m) h2
  rw [coeff_refl, hm.neg_one_pow, neg_one_mul] at h3
  have h4 : (2 : ℝ) • coeff m (wilsonSer f) = 0 := by rw [two_smul]; linear_combination -h3
  rw [wilsonCoeff, traceCoeff, (smul_eq_zero.1 h4).resolve_left two_ne_zero, map_zero, mul_zero]

theorem lau_eq_zero {a b e : ℤ} (h : b < a) {F : Lau} (hF : F ∈ lau a b e) : F = 0 := by
  induction hF using Submodule.span_induction with
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, add_zero]
  | smul r x _ hx => rw [hx, smul_zero]
  | mem x hx => obtain ⟨k, h1, h2, -, -⟩ := hx; omega

/-- The planar term `1 - 1/(2g)`. -/
theorem genus_zero (hf : IsGenusSolution f) (g : ℝ) (hg : 1 < g) :
    wilsonCoeff f 0 g hg = 1 - 1 / (2 * g) := by
  have hg0 : 0 < g := by linarith
  have h1 := lau_eq_zero (by norm_num) (hf.bd_wilson 0)
  have h2 : coeff 0 (1 - y ^ 2 + (X * half) ^ 2 : Ser) = 1 - T 2 ^ 2 := by
    simp [y, half]
  rw [map_sub, sub_eq_zero, h2] at h1
  have hs : 0 < 1 - 1 / g := sub_pos.2 ((div_lt_one hg0).2 hg)
  rw [wilsonCoeff, traceCoeff, h1, map_sub, map_one, map_pow, ev_T, sUnit, Units.val_mk0,
    zpow_ofNat, Real.sq_sqrt hs.le]
  simp only [Nat.cast_zero, zero_sub, zpow_neg_one, one_div, inv_inv]
  field_simp
  ring

/-- The term of order `N^{-2}` is `-1/(8 g (g - 1))`. -/
theorem genus_one (hf : IsGenusSolution f) (g : ℝ) (hg : 1 < g) :
    wilsonCoeff f 2 g hg = -1 / (8 * g * (g - 1)) := by
  have hg0 : 0 < g := by linarith
  have hg1 : 0 < g - 1 := by linarith
  have h1 := hf.bd_wilson 2
  have h2 : coeff 2 (1 - y ^ 2 + (X * half) ^ 2 : Ser) = LaurentPolynomial.C (1 / 4) := by
    have h1 : (X * half) ^ 2 = X ^ 2 * PowerSeries.C (LaurentPolynomial.C (1 / 4)) := by
      rw [mul_pow, half, ← map_pow, ← map_pow]; norm_num
    rw [h1, y, ← map_pow, map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C,
      PowerSeries.coeff_X_pow_mul']
    simp
  rw [map_sub, h2] at h1
  obtain ⟨q, hq, hq'⟩ := exists_polynomial (a := -2) (n := 0) (lau_mono (by norm_num) (by norm_num)
    (by norm_num) h1)
  rw [Polynomial.eq_C_of_natDegree_le_zero hq] at hq'
  simp only [map_sub, ev_C, Polynomial.eval_C] at hq'
  have h3 := hq' 1
  rw [hf.ev_one] at h3
  simp only [Units.val_one, one_zpow, one_mul] at h3
  have hs : 0 < 1 - 1 / g := sub_pos.2 ((div_lt_one hg0).2 hg)
  rw [wilsonCoeff, traceCoeff, sub_eq_iff_eq_add.1 (hq' _), ← h3, sUnit, Units.val_mk0,
    zpow_neg, zpow_ofNat, Real.sq_sqrt hs.le, show 1 - 1 / g = (g - 1) / g by field_simp]
  norm_num
  field_simp
  ring

end LGT.OneLink.Genus

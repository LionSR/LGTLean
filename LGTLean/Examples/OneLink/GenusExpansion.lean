/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.GenusShift

/-!
# The formal solution of discrete Painlevé II

In the weak coupling phase `x > N` of the one-plaquette integral of `U(N)` with weight
`exp((x / 2) Tr (U + U⁻¹))` the reflection coefficient `α_N` satisfies
`(1 - α_N²)(α_{N+1} + α_{N-1}) = (2 N / x) α_N` (Periwal–Shevitz).  With `h = 1/x`, `ξ = N/x` and
`α_N = α(ξ, h)` this is an equation between formal power series in `h`,

`(1 - α²)(α(ξ + h, h) + α(ξ - h, h)) = 2 ξ α`, `α(ξ, 0) = √(1 - ξ)`,

which is the sense in which the genus expansion is defined in arXiv:1707.09625, Section 3.4.  The
coefficients are Laurent polynomials in `s = √(1 - ξ)`.  This file proves that the solution exists
(`isGenusSolution_genusSol`) and is unique (`IsGenusSolution.unique`), is even in `h`
(`coeff_genusSol_odd`), and that the coefficient of `h^m` contains only the odd powers `s^k` with
`1 - 3 m ≤ k ≤ 1 - 2 m` (`IsGenusSolution.bd`).
-/

open Finset

open scoped LaurentPolynomial

namespace LGT.OneLink.Genus

open LaurentPolynomial (T)

open PowerSeries (coeff X)

/-! ### Laurent polynomials with bounded exponents -/

/-- The span of `s^k` with `a ≤ k ≤ b` and `k ≡ e` modulo `2`. -/
noncomputable def lau (a b e : ℤ) : Submodule ℝ Lau :=
  Submodule.span ℝ {f | ∃ k : ℤ, a ≤ k ∧ k ≤ b ∧ 2 ∣ k - e ∧ f = T k}

theorem T_mem_lau {a b e k : ℤ} (h1 : a ≤ k) (h2 : k ≤ b) (h3 : 2 ∣ k - e) :
    (T k : Lau) ∈ lau a b e := Submodule.subset_span ⟨k, h1, h2, h3, rfl⟩

theorem lau_mono {a b e a' b' e' : ℤ} (h1 : a' ≤ a) (h2 : b ≤ b') (h3 : 2 ∣ e - e') :
    lau a b e ≤ lau a' b' e' := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨k, k1, k2, k3, rfl⟩
  exact T_mem_lau (by omega) (by omega) (by omega)

theorem mul_mem_lau {a b e a' b' e' : ℤ} {f g : Lau} (hf : f ∈ lau a b e) (hg : g ∈ lau a' b' e') :
    f * g ∈ lau (a + a') (b + b') (e + e') := by
  induction hf using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨k, k1, k2, k3, rfl⟩ := hx
    induction hg using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
    | mem x hx =>
      obtain ⟨l, l1, l2, l3, rfl⟩ := hx
      rw [← LaurentPolynomial.T_add]
      exact T_mem_lau (by omega) (by omega) (by omega)

theorem dxi_mem_lau {a b e : ℤ} {f : Lau} (hf : f ∈ lau a b e) :
    dxi f ∈ lau (a - 2) (b - 2) e := by
  induction hf using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨k, k1, k2, k3, rfl⟩ := hx
    rw [dxi_T, ← LaurentPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (T_mem_lau (by omega) (by omega) (by omega))

theorem taylor_mem_lau {a b e : ℤ} (c : ℝ) (j : ℕ) {f : Lau} (hf : f ∈ lau a b e) :
    taylor c j f ∈ lau (a - 2 * j) (b - 2 * j) e := by
  rw [taylor, LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact lau_mono (by push_cast; omega) (by push_cast; omega) (by simp) (dxi_mem_lau ih)

/-! ### Two weights -/

/-- The series whose monomials `s^k h^m` satisfy `lo ≤ k + 3 m`, `k + 2 m ≤ hi`, `k ≡ e` mod `2`. -/
def Bd (lo hi e : ℤ) (f : Ser) : Prop := ∀ m : ℕ, coeff m f ∈ lau (lo - 3 * m) (hi - 2 * m) e

variable {lo hi e lo' hi' e' : ℤ} {f g : Ser}

theorem Bd.mono (hf : Bd lo hi e f) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') (h3 : 2 ∣ e - e') :
    Bd lo' hi' e' f := fun m ↦ lau_mono (by omega) (by omega) h3 (hf m)

theorem Bd.add (hf : Bd lo hi e f) (hg : Bd lo hi e g) : Bd lo hi e (f + g) := fun m ↦ by
  rw [map_add]; exact Submodule.add_mem _ (hf m) (hg m)

theorem Bd.neg (hf : Bd lo hi e f) : Bd lo hi e (-f) := fun m ↦ by
  rw [map_neg]; exact Submodule.neg_mem _ (hf m)

theorem Bd.sub (hf : Bd lo hi e f) (hg : Bd lo hi e g) : Bd lo hi e (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem Bd.mul (hf : Bd lo hi e f) (hg : Bd lo' hi' e' g) :
    Bd (lo + lo') (hi + hi') (e + e') (f * g) := fun m ↦ by
  rw [PowerSeries.coeff_mul]
  refine Submodule.sum_mem _ fun p hp ↦ ?_
  have := mem_antidiagonal.1 hp
  exact lau_mono (by omega) (by omega) (by simp) (mul_mem_lau (hf p.1) (hg p.2))

theorem Bd.shift (hf : Bd lo hi e f) (c : ℝ) : Bd lo hi e (shiftHom c f) := fun m ↦ by
  rw [coeff_shiftHom]
  refine Submodule.sum_mem _ fun p hp ↦ ?_
  have := mem_antidiagonal.1 hp
  exact lau_mono (by omega) (by omega) (by simp) (taylor_mem_lau c p.1 (hf p.2))

/-- The first difference gains one unit of the lower weight. -/
theorem Bd.diff (hf : Bd lo hi e f) (c : ℝ) : Bd (lo + 1) hi e (shiftHom c f - f) := fun m ↦ by
  rw [map_sub, coeff_shiftHom]
  cases m with
  | zero => simp [taylor_zero]
  | succ m =>
    rw [Finset.Nat.sum_antidiagonal_succ, taylor_zero, add_sub_cancel_left]
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    have := mem_antidiagonal.1 hp
    exact lau_mono (by push_cast; omega) (by push_cast; omega) (by simp)
      (taylor_mem_lau c (p.1 + 1) (hf p.2))

/-- The second difference gains two units of the lower weight. -/
theorem Bd.diff_two (hf : Bd lo hi e f) :
    Bd (lo + 2) hi e (shiftHom 1 f + shiftHom (-1) f - 2 * f) := fun m ↦ by
  have h1 : ∀ a : Lau, taylor 1 1 a + taylor (-1) 1 a = 0 := fun a ↦ by simp [taylor]
  have e0 : coeff m (2 * f) = coeff m f + coeff m f := by rw [two_mul, map_add]
  rw [map_sub, map_add, coeff_shiftHom, coeff_shiftHom, e0]
  cases m with
  | zero => simp [taylor_zero]
  | succ m =>
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ, taylor_zero,
      taylor_zero]
    cases m with
    | zero =>
      have := h1 (coeff 0 f)
      simp only [Finset.Nat.antidiagonal_zero, sum_singleton, zero_add]
      have e2 : coeff 1 f + taylor 1 1 (coeff 0 f) + (coeff 1 f + taylor (-1) 1 (coeff 0 f)) -
          (coeff 1 f + coeff 1 f) = 0 := by linear_combination this
      rw [e2]; exact Submodule.zero_mem _
    | succ m =>
      rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
      have := h1 (coeff (m + 1) f)
      simp only [zero_add]
      set S1 := ∑ p ∈ antidiagonal m, taylor 1 (p.1 + 1 + 1) (coeff p.2 f)
      set S2 := ∑ p ∈ antidiagonal m, taylor (-1) (p.1 + 1 + 1) (coeff p.2 f)
      have e2 : coeff (m + 1 + 1) f + (taylor 1 1 (coeff (m + 1) f) + S1) +
          (coeff (m + 1 + 1) f + (taylor (-1) 1 (coeff (m + 1) f) + S2)) -
            (coeff (m + 1 + 1) f + coeff (m + 1 + 1) f) = S1 + S2 := by
        linear_combination this
      rw [e2]
      have h2 : ∀ c : ℝ, ∑ p ∈ antidiagonal m, taylor c (p.1 + 1 + 1) (coeff p.2 f) ∈
          lau (lo + 2 - 3 * ((m + 1 + 1 : ℕ) : ℤ)) (hi - 2 * ((m + 1 + 1 : ℕ) : ℤ)) e := fun c ↦ by
        refine Submodule.sum_mem _ fun p hp ↦ ?_
        have := mem_antidiagonal.1 hp
        exact lau_mono (by push_cast; omega) (by push_cast; omega) (by simp)
          (taylor_mem_lau c (p.1 + 1 + 1) (hf p.2))
      exact Submodule.add_mem _ (h2 1) (h2 (-1))

/-! ### The formal discrete Painlevé II equation -/

/-- `1 - ξ = s²`. -/
noncomputable def y : Ser := PowerSeries.C (T 2)

theorem bd_y : Bd 2 2 0 y := fun m ↦ by
  rw [y, PowerSeries.coeff_C]
  split_ifs with h
  · subst h; exact T_mem_lau (by simp) (by simp) (by norm_num)
  · exact Submodule.zero_mem _

/-- `(1 - α²)(α(ξ + h) + α(ξ - h)) - 2 ξ α`, `ξ = 1 - s²`. -/
noncomputable def painleve (f : Ser) : Ser :=
  (1 - f ^ 2) * (shiftHom 1 f + shiftHom (-1) f) - 2 * (1 - y) * f

/-- **The formal solution** of discrete Painlevé II in the gapped phase: `α = √(1 - ξ) + O(h)`. -/
structure IsGenusSolution (f : Ser) : Prop where
  init : coeff 0 f = T 1
  eq : painleve f = 0

/-- The dependence of the equation of order `m` on the coefficient of order `m`. -/
theorem coeff_painleve_add {G r : Ser} (hG : coeff 0 G = T 1) (m : ℕ) (hm : 0 < m) :
    coeff m (painleve (G + X ^ m * r)) =
      coeff m (painleve G) - LaurentPolynomial.C 4 * T 2 * coeff 0 r := by
  have hS : ∀ c, shiftHom c (X ^ m * r) = X ^ m * shiftHom c r := fun c ↦ by
    clear hm
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_assoc, shiftHom_X_mul, ih, mul_assoc]
  have h1 : painleve (G + X ^ m * r) = painleve G + X ^ m *
      ((1 - G ^ 2) * (shiftHom 1 r + shiftHom (-1) r) - (2 * G * r + X ^ m * r ^ 2) *
        (shiftHom 1 G + shiftHom (-1) G + X ^ m * (shiftHom 1 r + shiftHom (-1) r)) -
          2 * (1 - y) * r) := by
    simp only [painleve, map_add, hS]; ring
  have h2 : ∀ F : Ser, coeff m (X ^ m * F) = coeff 0 F := fun F ↦ by
    have := PowerSeries.coeff_X_pow_mul F m 0
    rwa [zero_add] at this
  have h3 : ∀ (c : ℝ) (F : Ser), coeff 0 (shiftHom c F) = coeff 0 F := fun c F ↦ by
    rw [coeff_shiftHom]; simp [taylor_zero]
  have h4 : coeff 0 (X ^ m : Ser) = 0 := by
    rw [PowerSeries.coeff_X_pow, ite_eq_right hm.ne]
  have hy : coeff 0 y = T 2 := by simp [y]
  have h2' : coeff 0 (2 : Ser) = 2 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact map_ofNat (PowerSeries.constantCoeff (R := Lau)) 2
  have h1' : coeff 0 (1 : Ser) = 1 := by simp
  have hT : (T 1 : Lau) ^ 2 = T 2 := by rw [LaurentPolynomial.T_pow]; norm_num
  have h44 : LaurentPolynomial.C (4 : ℝ) = 4 := map_ofNat _ 4
  rw [h1, map_add, h2]
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_mul, map_add, map_pow] at *
  simp only [h3, hG, h4, hy, h2', h1', h44, ← hT]
  ring

/-- The truncation of a series and its tail. -/
theorem exists_trunc (f : Ser) (m : ℕ) : ∃ G r : Ser, f = G + X ^ m * r ∧
    (∀ i < m, coeff i G = coeff i f) ∧ (∀ i, m ≤ i → coeff i G = 0) ∧ coeff 0 r = coeff m f := by
  refine ⟨PowerSeries.mk fun i ↦ if i < m then coeff i f else 0,
    PowerSeries.mk fun i ↦ coeff (i + m) f, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · ext i : 1
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
    split_ifs with h1 h2 h2
    · omega
    · rw [add_zero]
    · rw [PowerSeries.coeff_mk, zero_add, Nat.sub_add_cancel h2]
    · omega
  · rw [PowerSeries.coeff_mk, ite_eq_left hi]
  · rw [PowerSeries.coeff_mk, ite_eq_right (by omega)]
  · rw [PowerSeries.coeff_mk, zero_add]

private theorem T2_cancel {a b : Lau} (h : LaurentPolynomial.C 4 * T 2 * a = b) :
    a = (1 / 4 : ℝ) • (T (-2) * b) := by
  rw [← h, LaurentPolynomial.smul_eq_C_mul]
  have h1 : (T (-2) : Lau) * T 2 = 1 := by rw [← LaurentPolynomial.T_add]; simp
  have h2 : (LaurentPolynomial.C (1 / 4 : ℝ) : Lau) * LaurentPolynomial.C 4 = 1 := by
    rw [← map_mul]; norm_num
  linear_combination -a * h1 - a * T (-2) * T 2 * h2

/-- **Uniqueness** of the formal solution. -/
theorem IsGenusSolution.unique {f g : Ser} (hf : IsGenusSolution f) (hg : IsGenusSolution g) :
    f = g := by
  ext m : 1
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [hf.init, hg.init]
    obtain ⟨G, r, h1, h2, h3, h4⟩ := exists_trunc f m
    obtain ⟨G', r', h1', h2', h3', h4'⟩ := exists_trunc g m
    have hGG : G = G' := by
      ext i : 1
      rcases lt_or_ge i m with hi | hi
      · rw [h2 i hi, h2' i hi, ih i hi]
      · rw [h3 i hi, h3' i hi]
    have hG0 : coeff 0 G = T 1 := by rw [h2 0 hm, hf.init]
    have e1 := coeff_painleve_add (r := r) hG0 m hm
    have e2 := coeff_painleve_add (r := r') (hGG ▸ hG0) m hm
    rw [← h1, hf.eq, map_zero, h4] at e1
    rw [← h1', hg.eq, map_zero, h4', ← hGG] at e2
    rw [T2_cancel (b := coeff m (painleve G)) (a := coeff m f) (by linear_combination e1),
      T2_cancel (b := coeff m (painleve G)) (a := coeff m g) (by linear_combination e2)]

/-- **The weights of the solution**: the coefficient of `h^m` contains `s^k` only for odd `k` with
`1 - 3 m ≤ k ≤ 1 - 2 m`. -/
theorem IsGenusSolution.bd {f : Ser} (hf : IsGenusSolution f) : Bd 1 1 1 f := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [hf.init]; exact T_mem_lau (by simp) (by simp) (by simp)
    obtain ⟨G, r, h1, h2, h3, h4⟩ := exists_trunc f m
    have hG0 : coeff 0 G = T 1 := by rw [h2 0 hm, hf.init]
    have hGB : Bd 1 1 1 G := fun i ↦ by
      rcases lt_or_ge i m with hi | hi
      · rw [h2 i hi]; exact ih i hi
      · rw [h3 i hi]; exact Submodule.zero_mem _
    have hE : Bd 3 3 1 (painleve G) := by
      have e : painleve G = (shiftHom 1 G + shiftHom (-1) G - 2 * G) -
          G * G * (shiftHom 1 G + shiftHom (-1) G) + (y * G + y * G) := by
        rw [painleve]; ring
      rw [e]
      have b1 := (bd_y.mul hGB).mono (lo' := 3) (hi' := 3) (e' := 1) (by norm_num) (by norm_num)
        (by norm_num)
      exact ((hGB.diff_two.mono (by norm_num) (by norm_num) (by norm_num)).sub
        (((hGB.mul hGB).mul ((hGB.shift 1).add (hGB.shift (-1)))).mono (by norm_num) (by norm_num)
          (by norm_num))).add (b1.add b1)
    have e1 := coeff_painleve_add (r := r) hG0 m hm
    rw [← h1, hf.eq, map_zero, h4] at e1
    rw [T2_cancel (b := coeff m (painleve G)) (a := coeff m f) (by linear_combination e1)]
    exact Submodule.smul_mem _ _ (lau_mono (by omega) (by omega) (by norm_num)
      (mul_mem_lau (T_mem_lau (le_refl (-2)) (le_refl (-2)) (by norm_num : (2 : ℤ) ∣ -2 - 0))
        (hE m)))

/-! ### Existence and parity -/

/-- The coefficients up to order `m` of the equation involve the solution up to order `m` only. -/
theorem coeff_painleve_congr {f g : Ser} {m : ℕ} (h : ∀ i ≤ m, coeff i f = coeff i g) {i : ℕ}
    (hi : i ≤ m) : coeff i (painleve f) = coeff i (painleve g) := by
  have hS : ∀ c, ∀ j ≤ m, coeff j (shiftHom c f) = coeff j (shiftHom c g) := fun c j hj ↦ by
    rw [coeff_shiftHom, coeff_shiftHom]
    refine sum_congr rfl fun p hp ↦ ?_
    have := mem_antidiagonal.1 hp
    rw [h _ (by omega)]
  have hd : ∀ {a b : Ser}, (∀ j ≤ m, coeff j a = coeff j b) → X ^ (m + 1) ∣ a - b := fun hab ↦ by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [map_sub, hab j (by omega), sub_self]
  have d0 := hd h
  have d1 := hd (hS 1)
  have d2 := hd (hS (-1))
  have : X ^ (m + 1) ∣ painleve f - painleve g := by
    have e : painleve f - painleve g =
        (1 - f ^ 2) * (shiftHom 1 f - shiftHom 1 g) + (1 - f ^ 2) *
          (shiftHom (-1) f - shiftHom (-1) g) - (f - g) *
            ((f + g) * (shiftHom 1 g + shiftHom (-1) g) + 2 * (1 - y)) := by
      rw [painleve, painleve]; ring
    rw [e]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_right d1 _) (dvd_mul_of_dvd_right d2 _))
      (dvd_mul_of_dvd_left d0 _)
  have := (PowerSeries.X_pow_dvd_iff.1 this) i (by omega)
  rwa [map_sub, sub_eq_zero] at this

/-- The approximation of order `n` of the solution. -/
noncomputable def approx : ℕ → Ser
  | 0 => PowerSeries.C (T 1)
  | n + 1 => approx n + X ^ (n + 1) *
      PowerSeries.C ((1 / 4 : ℝ) • (T (-2) * coeff (n + 1) (painleve (approx n))))

theorem coeff_approx_succ {n i : ℕ} (hi : i ≤ n) :
    coeff i (approx (n + 1)) = coeff i (approx n) := by
  rw [approx, map_add, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), add_zero]

theorem coeff_approx {n i : ℕ} (hi : i ≤ n) : coeff i (approx n) = coeff i (approx i) := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [coeff_approx_succ hn, ih]

theorem coeff_painleve_approx (n : ℕ) : ∀ i ≤ n, coeff i (painleve (approx n)) = 0 := by
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    have h3 : ∀ (c : ℝ) (F : Ser), coeff 0 (shiftHom c F) = coeff 0 F := fun c F ↦ by
      rw [coeff_shiftHom]; simp [taylor_zero]
    have hy : coeff 0 y = T 2 := by simp [y]
    have h2' : coeff 0 (2 : Ser) = 2 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      exact map_ofNat (PowerSeries.constantCoeff (R := Lau)) 2
    have hT : (T 1 : Lau) ^ 2 = T 2 := by rw [LaurentPolynomial.T_pow]; norm_num
    have h0 : coeff 0 (approx 0) = T 1 := by simp [approx]
    have h1' : coeff 0 (1 : Ser) = 1 := by simp
    rw [painleve]
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_mul, map_add, map_pow] at *
    simp only [h3, h0, hy, h2', h1', ← hT]
    ring
  | succ n ih =>
    intro i hi
    rcases Nat.lt_or_ge n i with h | h
    · obtain rfl : i = n + 1 := by omega
      have h0 : coeff 0 (approx n) = T 1 := by rw [coeff_approx (Nat.zero_le n)]; simp [approx]
      rw [approx, coeff_painleve_add h0 _ (Nat.succ_pos n), PowerSeries.coeff_zero_C,
        LaurentPolynomial.smul_eq_C_mul]
      have h1 : (T (-2) : Lau) * T 2 = 1 := by rw [← LaurentPolynomial.T_add]; simp
      have h2 : (LaurentPolynomial.C (1 / 4 : ℝ) : Lau) * LaurentPolynomial.C 4 = 1 := by
        rw [← map_mul]; norm_num
      linear_combination -coeff (n + 1) (painleve (approx n)) *
        (LaurentPolynomial.C (1 / 4 : ℝ) * LaurentPolynomial.C 4 * h1 + h2)
    · rw [coeff_painleve_congr (fun j hj ↦ coeff_approx_succ hj) h, ih i h]

/-- **The formal solution** `α` of discrete Painlevé II with leading term `√(1 - ξ)`. -/
noncomputable def genusSol : Ser := PowerSeries.mk fun m ↦ coeff m (approx m)

/-- **Existence** of the formal solution. -/
theorem isGenusSolution_genusSol : IsGenusSolution genusSol where
  init := by rw [genusSol, PowerSeries.coeff_mk]; simp [approx]
  eq := by
    ext m : 1
    rw [coeff_painleve_congr (g := approx m) (fun i hi ↦ ?_) le_rfl,
      coeff_painleve_approx m m le_rfl, map_zero]
    rw [genusSol, PowerSeries.coeff_mk, coeff_approx hi]

/-- The substitution `h ↦ -h`. -/
noncomputable def refl : Ser →+* Ser := PowerSeries.rescale (-1)

theorem coeff_refl (m : ℕ) (f : Ser) : coeff m (refl f) = (-1) ^ m * coeff m f := by
  rw [refl, PowerSeries.coeff_rescale]

theorem taylor_neg (c : ℝ) (j : ℕ) (a : Lau) : taylor (-c) j a = (-1) ^ j * taylor c j a := by
  rw [taylor, taylor, neg_pow, mul_div_assoc, mul_smul, LinearMap.smul_apply,
    LaurentPolynomial.smul_eq_C_mul]
  simp

theorem shiftHom_refl (c : ℝ) (f : Ser) : shiftHom c (refl f) = refl (shiftHom (-c) f) := by
  ext m : 1
  rw [coeff_shiftHom, coeff_refl, coeff_shiftHom, mul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [coeff_refl, taylor_neg, ← mem_antidiagonal.1 hp]
  have h : ((-1) ^ p.2 : Lau) * coeff p.2 f = ((-1) ^ p.2 : ℝ) • coeff p.2 f := by
    rw [LaurentPolynomial.smul_eq_C_mul]; simp
  have h' : ((-1) ^ p.1 : Lau) * (-1) ^ p.1 = 1 := by rw [← mul_pow]; simp
  rw [h, map_smul, LaurentPolynomial.smul_eq_C_mul, pow_add]
  simp only [map_pow, map_neg, map_one]
  linear_combination -((-1) ^ p.2 : Lau) * taylor c p.1 (coeff p.2 f) * h'

/-- The solution is even in `h`. -/
theorem coeff_genusSol_odd {m : ℕ} (hm : Odd m) : coeff m genusSol = 0 := by
  have h : IsGenusSolution (refl genusSol) := by
    refine ⟨by rw [coeff_refl, isGenusSolution_genusSol.init]; simp, ?_⟩
    have hy : refl y = y := by
      ext m : 1
      rw [coeff_refl, y, PowerSeries.coeff_C]
      split_ifs with h
      · simp [h]
      · simp
    have := congrArg refl isGenusSolution_genusSol.eq
    rw [painleve] at this ⊢
    simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, map_zero, hy] at this
    rw [shiftHom_refl, shiftHom_refl, neg_neg]
    linear_combination this
  have h1 := congrArg (coeff m) (h.unique isGenusSolution_genusSol)
  rw [coeff_refl, hm.neg_one_pow, neg_one_mul] at h1
  have h2 : (2 : ℝ) • coeff m genusSol = 0 := by rw [two_smul]; linear_combination -h1
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

end LGT.OneLink.Genus

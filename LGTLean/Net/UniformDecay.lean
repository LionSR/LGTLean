/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.UniformSharpness
import Mathlib.Analysis.PSeries

/-!
# Exponential decay from a differential inequality and one number

Let `f n t`, `n = 0, 1, …`, `t ∈ [t₀, t₁]`, be numbers in `[0, 1]` that decrease with `n`, with
`∂_t f n ≥ c (n / Σ_{k<n} f k) f n` for `n ≥ 1`, `c > 0`.

`LGT.UniformSharpness.exists_decay`: **there is `K > 0` that depends only on `c` and `t₁ - t₀` with:
if `f N t₁ ≤ 1 / (K N)` for one `N ≥ 1`, then `f n t₀ ≤ e^{-c' n}` for all `n`, where `c' > 0`
depends only on `c`, `t₁ - t₀` and `N`.** So one number at `t₁` is enough for exponential decay at
`t₀`, with constants that are the same for all sequences with this inequality. Together with
`LGT.UniformSharpness.exists_forall_ge` there is no third possibility: either `f N t₁` is larger
than `1 / (K N)` for all `N`, and then `f` is bounded from below at larger `t`, or there is
exponential decay at smaller `t`.

In the first part of Lemma `lem:technical` of H. Duminil-Copin, A. Raoufi, V. Tassion,
arXiv:1705.03104v2, lines 608–636, the hypothesis is a bound of `Σ_{k<n} f k` for all large `n`; the
last two steps here are those of the source.

*Proof.* If `f n ≤ 1/u` at some `t`, then `Σ_{i<k} f i ≤ 2k/u` for `k = n u`, so a little below `t`
we have `f k ≤ e^{-c'' u}`. This is repeated with steps of the lengths `2^{-j}`: `u` grows so fast
that the shorter steps do not matter. The result is `Σ_{i<k} f i ≤ 4 √k` at `t₁ - (t₁ - t₀)/3`. By
the inequality `f k ≤ e^{-c'' √k}` after the second third of the way, so the sum over all `k` is
finite, and the inequality on the last third gives exponential decay.

This file mentions no gauge theory and no clusters; it belongs in QICLean or Mathlib.
-/

open Finset Filter Set

noncomputable section

namespace LGT.UniformSharpness

/-- The sequence of the distances and of the bounds. -/
def scale (a K : ℝ) (N : ℕ) : ℕ → ℕ × ℝ
  | 0 => (N, K * N)
  | j + 1 => (⌈(scale a K N j).1 * (scale a K N j).2⌉₊,
      Real.exp (a * (1 / 2) ^ j / 4 * (scale a K N j).2))

/-- The constant `K`. -/
def scaleConst (a : ℝ) : ℝ := max (16 / a ^ 2) (20160 ^ 2)

variable {a : ℝ} {N : ℕ}

/-- The distances. -/
abbrev scaleDist (a : ℝ) (N j : ℕ) : ℕ := (scale a (scaleConst a) N j).1

/-- The bounds. -/
abbrev scaleRate (a : ℝ) (N j : ℕ) : ℝ := (scale a (scaleConst a) N j).2

theorem scaleConst_ge (a : ℝ) : (20160 : ℝ) ^ 2 ≤ scaleConst a := le_max_right _ _

theorem scale_spec (ha : 0 < a) (hN : 1 ≤ N) (j : ℕ) : 1 ≤ scaleDist a N j ∧
    scaleConst a * 4 ^ j * (scaleDist a N j : ℝ) ≤ scaleRate a N j := by
  have hK := scaleConst_ge a
  set K := scaleConst a with hKdef
  have hK0 : 0 < K := by linarith [show (0 : ℝ) < 20160 ^ 2 by norm_num]
  induction j with
  | zero => exact ⟨hN, by simp [scaleRate, scaleDist, scale, hKdef]⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    set n := (scale a K N j).1
    set u := (scale a K N j).2
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast h1
    have h4 : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
    have hK4 : K * 4 ^ j ≤ u := le_trans (le_mul_of_one_le_right (by positivity) hn) h2
    have hKu : K ≤ u := le_trans (le_mul_of_one_le_right hK0.le h4) hK4
    have hnu : (n : ℝ) ≤ u := by
      refine le_trans ?_ h2
      have : (1 : ℝ) ≤ K * 4 ^ j := by nlinarith
      nlinarith
    have hu : 0 < u := by linarith
    have hn1 : 1 ≤ (n : ℝ) * u := by nlinarith
    refine ⟨Nat.ceil_pos.2 (by linarith), ?_⟩
    change K * 4 ^ (j + 1) * (⌈(n : ℝ) * u⌉₊ : ℝ) ≤ Real.exp (a * (1 / 2) ^ j / 4 * u)
    -- the new distance
    have h5 : (⌈(n : ℝ) * u⌉₊ : ℝ) ≤ u ^ 2 := by
      have h6 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ (n : ℝ) * u)).le
      have h7 : K * n ≤ u := le_trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hK0.le h4) (by linarith)) h2
      have h8 : 2 * (n : ℝ) ≤ u := by nlinarith
      nlinarith
    -- the exponent
    set x := √u with hx
    have hx2 : x ^ 2 = u := Real.sq_sqrt hu.le
    have hx0 : 0 ≤ x := Real.sqrt_nonneg u
    have hx1 : 20160 ≤ x := Real.le_sqrt_of_sq_le (hK.trans hKu)
    have h6 : x ≤ a * (1 / 2) ^ j / 4 * u := by
      have h7 : 4 / a ≤ (1 / 2) ^ j * x := by
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        have h8 : ((1 / 2 : ℝ) ^ j * x) ^ 2 * 4 ^ j = u := by
          rw [mul_pow, hx2, ← pow_mul, mul_comm j 2, pow_mul, mul_right_comm, ← mul_pow]
          norm_num
        have h9 : 16 / a ^ 2 ≤ K := le_max_left _ _
        have h10 : K ≤ ((1 / 2 : ℝ) ^ j * x) ^ 2 := by
          have : K * 4 ^ j ≤ ((1 / 2 : ℝ) ^ j * x) ^ 2 * 4 ^ j := by rw [h8]; exact hK4
          exact le_of_mul_le_mul_right this (by positivity)
        rw [div_pow]
        norm_num
        norm_num at h10
        linarith
      rw [div_le_iff₀ ha] at h7
      rw [← hx2]
      nlinarith
    have h7 : 4 * u ^ 3 ≤ Real.exp x := by
      have h8 := Real.pow_div_factorial_le_exp x hx0 7
      refine le_trans ?_ h8
      rw [le_div_iff₀ (by positivity), ← hx2]
      have h9 : ((7 : ℕ).factorial : ℝ) = 5040 := by norm_num [Nat.factorial]
      rw [h9]
      have := mul_le_mul_of_nonneg_right hx1 (by positivity : 0 ≤ x ^ 6)
      nlinarith
    refine le_trans ?_ (h7.trans (Real.exp_le_exp.2 h6))
    calc K * 4 ^ (j + 1) * (⌈(n : ℝ) * u⌉₊ : ℝ) = 4 * (K * 4 ^ j) * ⌈(n : ℝ) * u⌉₊ := by ring
      _ ≤ 4 * u * u ^ 2 := by gcongr
      _ = _ := by ring

theorem scale_facts (ha : 0 < a) (hN : 1 ≤ N) (j : ℕ) :
    (1 : ℝ) ≤ scaleDist a N j ∧ 2 * (scaleDist a N j : ℝ) ≤ scaleRate a N j ∧
    (scaleDist a N j : ℝ) * scaleRate a N j ≤ scaleDist a N (j + 1) ∧
    (scaleDist a N (j + 1) : ℝ) ≤ 2 * (scaleDist a N j * scaleRate a N j) ∧
      (scaleDist a N (j + 1) : ℝ) ≤ scaleRate a N j ^ 2 := by
  obtain ⟨h1, h2⟩ := scale_spec ha hN j
  have hK := scaleConst_ge a
  set n := scaleDist a N j
  set u := scaleRate a N j
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have h4 : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  have h5 : 2 * (n : ℝ) ≤ u := by
    refine le_trans ?_ h2
    have : (2 : ℝ) ≤ scaleConst a * 4 ^ j := by nlinarith
    nlinarith
  have h6 : 1 ≤ (n : ℝ) * u := by nlinarith
  have h7 : (scaleDist a N (j + 1) : ℝ) = ⌈(n : ℝ) * u⌉₊ := rfl
  rw [h7]
  have h8 := Nat.le_ceil ((n : ℝ) * u)
  have h9 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ (n : ℝ) * u)).le
  exact ⟨hn, h5, h8, by linarith, by nlinarith⟩

theorem exp_neg_sqrt_le (ha : 0 < a) {k : ℕ} (hk0 : (0 : ℝ) < k) :
    Real.exp (-(a / 4 * √k)) ≤ 24 / (a / 4) ^ 4 * (1 / (k : ℝ) ^ 2) := by
  have h4 := Real.pow_div_factorial_le_exp (a / 4 * √k) (by positivity) 4
  have h5 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  have h6 : (a / 4 * √(k : ℝ)) ^ 4 = (a / 4) ^ 4 * (k : ℝ) ^ 2 := by
    have h7 : √(k : ℝ) ^ 4 = (√(k : ℝ) ^ 2) ^ 2 := by ring
    rw [mul_pow, h7, Real.sq_sqrt hk0.le]
  rw [h5, h6] at h4
  rw [Real.exp_neg]
  calc _ ≤ ((a / 4) ^ 4 * (k : ℝ) ^ 2 / 24)⁻¹ := inv_anti₀ (by positivity) h4
    _ = _ := by field_simp

/-- The number of the indices below `n`. -/
theorem sum_ite_lt_le (n k : ℕ) : ∑ i ∈ range k, (if i < n then (1 : ℝ) else 0) ≤ n := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have h5 := card_le_card (s := (range k).filter (· < n)) (t := range n) fun i hi ↦
    mem_range.2 (mem_filter.1 hi).2
  rw [card_range] at h5
  exact_mod_cast h5

/-- The sum of a decreasing sequence with values up to one, if the term `n` is small. -/
theorem sum_le_of_le {f : ℕ → ℝ} (h1 : ∀ k, f k ≤ 1) (hanti : Antitone f) (n k : ℕ) {u : ℝ}
    (hu : f n ≤ 1 / u) (hu0 : 0 < u) : ∑ i ∈ range k, f i ≤ n + k / u := by
  have h2 : ∀ i ∈ range k, f i ≤ (if i < n then 1 else 0) + 1 / u := fun i _ ↦ by
    split_ifs with h3
    · linarith [h1 i, div_pos one_pos hu0]
    · rw [zero_add]
      exact (hanti (not_lt.1 h3)).trans hu
  refine (sum_le_sum h2).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one_div]
  exact add_le_add_left (sum_ite_lt_le n k) _

/-- **Exponential decay from one number.** See the module docstring. -/
theorem exists_decay {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ c' : ℝ, 0 < c' ∧ ∀ (f : ℕ → ℝ → ℝ) (t₁ : ℝ),
      (∀ k, ∀ t ∈ Icc (t₁ - δ) t₁, 0 ≤ f k t) → (∀ k, ∀ t ∈ Icc (t₁ - δ) t₁, f k t ≤ 1) →
      (∀ t ∈ Icc (t₁ - δ) t₁, f 0 t = 1) →
      (∀ t ∈ Icc (t₁ - δ) t₁, Antitone fun k ↦ f k t) →
      (∀ i : ℕ, 1 ≤ i → ∀ t ∈ Icc (t₁ - δ) t₁, ∃ f', HasDerivAt (f i) f' t ∧
        c * (i / ∑ k ∈ range i, f k t) * f i t ≤ f') →
      f N t₁ ≤ 1 / (K * N) → ∀ n : ℕ, f n (t₁ - δ) ≤ Real.exp (-(c' * n)) := by
  set a := c * (δ / 3) with ha'
  have ha : 0 < a := by positivity
  have hK := scaleConst_ge a
  have hK0 : 0 < scaleConst a := by linarith [show (0 : ℝ) < 20160 ^ 2 by norm_num]
  have hsummable : Summable fun k : ℕ ↦ 24 / (a / 4) ^ 4 * (1 / (k : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _
  refine ⟨scaleConst a, hK0, fun N hN ↦ ?_⟩
  set B : ℝ := scaleDist a N 1 + 1 +
    ∑' k : ℕ, 24 / (a / 4) ^ 4 * (1 / (k : ℝ) ^ 2) with hB
  have hB0 : 0 < B := by
    have h2 : 0 ≤ ∑' k : ℕ, 24 / (a / 4) ^ 4 * (1 / (k : ℝ) ^ 2) :=
      tsum_nonneg fun k ↦ by positivity
    positivity
  refine ⟨a / B, by positivity, fun f t₁ h0 h1 hf0 hanti hd hfN ↦ ?_⟩
  -- sums and growth
  have hspos : ∀ i : ℕ, 1 ≤ i → ∀ t ∈ Icc (t₁ - δ) t₁, 0 < ∑ k ∈ range i, f k t :=
    fun i hi t ht ↦ sum_pos' (fun k _ ↦ h0 k t ht)
      ⟨0, mem_range.2 hi, by rw [hf0 t ht]; exact one_pos⟩
  have hmono : ∀ i, MonotoneOn (f i) (Icc (t₁ - δ) t₁) := fun i ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact fun s hs t ht _ ↦ by rw [hf0 s hs, hf0 t ht]
    · choose! f' hf' using hd i hi
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht ↦ (hf' t ht).1.continuousAt.continuousWithinAt)
        (fun t ht ↦ (hf' t (interior_subset ht)).1.differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      have ht' := interior_subset ht
      rw [(hf' t ht').1.deriv]
      exact (mul_nonneg (mul_nonneg hc.le (div_nonneg (Nat.cast_nonneg i)
        (hspos i hi t ht').le)) (h0 i t ht')).trans (hf' t ht').2
  have hgrow : ∀ i : ℕ, 1 ≤ i → ∀ s t, t₁ - δ ≤ s → s ≤ t → t ≤ t₁ → ∀ S : ℝ,
      ∑ k ∈ range i, f k t ≤ S → f i s ≤ Real.exp (-(c * (t - s) * (i / S))) :=
    fun i hi s t hs hst ht S hS ↦ by
      have ht' : t ∈ Icc (t₁ - δ) t₁ := ⟨hs.trans hst, ht⟩
      have h2 := mul_exp_le (f := f i) (κ := c * (i / S)) hst fun r hr ↦ by
        have hr' : r ∈ Icc (t₁ - δ) t₁ := ⟨hs.trans hr.1, hr.2.trans ht⟩
        obtain ⟨f', hf', h3⟩ := hd i hi r hr'
        refine ⟨f', hf', le_trans ?_ h3⟩
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc.le) (h0 i r hr')
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg i) (hspos i hi r hr')
          ((sum_le_sum fun k _ ↦ hmono k hr' ht' hr.2).trans hS)
      have h3 := h2.trans (h1 i t ht')
      rw [← le_div_iff₀ (Real.exp_pos _), one_div, ← Real.exp_neg] at h3
      refine h3.trans (le_of_eq ?_)
      congr 1
      ring
  have hsum : ∀ t ∈ Icc (t₁ - δ) t₁, ∀ (n k : ℕ) (u : ℝ), f n t ≤ 1 / u → 0 < u →
      ∑ i ∈ range k, f i t ≤ n + k / u := fun t ht n k u ↦
    sum_le_of_le (fun k ↦ h1 k t ht) (hanti t ht) n k
  -- the times
  set s : ℕ → ℝ := fun j ↦ t₁ - δ / 3 * (1 - (1 / 2) ^ j) with hs
  have hpow : ∀ j : ℕ, (0 : ℝ) < (1 / 2) ^ j ∧ (1 / 2 : ℝ) ^ j ≤ 1 := fun j ↦
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hsmem : ∀ j, t₁ - δ / 3 ≤ s j ∧ s j ≤ t₁ := fun j ↦ by
    obtain ⟨h2, h3⟩ := hpow j
    have hδ3 : 0 < δ / 3 := by positivity
    constructor <;> simp only [hs] <;> nlinarith
  have hsmem' : ∀ j, s j ∈ Icc (t₁ - δ) t₁ := fun j ↦
    ⟨by linarith [(hsmem j).1], (hsmem j).2⟩
  -- the iteration
  have hiter : ∀ j, f (scaleDist a N j) (s j) ≤ 1 / scaleRate a N j := fun j ↦ by
    induction j with
    | zero =>
      have h2 : s 0 = t₁ := by simp [hs]
      rw [h2]
      exact hfN
    | succ j ih =>
      obtain ⟨h2, h3, h4, -, -⟩ := scale_facts ha hN j
      have h5 := (scale_facts ha hN (j + 1)).1
      set n := scaleDist a N j
      set u := scaleRate a N j
      set k := scaleDist a N (j + 1)
      have hu : 0 < u := by linarith
      have h6 : ∑ i ∈ range k, f i (s j) ≤ 2 * k / u := by
        refine (hsum _ (hsmem' j) n k u ih hu).trans ?_
        have : (n : ℝ) ≤ k / u := (le_div_iff₀ hu).2 h4
        rw [two_mul, add_div]
        linarith
      have hss : s j - s (j + 1) = δ / 3 * (1 / 2) ^ j / 2 := by
        simp only [hs, pow_succ]
        ring
      have h7 := hgrow k (by exact_mod_cast h5) (s (j + 1)) (s j) (hsmem' _).1
        (by have := (hpow j).1; have : 0 ≤ δ / 3 * (1 / 2) ^ j / 2 := by positivity
            linarith) (hsmem j).2 _ h6
      refine h7.trans (le_of_eq ?_)
      have h8 : scaleRate a N (j + 1) =
          Real.exp (a * (1 / 2) ^ j / 4 * u) := rfl
      rw [h8, one_div, ← Real.exp_neg, hss]
      congr 2
      have hk : (k : ℝ) ≠ 0 := by linarith
      rw [ha']
      field_simp
      ring
  -- the sums after the first third
  set r := t₁ - δ / 3 with hr
  have hr' : r ∈ Icc (t₁ - δ) t₁ := ⟨by linarith, by linarith⟩
  have hiter' : ∀ j, f (scaleDist a N j) r ≤ 1 / scaleRate a N j := fun j ↦
    (hmono _ hr' (hsmem' j) (hsmem j).1).trans (hiter j)
  have hsqrt : ∀ k : ℕ, scaleDist a N 1 ≤ k → ∑ i ∈ range k, f i r ≤ 4 * √k := fun k hk ↦ by
    have hgrows : ∀ j, j < scaleDist a N j + 1 ∧ scaleDist a N j < scaleDist a N (j + 1) :=
        fun j ↦ by
      have hlt : ∀ j, scaleDist a N j < scaleDist a N (j + 1) := fun j ↦ by
        obtain ⟨h2, h3, h4, -, -⟩ := scale_facts ha hN j
        have : ((scaleDist a N j : ℕ) : ℝ) < (scaleDist a N (j + 1) : ℕ) := by
          nlinarith
        exact_mod_cast this
      refine ⟨?_, hlt j⟩
      induction j with
      | zero => exact Nat.succ_pos _
      | succ j ih => have := hlt j; omega
    have hex : ∃ j, k < scaleDist a N j := ⟨k + 1, by have := (hgrows (k + 1)).1; omega⟩
    classical
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 2 := by
      have h2 : 1 < Nat.find hex := by
        refine (Nat.lt_find_iff _ _).2 fun i hi ↦ ?_
        have h3 := (hgrows 0).2
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
        · exact not_lt.2 (h3.le.trans hk)
        · exact not_lt.2 hk
      exact ⟨Nat.find hex - 2, by omega⟩
    have hk2 : k < scaleDist a N (j + 2) := hj ▸ Nat.find_spec hex
    have hk1 : scaleDist a N (j + 1) ≤ k := not_lt.1 (Nat.find_min hex (by omega))
    obtain ⟨h2, h3, h4, h5, -⟩ := scale_facts ha hN j
    obtain ⟨g2, g3, -, -, g6⟩ := scale_facts ha hN (j + 1)
    have h7 := hiter' j
    have g7 := hiter' (j + 1)
    set n := scaleDist a N j
    set u := scaleRate a N j
    set n' := scaleDist a N (j + 1)
    set u' := scaleRate a N (j + 1)
    have hu : 0 < u := by linarith
    have hu' : 0 < u' := by linarith
    have hk1' : (n' : ℝ) ≤ k := by exact_mod_cast hk1
    have hk2' : (k : ℝ) ≤ u' ^ 2 := le_trans (by exact_mod_cast hk2.le) g6
    -- up to `n'`
    have h8 : ∑ i ∈ range n', f i r ≤ 3 * n := by
      refine (hsum r hr' n n' u h7 hu).trans ?_
      have : (n' : ℝ) / u ≤ 2 * n := (div_le_iff₀ hu).2 (by linarith)
      linarith
    -- from `n'` to `k`
    have h9 : ∑ i ∈ range k, f i r ≤ 3 * n + k / u' := by
      rw [← sum_range_add_sum_Ico _ hk1]
      refine add_le_add h8 ?_
      have h10 : ∀ i ∈ Finset.Ico n' k, f i r ≤ 1 / u' := fun i hi ↦
        (hanti r hr' (Finset.mem_Ico.1 hi).1).trans g7
      refine (sum_le_sum h10).trans ?_
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
      refine div_le_div_of_nonneg_right ?_ hu'.le
      exact_mod_cast Nat.sub_le k n'
    have h10 : (n : ℝ) ≤ √k := Real.le_sqrt_of_sq_le (by nlinarith)
    have h11 : (k : ℝ) / u' ≤ √k := by
      rw [div_le_iff₀ hu']
      have h12 : √(k : ℝ) ≤ u' := Real.sqrt_le_left hu'.le |>.2 hk2'
      calc (k : ℝ) = √k * √k := (Real.mul_self_sqrt (Nat.cast_nonneg k)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h12 (Real.sqrt_nonneg _)
    linarith
  -- the second third
  set r' := t₁ - δ * (2 / 3) with hr2
  have hr2' : r' ∈ Icc (t₁ - δ) t₁ := ⟨by linarith, by linarith⟩
  have hsecond : ∀ k : ℕ, scaleDist a N 1 ≤ k → f k r' ≤
      24 / (a / 4) ^ 4 * (1 / (k : ℝ) ^ 2) := fun k hk ↦ by
    have hk1 : 1 ≤ k := (scale_spec ha hN 1).1.trans hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hx : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
    have h2 := hgrow k hk1 r' r hr2'.1 (by linarith) (by linarith) _ (hsqrt k hk)
    have h3 : c * (r - r') * (k / (4 * √k)) = a / 4 * √k := by
      have h4 : (k : ℝ) = √k * √k := (Real.mul_self_sqrt hk0.le).symm
      have h5 : r - r' = δ / 3 := by simp only [hr, hr2]; ring
      rw [h5, ha']
      field_simp
      nlinarith
    rw [h3] at h2
    exact h2.trans (exp_neg_sqrt_le ha hk0)
  have hbound : ∀ k : ℕ, ∑ i ∈ range k, f i r' ≤ B := fun k ↦ by
    have h2 : ∀ i ∈ range k, f i r' ≤
        (if i < scaleDist a N 1 then 1 else 0) + 24 / (a / 4) ^ 4 * (1 / (i : ℝ) ^ 2) :=
          fun i _ ↦ by
      split_ifs with h3
      · have : 0 ≤ 24 / (a / 4) ^ 4 * (1 / (i : ℝ) ^ 2) := by positivity
        linarith [h1 i r' hr2']
      · rw [zero_add]
        exact hsecond i (not_lt.1 h3)
    refine (sum_le_sum h2).trans ?_
    rw [sum_add_distrib]
    have h3 := hsummable.sum_le_tsum (range k) fun i _ ↦ by positivity
    have h4 := sum_ite_lt_le (scaleDist a N 1) k
    rw [hB]
    linarith
  -- the last third
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using h1 0 _ ⟨le_rfl, by linarith⟩
  · have h2 := hgrow n hn (t₁ - δ) r' le_rfl hr2'.1 hr2'.2 B (hbound n)
    refine h2.trans (le_of_eq ?_)
    congr 2
    have h3 : r' - (t₁ - δ) = δ / 3 := by rw [hr2]; ring
    rw [h3, ha']
    ring

end LGT.UniformSharpness

end

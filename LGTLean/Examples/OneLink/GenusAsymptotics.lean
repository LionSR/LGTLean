/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.DiscreteDecay
import LGTLean.Examples.OneLink.GenusLoops
import LGTLean.Examples.OneLink.GenusTaylor
import LGTLean.Examples.OneLink.PlaquetteBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The genus expansion of the Wilson loop is asymptotic

For the one-plaquette integral of `U(N)` with weight `exp((N g / 2) Tr (U + U⁻¹))` at fixed `g > 1`
the normalized Wilson loop `W_1 = ⟨Re Tr U⟩ / N` has the asymptotic expansion

`W_1 = ∑_{p < P} w_p(g) N^{-2p} + O(N^{-2P})`, `N → ∞`, for every `P`,

where `w_p` are the coefficients of the formal series of `LGTLean.Examples.OneLink.GenusForm`
(`integral_re_trace_asymptotic`).  By `genus_form` they have the form of arXiv:1707.09625,
Eq. (3.43); `exists_wilson_expansion` states both facts together.

The proof compares the reflection coefficients `α_n(x)`, `x = N g`, with the truncated formal
solution `φ_n`.  Both solve discrete Painlevé II, `φ` up to `O(x^{-L})`, and `α_0 = φ_0 = 1`.  By
the lower bound `α_n ≥ 1 - n / x` the difference `e_n` satisfies
`2 λ |e_n| ≤ |e_{n+1}| + |e_{n-1}| + O(x^{1-L})` with `λ > 1` for `n ≤ (1 - δ) x`, and a discrete
maximum principle bounds it (`IsGenusSolution.exists_error_bound`).  The constants are not explicit,
and the bound is not uniform as `g → 1`.
-/

open Finset Asymptotics Filter

open scoped LaurentPolynomial

namespace LGT.OneLink.Genus

open LaurentPolynomial (T)

open PowerSeries (coeff)

variable {f : Ser} {δ x : ℝ}

/-- The truncated formal solution at `ξ = n / x`, `h = 1 / x`. -/
noncomputable def approxAlpha (L : ℕ) (f : Ser) (n : ℕ) (x : ℝ) : ℝ := trunc L f (n / x, 1 / x)

/-- The coefficients of positive order of the formal solution vanish at `ξ = 0`. -/
theorem IsGenusSolution.map_eq_one (hf : IsGenusSolution f) :
    PowerSeries.map (ev 1) f = 1 := by
  have h1 : (PowerSeries.map (ev 1) f - 1) * (PowerSeries.map (ev 1) f + 1) = 0 := by
    linear_combination hf.map_sq
  refine sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right fun h ↦ ?_)
  have h2 := congrArg (coeff 0) h
  rw [map_add, PowerSeries.coeff_map, hf.init, ev_T, PowerSeries.coeff_one, map_zero] at h2
  norm_num at h2

theorem IsGenusSolution.approxAlpha_zero (hf : IsGenusSolution f) (L : ℕ) (x : ℝ) :
    approxAlpha (L + 1) f 0 x = 1 := by
  have hu : ∀ F : Lau, val F ((0 : ℕ) / x) = ev 1 F := fun F ↦ by
    have h0 : ((0 : ℕ) : ℝ) / x = 0 := by simp
    have h1 : rootUnit 0 one_pos = 1 := Units.ext (by simp [rootUnit])
    rw [h0, val_of_lt _ one_pos, h1]
  have h1 : ∀ m, ev 1 (coeff m f) = if m = 0 then 1 else 0 := fun m ↦ by
    rw [← PowerSeries.coeff_map, hf.map_eq_one, PowerSeries.coeff_one]
  rw [approxAlpha, trunc, sum_range_succ', sum_eq_zero fun m _ ↦ by
    rw [hu, h1, ite_eq_right (Nat.succ_ne_zero m), zero_mul]]
  rw [hu, h1]
  simp

theorem mem_region (hx : 1 ≤ x) {n : ℕ} (hn : (n : ℝ) + 1 ≤ (1 - δ) * x) :
    ((n : ℝ) / x, 1 / x) ∈ region δ := by
  have hx0 : 0 < x := one_pos.trans_le hx
  refine ⟨by positivity, by positivity, (div_le_one hx0).2 hx, ?_⟩
  rw [← add_div, div_le_iff₀ hx0]
  exact hn

private theorem error_step {h ξ a φ ap am φp φm C1 C2 κ lam : ℝ} {L : ℕ} (hh0 : 0 < h)
    (hξ1 : h ≤ ξ) (hκ0 : 0 < κ) (hl2 : lam * (1 + κ / 2) = 1 + κ) (h1 : 0 ≤ C1) (h2 : 0 ≤ C2)
    (b2 : C2 * h ≤ κ / 2) (b2' : C2 * h ≤ 1) (haφ : κ ≤ a * φ) (hA0 : 0 < 1 - a ^ 2)
    (hP : (1 - a ^ 2) * (ap + am) = 2 * ξ * a) (r2 : |φ * φ - (1 - ξ)| ≤ C2 * h ^ 2)
    (r1 : |(1 - φ ^ 2) * (φp + φm) - 2 * ξ * φ| ≤ C1 * h ^ (L + 2)) :
    2 * lam * |a - φ| ≤ |ap - φp| + |am - φm| + C1 * h ^ (L + 1) := by
  have hξ0 : 0 < ξ := hh0.trans_le hξ1
  have hC2h : C2 * h ^ 2 ≤ C2 * h * ξ := by
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hξ1 (by positivity)
  have hF1 : 1 - φ ^ 2 ≤ ξ * (1 + κ / 2) := by
    linarith [(abs_le.1 r2).1, mul_le_mul_of_nonneg_right b2 hξ0.le]
  have hF0 : 0 ≤ 1 - φ ^ 2 := by
    linarith [(abs_le.1 r2).2, mul_le_mul_of_nonneg_right b2' hξ0.le]
  set r := (1 - φ ^ 2) * (φp + φm) - 2 * ξ * φ with hrdef
  set ep := ap - φp with hep
  set em := am - φm with hem
  have key : 2 * ξ * (1 + a * φ) * (a - φ) = (1 - a ^ 2) * ((1 - φ ^ 2) * (ep + em) + r) := by
    rw [hrdef, hep, hem]; linear_combination -(1 - φ ^ 2) * hP
  have hQ : 0 ≤ 2 * ξ * (1 + a * φ) := by
    have : 0 ≤ 1 + a * φ := by linarith
    positivity
  have h1 : 2 * ξ * (1 + a * φ) * |a - φ| ≤ (1 - φ ^ 2) * (|ep| + |em|) + |r| := by
    rw [← abs_of_nonneg hQ, ← abs_mul, key, abs_mul, abs_of_pos hA0]
    refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith [sq_nonneg a])).trans ?_
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul, abs_of_nonneg hF0]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hF0
  have h2 : |r| ≤ ξ * (C1 * h ^ (L + 1)) := by
    refine r1.trans ?_
    have : h ^ (L + 2) ≤ ξ * h ^ (L + 1) := by
      rw [pow_succ' h (L + 1)]
      exact mul_le_mul_of_nonneg_right hξ1 (by positivity)
    calc C1 * h ^ (L + 2) ≤ C1 * (ξ * h ^ (L + 1)) := mul_le_mul_of_nonneg_left this ‹_›
      _ = _ := by ring
  have h3 : ξ * (2 * (1 + κ) * |a - φ|) ≤
      ξ * ((1 + κ / 2) * (|ep| + |em|) + C1 * h ^ (L + 1)) := by
    have i1 := mul_le_mul_of_nonneg_right hF1 (add_nonneg (abs_nonneg ep) (abs_nonneg em))
    have i2 : 2 * ξ * (1 + κ) * |a - φ| ≤ 2 * ξ * (1 + a * φ) * |a - φ| := by gcongr
    linarith
  have h4 := le_of_mul_le_mul_left h3 hξ0
  have h5 : 0 < 1 + κ / 2 := by positivity
  have hS : 0 ≤ C1 * h ^ (L + 1) := by positivity
  refine le_of_mul_le_mul_left ?_ h5
  have e3 : (1 + κ / 2) * (2 * lam * |a - φ|) = 2 * (1 + κ) * |a - φ| := by
    rw [← hl2]; ring
  rw [e3]
  linarith [mul_nonneg hκ0.le hS]

/-- The inequality for the error of the truncated formal solution. -/
theorem IsGenusSolution.exists_error_bound (hf : IsGenusSolution f) (hδ : 0 < δ) (hδ1 : δ < 1)
    (L : ℕ) : ∃ lam C X : ℝ, 1 < lam ∧ 0 ≤ C ∧ 1 ≤ X ∧ ∀ x, X ≤ x → ∀ M : ℕ,
      (M : ℝ) + 1 ≤ (1 - δ) * x → ∀ n ≤ M,
        |plaqAlpha n x - approxAlpha (L + 2) f n x| ≤
          C * (1 / x) ^ (L + 1) + C * (lam ^ n / lam ^ M) := by
  obtain ⟨C1, hC1⟩ := isBigO_principal.1 (hf.residual hδ (L + 2))
  have a0 := approx_trunc (δ := δ) (L := L + 2) f
  have hf1 : coeff 1 f = 0 := by
    rw [hf.unique isGenusSolution_genusSol]; exact coeff_genusSol_odd odd_one
  obtain ⟨C2, hC2⟩ := isBigO_principal.1 ((a0.mul hδ a0).mono hδ (Nat.le_add_left 2 L))
  obtain ⟨C3, hC3⟩ := isBigO_principal.1 (a0.mono hδ (show 1 ≤ L + 2 by omega))
  obtain ⟨C4, hC4⟩ := isBigO_principal.1 (a0.isBigO_one hδ)
  set κ : ℝ := δ ^ 2 / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  set lam : ℝ := (1 + κ) / (1 + κ / 2) with hlam
  have hl : 1 < lam := by rw [hlam, one_lt_div (by positivity)]; linarith
  have hl2 : lam * (1 + κ / 2) = 1 + κ := by rw [hlam]; field_simp
  let X : ℝ := 1 + 2 * |C2| / κ + |C2| + 2 * |C3| / δ
  have hX2 : 1 + 2 * |C2| / κ ≤ X := by
    have : 0 ≤ |C2| + 2 * |C3| / δ := by positivity
    simp only [X]; linarith
  have hX3 : 1 + 2 * |C3| / δ ≤ X := by
    have : 0 ≤ 2 * |C2| / κ + |C2| := by positivity
    simp only [X]; linarith
  have hX4 : 1 + |C2| ≤ X := by
    have : 0 ≤ 2 * |C2| / κ + 2 * |C3| / δ := by positivity
    simp only [X]; linarith
  let C : ℝ := |C1| / (2 * (lam - 1)) + (1 + |C4|)
  have hl0 : 0 < lam - 1 := sub_pos.2 hl
  have hC : 0 ≤ C := by positivity
  refine ⟨lam, C, X, hl, hC, by linarith [abs_nonneg C2], fun x hxX M hM n hn ↦ ?_⟩
  have hx1 : 1 ≤ x := by linarith [abs_nonneg C2]
  have hx0 : 0 < x := one_pos.trans_le hx1
  set h : ℝ := 1 / x with hh
  have hh0 : 0 < h := by positivity
  have hreg : ∀ k ≤ M, ((k : ℝ) / x, h) ∈ region δ := fun k hk ↦
    mem_region hx1 (by have : (k : ℝ) ≤ M := by exact_mod_cast hk
                       linarith)
  have hxh : x * h = 1 := by rw [hh]; field_simp
  have b2 : |C2| * h ≤ κ / 2 := by
    have h1 : 2 * |C2| / κ ≤ x := by linarith
    rw [div_le_iff₀ hκ0] at h1
    rw [hh, mul_one_div, div_le_iff₀ hx0]; linarith
  have b2' : |C2| * h ≤ 1 := by
    rw [hh, mul_one_div, div_le_one hx0]; linarith
  have b3 : |C3| * h ≤ δ / 2 := by
    have h1 : 2 * |C3| / δ ≤ x := by linarith
    rw [div_le_iff₀ hδ] at h1
    rw [hh, mul_one_div, div_le_iff₀ hx0]; linarith
  let u : ℕ → ℝ := fun n ↦ |plaqAlpha n x - approxAlpha (L + 2) f n x|
  have hu0 : u 0 ≤ 0 := by
    simp only [u]; rw [plaqAlpha_zero, hf.approxAlpha_zero, sub_self, abs_zero]
  have huM : u M ≤ 1 + |C4| := by
    have h1 := hC4 _ (hreg M le_rfl)
    rw [norm_one, mul_one, Real.norm_eq_abs] at h1
    have h2 := plaqAlpha_pos M hx0
    have h3 := plaqAlpha_le_one M hx0
    refine (abs_sub _ _).trans (add_le_add ?_ (h1.trans (le_abs_self _)))
    rw [abs_of_pos h2]; exact h3
  have hstep : ∀ k, k + 1 < M → 2 * lam * u (k + 1) ≤ u (k + 2) + u k + |C1| * h ^ (L + 1) := by
    intro k hk
    set ξ : ℝ := ((k + 1 : ℕ) : ℝ) / x with hξ
    have hr := hreg (k + 1) hk.le
    have hξ1 : h ≤ ξ := by
      rw [hh, hξ]; push_cast
      exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) hx0.le
    have hξ0 : 0 < ξ := hh0.trans_le hξ1
    have hξδ : ξ ≤ 1 - δ := (region_mem' hδ hr).2
    have hξl : ξ < 1 := by linarith
    have e1 : ((k + 2 : ℕ) : ℝ) / x = ξ + h := by rw [hh, hξ]; push_cast; ring
    have e2 : (k : ℝ) / x = ξ - h := by rw [hh, hξ]; push_cast; ring
    have r1 := hC1 _ hr
    have r2 := hC2 _ hr
    have r3 := hC3 _ hr
    set a := plaqAlpha (k + 1) x with ha
    set φ := approxAlpha (L + 2) f (k + 1) x with hφ
    have hp : trunc (L + 2) f (ξ + h, h) = approxAlpha (L + 2) f (k + 2) x := by
      rw [approxAlpha, e1]
    have hm : trunc (L + 2) f (ξ - h, h) = approxAlpha (L + 2) f k x := by
      rw [approxAlpha, e2]
    -- the values of the truncations of low order
    have t1 : trunc 1 f (ξ, h) = √(1 - ξ) := by
      simp [trunc, hf.init, val_T_one hξl]
    have t2 : trunc 2 (f * f) (ξ, h) = 1 - ξ := by
      have c0 : coeff 0 (f * f) = T 2 := by
        rw [PowerSeries.coeff_mul]
        simp [hf.init, ← LaurentPolynomial.T_add]
      have c1 : coeff 1 (f * f) = 0 := by
        rw [PowerSeries.coeff_mul]
        simp [Finset.Nat.antidiagonal_succ, hf1]
      rw [trunc, sum_range_succ, sum_range_one, c0, c1, val_zero, val_T_two hξl]
      simp
    have r1' : |(1 - φ ^ 2) * (approxAlpha (L + 2) f (k + 2) x + approxAlpha (L + 2) f k x) -
        2 * ξ * φ| ≤ |C1| * h ^ (L + 2) := by
      rw [← hp, ← hm]
      have := r1.trans (mul_le_mul_of_nonneg_right (le_abs_self C1) (norm_nonneg _))
      rwa [Real.norm_of_nonneg (by positivity : 0 ≤ h ^ (L + 2))] at this
    have r2' : |φ * φ - (1 - ξ)| ≤ |C2| * h ^ 2 := by
      rw [← t2]
      have := r2.trans (mul_le_mul_of_nonneg_right (le_abs_self C2) (norm_nonneg _))
      rwa [Real.norm_of_nonneg (by positivity : 0 ≤ h ^ 2)] at this
    have r3' : |φ - √(1 - ξ)| ≤ |C3| * h := by
      rw [← t1]
      have := r3.trans (mul_le_mul_of_nonneg_right (le_abs_self C3) (norm_nonneg _))
      rwa [Real.norm_of_nonneg (by positivity : 0 ≤ h ^ 1), pow_one] at this
    have hsq : 1 - ξ ≤ √(1 - ξ) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hφ0 : δ / 2 ≤ φ := by linarith [(abs_le.1 r3').1]
    have haξ : δ ≤ a := by
      have := le_plaqAlpha hx0 (k + 1)
      linarith
    have haφ : κ ≤ a * φ := by
      calc κ = δ * (δ / 2) := by rw [hκ]; ring
        _ ≤ a * φ := mul_le_mul haξ hφ0 (by positivity) (by linarith)
    have hP := plaqAlpha_painleve k hx0
    rw [← ha, show 2 * ((k : ℝ) + 1) / x = 2 * ξ by rw [hξ]; push_cast; ring] at hP
    exact error_step hh0 hξ1 hκ0 hl2 (abs_nonneg _) (abs_nonneg _) b2 b2' haφ
      (plaqAlpha_sq_lt k hx0) hP r2' r1'
  have hfin := le_of_two_mul_le hl (by positivity : 0 ≤ |C1| * h ^ (L + 1))
    (by positivity : 0 ≤ 1 + |C4|) hu0 huM hstep hn
  refine hfin.trans (add_le_add ?_ ?_)
  · rw [mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simp only [C]; linarith [abs_nonneg C4]
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ |C1| / (2 * (lam - 1)) := by positivity
    simp only [C]; linarith

/-! ### The limit `N → ∞` at fixed coupling -/

variable {g : ℝ}

/-- The reflection coefficients near `n = N` at `x = N g`; here `N` stands for `n + 1`. -/
theorem IsGenusSolution.isBigO_alpha (hf : IsGenusSolution f) (hg : 1 < g) (L : ℕ) {j : ℕ}
    (hj : j ≤ 2) :
    (fun n : ℕ ↦ plaqAlpha (n + j) ((n + 1) * g) - approxAlpha (L + 2) f (n + j) ((n + 1) * g))
      =O[atTop] fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ (L + 1) := by
  have hg0 : 0 < g := by linarith
  have hg1 : 1 / g < 1 := (div_lt_one hg0).2 hg
  obtain ⟨lam, C, X, hl, hC, hX, H⟩ := hf.exists_error_bound (δ := (1 - 1 / g) / 2)
    (by linarith) (by have : 0 < 1 / g := by positivity
                      linarith) L
  have hl0 : 0 < lam := one_pos.trans hl
  obtain ⟨K, hK⟩ := (tendsto_pow_const_div_const_pow_of_one_lt (L + 1) hl).bddAbove_range
  have hK' : ∀ m : ℕ, (m : ℝ) ^ (L + 1) / lam ^ m ≤ K := fun m ↦ hK ⟨m, rfl⟩
  have hK0 : 0 ≤ K := le_trans (by positivity) (hK' 0)
  set c : ℝ := (g - 1) / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  refine IsBigO.of_bound (C + C * (K / (c / 2) ^ (L + 1))) ?_
  filter_upwards [eventually_ge_atTop ⌈X + 8 / c⌉₊] with n hn
  have hn' : X + 8 / c ≤ (n : ℝ) := Nat.ceil_le.1 hn
  have h8 : 0 < 8 / c := by positivity
  have hnc : 8 ≤ c * ((n : ℝ) + 1) := by
    have : 8 / c ≤ (n : ℝ) + 1 := by linarith
    rw [div_le_iff₀ hc0] at this; linarith
  set y : ℝ := (g + 1) / 2 * ((n : ℝ) + 1) with hy
  have hyc : y = (n : ℝ) + 1 + c * ((n : ℝ) + 1) := by rw [hy, hc]; ring
  have hy0 : 0 ≤ y := by positivity
  have hfl1 := Nat.floor_le hy0
  have hfl2 := Nat.lt_floor_add_one y
  obtain ⟨M, hM⟩ : ∃ M, ⌊y⌋₊ = M + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 ↦ by
    rw [h0] at hfl2; push_cast at hfl2; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [hM] at hfl1 hfl2
  push_cast at hfl1 hfl2
  have hjr : (j : ℝ) ≤ 2 := by exact_mod_cast hj
  have hnM : n + j ≤ M := by
    have : ((n + j : ℕ) : ℝ) ≤ M := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hnM
  have hmr : c / 2 * ((n : ℝ) + 1) ≤ m := by
    have : (M : ℝ) = n + j + m := by exact_mod_cast hm
    linarith
  have hx1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) * g := le_mul_of_one_le_right (by positivity) hg.le
  have h1 := H (((n : ℝ) + 1) * g) (by linarith) M (by
    have : (1 - (1 - 1 / g) / 2) * (((n : ℝ) + 1) * g) = y := by rw [hy]; field_simp; ring
    rw [this]; exact hfl1) (n + j) hnM
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  refine h1.trans ?_
  rw [add_mul C]
  refine add_le_add ?_ ?_
  · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hC
    exact one_div_le_one_div_of_le (by positivity) hx1
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have hm0 : 0 < c / 2 * ((n : ℝ) + 1) := by positivity
    have h2 : (c / 2 * ((n : ℝ) + 1)) ^ (L + 1) ≤ K * lam ^ m := by
      refine (pow_le_pow_left₀ hm0.le hmr _).trans ?_
      exact (div_le_iff₀ (pow_pos hl0 m)).1 (hK' m)
    have e1 : lam ^ (n + j) / lam ^ M = 1 / lam ^ m := by
      rw [hm, pow_add lam (n + j) m]
      have := (pow_pos hl0 (n + j)).ne'
      field_simp
    have e2 : K / (c / 2) ^ (L + 1) * (1 / ((n : ℝ) + 1)) ^ (L + 1) =
        K / (c / 2 * ((n : ℝ) + 1)) ^ (L + 1) := by
      rw [mul_pow, one_div, inv_pow]; field_simp
    rw [e1, e2, div_le_div_iff₀ (pow_pos hl0 m) (pow_pos hm0 _), one_mul]
    exact h2

theorem val_eq_ev (hg : 1 < g) (F : Lau) : val F (1 / g) = ev (sUnit g hg) F :=
  val_of_lt F ((div_lt_one (by linarith)).2 hg)

/-- The exact Wilson loop has the expansion given by the formal series, to every order. -/
theorem IsGenusSolution.isBigO_plaqW (hf : IsGenusSolution f) (hg : 1 < g) (K : ℕ) :
    (fun n : ℕ ↦ plaqW n ((n + 1) * g) / (n + 1) -
      ∑ m ∈ range K, wilsonCoeff f m g hg / ((n : ℝ) + 1) ^ m)
        =O[atTop] fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ K := by
  have hg0 : 0 < g := by linarith
  have hg1 : 1 / g < 1 := (div_lt_one hg0).2 hg
  have hgi : 0 < 1 / g := by positivity
  let δ : ℝ := (1 - 1 / g) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  let a : ℕ → ℕ → ℝ := fun j n ↦ plaqAlpha (n + j) ((n + 1) * g)
  let b : ℕ → ℕ → ℝ := fun j n ↦ approxAlpha (K + 2) f (n + j) ((n + 1) * g)
  let E : ℕ → ℝ := fun n ↦ (1 / ((n : ℝ) + 1)) ^ K
  have hle : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n ↦
    (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hE1 : E =O[atTop] fun _ ↦ (1 : ℝ) := IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ by
    rw [norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) (hle n))
  have hab : ∀ j ≤ 2, (fun n ↦ a j n - b j n) =O[atTop] E := fun j hj ↦
    (hf.isBigO_alpha hg K hj).trans (IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ by
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_of_le_one (by positivity) (hle n) (Nat.le_succ K)))
  have ha : ∀ j, (a j) =O[atTop] fun _ ↦ (1 : ℝ) := fun j ↦
    IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ by
      have hx : 0 < ((n : ℝ) + 1) * g := by positivity
      rw [norm_one, mul_one, Real.norm_of_nonneg (plaqAlpha_pos _ hx).le]
      exact plaqAlpha_le_one _ hx)
  have hb : ∀ j ≤ 2, (b j) =O[atTop] fun _ ↦ (1 : ℝ) := fun j hj ↦
    ((ha j).sub ((hab j hj).trans hE1)).congr_left fun n ↦ by ring
  have h1 : (fun _ : ℕ ↦ (1 : ℝ)) =O[atTop] fun _ ↦ (1 : ℝ) := isBigO_refl _ _
  -- the exact expression against the truncated one
  have hD : (fun n ↦ (1 - a 1 n ^ 2) * (1 + a 2 n * a 0 n) -
      (1 - b 1 n ^ 2) * (1 + b 2 n * b 0 n)) =O[atTop] E := by
    have m1 : ∀ {u v e : ℕ → ℝ}, u =O[atTop] e → v =O[atTop] (fun _ ↦ (1 : ℝ)) →
        (fun n ↦ u n * v n) =O[atTop] e := fun hu hv ↦ by simpa using hu.mul hv
    have t1 := m1 (m1 (hab 1 (by omega)) ((ha 1).add (hb 1 (by omega))))
      (h1.add (m1 (ha 2) (ha 0)))
    have t2 := (m1 (hab 2 le_rfl) (ha 0)).add (m1 (hab 0 (by omega)) (hb 2 le_rfl))
    have t3 := m1 t2 (h1.sub (m1 (hb 1 (by omega)) (hb 1 (by omega))))
    exact (t3.sub t1).congr_left fun n ↦ by ring
  -- the truncated expression against the formal series
  let p : ℕ → ℝ × ℝ := fun n ↦ (1 / g, 1 / (((n : ℝ) + 1) * g))
  have hp : Tendsto p atTop (𝓟 (region δ)) := by
    rw [tendsto_principal]
    filter_upwards [eventually_ge_atTop ⌈1 / δ⌉₊] with n hn
    have hn' : 1 / δ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have hx : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) * g := le_mul_of_one_le_right (by positivity) hg.le
    have hx0 : 0 < ((n : ℝ) + 1) * g := by positivity
    refine ⟨hgi.le, one_div_pos.2 hx0, (div_le_one hx0).2 ?_, ?_⟩
    · linarith [Nat.cast_nonneg (α := ℝ) n]
    · have h2 : 1 / (((n : ℝ) + 1) * g) ≤ δ := by
        rw [div_le_iff₀ hx0]
        rw [div_le_iff₀ hδ] at hn'
        nlinarith
      change 1 / g + 1 / (((n : ℝ) + 1) * g) ≤ 1 - δ
      have : 1 / g + δ + δ = 1 := by simp only [δ]; ring
      linarith
  have hA : Approx δ (K + 2) (wilsonSer f) fun p ↦ (1 - trunc (K + 2) f p ^ 2) *
      (1 + trunc (K + 2) f (p.1 + p.2, p.2) * trunc (K + 2) f (p.1 - p.2, p.2)) := by
    have h1 := approx_one (L := K + 2) hδ
    have h0 := approx_trunc (δ := δ) (L := K + 2) f
    have h := ((h1.sub hδ (h0.mul hδ h0)).mul hδ (h1.add
      ((approx_shift (L := K + 2) hδ (c := 1) (by simp) f).mul hδ
        (approx_shift (L := K + 2) hδ (c := -1) (by simp) f))))
    rw [← pow_two] at h
    exact h.congr fun p _ ↦ by rw [one_mul, neg_one_mul, ← sub_eq_add_neg]; ring
  have hS := ((hA.mono hδ (Nat.le_add_right K 2)).comp_tendsto hp).trans
    (IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ by
      change ‖(1 / (((n : ℝ) + 1) * g)) ^ K‖ ≤ 1 * ‖(1 / ((n : ℝ) + 1)) ^ K‖
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by positivity)
        (le_mul_of_one_le_right (by positivity) hg.le)) _) :
        ((fun p : ℝ × ℝ ↦ p.2 ^ K) ∘ p) =O[atTop] E)
  refine ((hD.add hS).const_mul_left (g / 2)).congr_left fun n ↦ ?_
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e0 : b 0 n = trunc (K + 2) f ((p n).1 - (p n).2, (p n).2) := by
    simp only [b, p, approxAlpha]; congr 2; push_cast; field_simp; ring
  have e1 : b 1 n = trunc (K + 2) f (p n) := by
    simp only [b, p, approxAlpha]; congr 2; push_cast; field_simp
  have e2 : b 2 n = trunc (K + 2) f ((p n).1 + (p n).2, (p n).2) := by
    simp only [b, p, approxAlpha]; congr 2; push_cast; field_simp; ring
  have e3 : g / 2 * trunc K (wilsonSer f) (p n) =
      ∑ m ∈ range K, wilsonCoeff f m g hg / ((n : ℝ) + 1) ^ m := by
    rw [trunc, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    simp only [p]
    rw [val_eq_ev hg, wilsonCoeff, traceCoeff, zpow_sub_one₀ hgi.ne', zpow_natCast, mul_comm _ g,
      ← one_div_mul_one_div, mul_pow, one_div_pow ((n : ℝ) + 1)]
    field_simp
  have e4 : plaqW n (((n : ℝ) + 1) * g) / ((n : ℝ) + 1) =
      g / 2 * ((1 - a 1 n ^ 2) * (1 + a 2 n * a 0 n)) := by
    simp only [plaqW, a, add_zero]; field_simp
  rw [e4, ← e3]
  simp only [Function.comp_apply]
  rw [← e0, ← e1, ← e2]
  ring

theorem sum_even_odd (w : ℕ → ℝ) (h : ∀ m, Odd m → w m = 0) (P : ℕ) :
    ∑ m ∈ range (2 * P), w m = ∑ p ∈ range P, w (2 * p) := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [show 2 * (P + 1) = 2 * P + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, h _ (odd_two_mul_add_one P), add_zero]

open MeasureTheory in
/-- **The genus expansion is asymptotic**: at fixed `g > 1` the Wilson loop `⟨Re Tr U⟩ / N` of the
one-plaquette integral of `U(N)`, `N = n + 1`, with weight `exp(N g Re Tr U)`, equals
`∑_{p < P} w_p(g) N^{-2p} + O(N^{-2P})` for every `P`, with the coefficients of the formal
series. -/
theorem integral_re_trace_asymptotic
    (μ : ∀ n : ℕ, Measure (Matrix.unitaryGroup (Fin (n + 1)) ℂ))
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, (μ n).IsMulLeftInvariant] (hg : 1 < g) (P : ℕ) :
    (fun n : ℕ ↦ (∫ U, (inclU (n + 1) U).trace.re *
        Real.exp ((n + 1) * g * (inclU (n + 1) U).trace.re) ∂μ n) /
        (∫ U, Real.exp ((n + 1) * g * (inclU (n + 1) U).trace.re) ∂μ n) / (n + 1) -
      ∑ p ∈ range P, wilsonCoeff genusSol (2 * p) g hg / ((n : ℝ) + 1) ^ (2 * p))
        =O[atTop] fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ (2 * P) := by
  have hs := isGenusSolution_genusSol
  refine (hs.isBigO_plaqW hg (2 * P)).congr_left fun n ↦ ?_
  rw [integral_re_trace (μ n) (by positivity : 0 < ((n : ℝ) + 1) * g),
    sum_even_odd _ fun m hm ↦ by rw [genus_odd hs hm, zero_div]]

open MeasureTheory in
/-- **Eq. (3.43) of arXiv:1707.09625 for the integral**: there are polynomials `c_p` of degree at
most `p - 2` such that at every fixed `g > 1` and for every `P`

`⟨Re Tr U⟩ / N = 1 - 1/(2g) - 1/(8 g (g - 1) N²) + ∑_{2 ≤ p < P} c_p(g) / ((g - 1)^{3p-2} N^{2p})`

up to `O(N^{-2P})`, `N = n + 1 → ∞`. -/
theorem exists_wilson_expansion
    (μ : ∀ n : ℕ, Measure (Matrix.unitaryGroup (Fin (n + 1)) ℂ))
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, (μ n).IsMulLeftInvariant] :
    ∃ c : ℕ → Polynomial ℝ, (∀ p, (c p).natDegree ≤ p - 2) ∧ ∀ g : ℝ, 1 < g → ∀ P : ℕ,
      (fun n : ℕ ↦ (∫ U, (inclU (n + 1) U).trace.re *
          Real.exp ((n + 1) * g * (inclU (n + 1) U).trace.re) ∂μ n) /
          (∫ U, Real.exp ((n + 1) * g * (inclU (n + 1) U).trace.re) ∂μ n) / (n + 1) -
        (1 - 1 / (2 * g) + -1 / (8 * g * (g - 1)) / ((n : ℝ) + 1) ^ 2 +
          ∑ p ∈ range P, (c (p + 2)).eval g / (g - 1) ^ (3 * (p + 2) - 2) /
            ((n : ℝ) + 1) ^ (2 * (p + 2))))
          =O[atTop] fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ (2 * (P + 2)) := by
  have hs := isGenusSolution_genusSol
  choose! c hc hc' using fun (p : ℕ) (hp : 2 ≤ p) ↦ genus_form hs hp
  refine ⟨fun p ↦ if 2 ≤ p then c p else 0, fun p ↦ ?_, fun g hg P ↦ ?_⟩
  · dsimp only
    split_ifs with h
    · exact hc p h
    · simp
  refine (integral_re_trace_asymptotic μ hg (P + 2)).congr_left fun n ↦ ?_
  congr 1
  rw [sum_range_succ', sum_range_succ', mul_zero, zero_add, mul_one, genus_zero hs, genus_one hs,
    pow_zero, div_one]
  have : ∀ p ∈ range P, wilsonCoeff genusSol (2 * (p + 1 + 1)) g hg /
      ((n : ℝ) + 1) ^ (2 * (p + 1 + 1)) = (if 2 ≤ p + 2 then c (p + 2) else 0).eval g /
        (g - 1) ^ (3 * (p + 2) - 2) / ((n : ℝ) + 1) ^ (2 * (p + 2)) := fun p _ ↦ by
    rw [ite_eq_left (Nat.le_add_left 2 p), hc' (p + 2) (Nat.le_add_left 2 p) g hg]
  rw [sum_congr rfl this]
  ring

end LGT.OneLink.Genus

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.GenusAsymptotics
import LGTLean.Examples.OneLink.PlaquetteLoops

/-!
# The genus expansions of `⟨Tr U³⟩` and of `⟨Tr U Tr U²⟩_c` are asymptotic

For the average over `U(N)` with weight `exp(N g Re Tr U)`, `g > 1` fixed, `N → ∞`:

* `exists_cubic_expansion` : Eq. (3.47) of arXiv:1707.09625 for `W_3 = ⟨Tr U³⟩ / N`;
* `exists_pair_expansion` : Eq. (3.57) for `W_{1,2} = ⟨Tr U Tr U²⟩ - ⟨Tr U⟩ ⟨Tr U²⟩`,

both as asymptotic expansions to every order.  They follow from the expansion of the reflection
coefficients (`IsGenusSolution.isBigO_alpha`) and the exact formulas `plaqAvg_cube_eq`,
`plaqAvg_pair_eq`.  The constants are not explicit and the bounds are not uniform as `g → 1`.
-/

open Finset Asymptotics Filter

open scoped LaurentPolynomial Polynomial

namespace LGT.OneLink.Genus

open LaurentPolynomial (T)

open PowerSeries (coeff X)

variable {f F G : Ser} {g : ℝ} {K : ℕ} {u v : ℕ → ℝ}

/-- `u_N = F(1/g, 1/(N g)) + O(N^{-K})`; here `N` stands for `n + 1`. -/
def Expands (g : ℝ) (K : ℕ) (F : Ser) (u : ℕ → ℝ) : Prop :=
  (fun n : ℕ ↦ u n - trunc K F (1 / g, 1 / (((n : ℝ) + 1) * g)))
    =O[atTop] fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ K

private theorem margin (hg : 1 < g) : 0 < (1 - 1 / g) / 2 := by
  have : 1 / g < 1 := (div_lt_one (by linarith)).2 hg
  linarith

private theorem tendsto_region (hg : 1 < g) :
    Tendsto (fun n : ℕ ↦ ((1 / g, 1 / (((n : ℝ) + 1) * g)) : ℝ × ℝ)) atTop
      (𝓟 (region ((1 - 1 / g) / 2))) := by
  have hδ := margin hg
  have hgi : 0 < 1 / g := one_div_pos.2 (by linarith)
  rw [tendsto_principal]
  filter_upwards [eventually_ge_atTop ⌈1 / ((1 - 1 / g) / 2)⌉₊] with n hn
  have hn' := Nat.ceil_le.1 hn
  rw [div_le_iff₀ hδ] at hn'
  have hx : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) * g := le_mul_of_one_le_right (by positivity) hg.le
  have hx0 : 0 < ((n : ℝ) + 1) * g := by positivity
  refine ⟨hgi.le, one_div_pos.2 hx0, (div_le_one hx0).2 ?_, ?_⟩
  · linarith [Nat.cast_nonneg (α := ℝ) n]
  · have h2 : 1 / (((n : ℝ) + 1) * g) ≤ (1 - 1 / g) / 2 := by
      rw [div_le_iff₀ hx0]
      nlinarith
    change 1 / g + 1 / (((n : ℝ) + 1) * g) ≤ 1 - (1 - 1 / g) / 2
    linarith

/-- An approximation on the region gives an expansion as `N → ∞`. -/
theorem Approx.expands (hg : 1 < g) {Φ : ℝ × ℝ → ℝ} (h : Approx ((1 - 1 / g) / 2) K F Φ) :
    Expands g K F fun n ↦ Φ (1 / g, 1 / (((n : ℝ) + 1) * g)) := by
  refine (h.comp_tendsto (tendsto_region hg)).trans (IsBigO.of_bound 1
    (Eventually.of_forall fun n ↦ ?_))
  change ‖(1 / (((n : ℝ) + 1) * g)) ^ K‖ ≤ 1 * ‖(1 / ((n : ℝ) + 1)) ^ K‖
  have hg0 : 0 < g := by linarith
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by positivity)
    (le_mul_of_one_le_right (by positivity) hg.le)) _

theorem Expands.congr_sub (h : Expands g K F u)
    (h' : (fun n ↦ v n - u n) =O[atTop] fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ K) :
    Expands g K F v :=
  (h'.add h).congr_left fun n ↦ by ring

theorem inv_pow_isBigO_one (K : ℕ) :
    (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ K) =O[atTop] fun _ ↦ (1 : ℝ) :=
  IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ by
    rw [norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2
      (by linarith [Nat.cast_nonneg (α := ℝ) n])))

private theorem trunc_isBigO_one (hg : 1 < g) (F : Ser) :
    (fun n : ℕ ↦ trunc K F (1 / g, 1 / (((n : ℝ) + 1) * g))) =O[atTop] fun _ ↦ (1 : ℝ) :=
  ((approx_trunc F).isBigO_one (margin hg)).comp_tendsto (tendsto_region hg)

theorem Expands.isBigO_one (hg : 1 < g) (h : Expands g K F u) : u =O[atTop] fun _ ↦ (1 : ℝ) :=
  ((IsBigO.trans h (inv_pow_isBigO_one K)).add (trunc_isBigO_one (K := K) hg F)).congr_left
    fun n ↦ by ring

theorem Expands.sub (h : Expands g K F u) (h' : Expands g K G v) :
    Expands g K (F - G) fun n ↦ u n - v n := by
  refine (IsBigO.sub h h').congr_left fun n ↦ ?_
  have : ∀ a b : Lau, ∀ ξ, val (a - b) ξ = val a ξ - val b ξ := fun a b ξ ↦ by
    rw [val, val, val]; split_ifs <;> simp
  simp only [trunc, map_sub, this, sub_mul, sum_sub_distrib]
  ring

theorem Expands.add (h : Expands g K F u) (h' : Expands g K G v) :
    Expands g K (F + G) fun n ↦ u n + v n := by
  refine (IsBigO.add h h').congr_left fun n ↦ ?_
  simp only [trunc, map_add, val_add, add_mul, sum_add_distrib]
  ring

theorem Expands.mul (hg : 1 < g) (h : Expands g K F u) (h' : Expands g K G v) :
    Expands g K (F * G) fun n ↦ u n * v n := by
  have h1 := ((approx_trunc (δ := (1 - 1 / g) / 2) (L := K) F).mul (margin hg)
    (approx_trunc G)).expands hg
  refine h1.congr_sub ?_
  have t1 := IsBigO.mul h (h'.isBigO_one hg)
  have t2 := (trunc_isBigO_one (K := K) hg F).mul h'
  simp only [mul_one, one_mul] at t1 t2
  exact (t1.add t2).congr_left fun n ↦ by ring

theorem expands_C (hg : 1 < g) (a : Lau) :
    Expands g K (PowerSeries.C a) fun _ ↦ val a (1 / g) :=
  (approx_C (margin hg) a).expands hg

theorem expands_one (hg : 1 < g) : Expands g K 1 fun _ ↦ 1 := (approx_one (margin hg)).expands hg

theorem expands_X (hg : 1 < g) : Expands g K X fun n ↦ 1 / (((n : ℝ) + 1) * g) := by
  have hδ := margin hg
  have h : Approx ((1 - 1 / g) / 2) K X fun p ↦ p.2 := by
    rcases Nat.lt_or_ge K 2 with hK | hK
    · have e : (fun p : ℝ × ℝ ↦ p.2 - trunc K X p) = fun p ↦ p.2 ^ 1 := by
        funext p
        have : trunc K X p = 0 := sum_eq_zero fun m hm ↦ by
          rw [PowerSeries.coeff_X, ite_eq_right (by have := mem_range.1 hm; omega), val_zero,
            zero_mul]
        rw [this, sub_zero, pow_one]
      rw [Approx, e]
      exact isBigO_pow (by omega)
    · refine IsBigO.congr' (isBigO_zero (fun p : ℝ × ℝ ↦ p.2 ^ K) _)
        (eventually_principal.2 fun p hp ↦ ?_) EventuallyEq.rfl
      have : trunc K X p = p.2 := by
        rw [trunc, sum_eq_single 1]
        · rw [PowerSeries.coeff_X, ite_eq_left rfl, val_one (region_lt hδ hp), one_mul, pow_one]
        · intro m _ hm
          rw [PowerSeries.coeff_X, ite_eq_right hm, val_zero, zero_mul]
        · intro h; exact absurd (mem_range.2 hK) h
      simp only [this, sub_self]
  exact h.expands hg

private theorem expands_alpha (hf : IsGenusSolution f) (hg : 1 < g) {j : ℕ} (hj : j ≤ 2)
    {Φ : ℝ × ℝ → ℝ} (h : Approx ((1 - 1 / g) / 2) (K + 2) F Φ)
    (h' : ∀ n : ℕ, Φ (1 / g, 1 / (((n : ℝ) + 1) * g)) =
      approxAlpha (K + 2) f (n + j) ((n + 1) * g)) :
    Expands g K F fun n ↦ plaqAlpha (n + j) ((n + 1) * g) := by
  refine ((h.mono (margin hg) (Nat.le_add_right K 2)).expands hg).congr_sub ?_
  simp only [h']
  refine (hf.isBigO_alpha hg K hj).trans (IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_))
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_of_le_one (by positivity) ((div_le_one (by positivity)).2
    (by linarith [Nat.cast_nonneg (α := ℝ) n])) (Nat.le_succ K)

/-- The expansion of `α_N`. -/
theorem IsGenusSolution.expands_mid (hf : IsGenusSolution f) (hg : 1 < g) :
    Expands g K f fun n ↦ plaqAlpha (n + 1) ((n + 1) * g) := by
  refine expands_alpha hf hg (by omega) (approx_trunc f) fun n ↦ ?_
  have : g ≠ 0 := by linarith
  rw [approxAlpha]; congr 2; push_cast; field_simp

/-- The expansion of `Y = (1 - α_N²)(1 + α_{N+1} α_{N-1})`. -/
theorem IsGenusSolution.expands_Y (hf : IsGenusSolution f) (hg : 1 < g) :
    Expands g K (wilsonSer f) fun n ↦ plaqY n ((n + 1) * g) := by
  have hg0 : g ≠ 0 := by linarith
  have hδ := margin hg
  have h1 : Expands g K (shiftHom 1 f) fun n ↦ plaqAlpha (n + 2) ((n + 1) * g) := by
    refine expands_alpha hf hg le_rfl (approx_shift hδ (by simp) f) fun n ↦ ?_
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [approxAlpha]; congr 2; push_cast; field_simp; ring
  have h2 : Expands g K (shiftHom (-1) f) fun n ↦ plaqAlpha (n + 0) ((n + 1) * g) := by
    refine expands_alpha hf hg (by omega) (approx_shift hδ (by simp) f) fun n ↦ ?_
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [approxAlpha]; congr 2; push_cast; field_simp; ring
  have h0 := hf.expands_mid (K := K) hg
  have hone := expands_one (K := K) hg
  have h := (hone.sub (h0.mul hg h0)).mul hg (hone.add (h1.mul hg h2))
  rw [← pow_two] at h
  exact h.congr_sub ((isBigO_zero _ _).congr_left fun n ↦ by rw [plaqY, add_zero]; ring)

private theorem val_two (hg : 1 < g) : val 2 (1 / g) = 2 := by
  rw [val_eq_ev hg, map_ofNat]

private theorem val_four (hg : 1 < g) : val 4 (1 / g) = 4 := by
  rw [val_eq_ev hg, map_ofNat]

/-- The expansion of `2 h ⟨Tr U³⟩`. -/
theorem IsGenusSolution.expands_cubic (hf : IsGenusSolution f) (hg : 1 < g) :
    Expands g K (cubicSer f) fun n ↦
      (1 - plaqY n ((n + 1) * g)) * (plaqY n ((n + 1) * g) - 4 * (1 / g) ^ 2) -
        4 * (1 / ((n + 1) * g)) ^ 2 * (1 - plaqAlpha (n + 1) ((n + 1) * g) ^ 2 -
          plaqY n ((n + 1) * g)) := by
  have hY := hf.expands_Y (K := K) hg
  have h0 := hf.expands_mid (K := K) hg
  have hone := expands_one (K := K) hg
  have hX := expands_X (K := K) hg
  have h4 := expands_C (K := K) hg 4
  have hξ := hone.sub (expands_C (K := K) hg (T 2))
  have h := ((hone.sub hY).mul hg (hY.sub (h4.mul hg (hξ.mul hg hξ)))).sub
    ((h4.mul hg (hX.mul hg hX)).mul hg ((hone.sub (h0.mul hg h0)).sub hY))
  have e : (1 - wilsonSer f) * (wilsonSer f - PowerSeries.C 4 * ((1 - PowerSeries.C (T 2)) *
      (1 - PowerSeries.C (T 2)))) - PowerSeries.C 4 * (X * X) * (1 - f * f - wilsonSer f) =
        cubicSer f := by
    rw [cubicSer, y, map_ofNat]; ring
  rw [e] at h
  refine h.congr_sub ((isBigO_zero _ _).congr_left fun n ↦ ?_)
  rw [val_four hg, val_T_two ((div_lt_one (by linarith)).2 hg)]
  ring

/-- The expansion of `V` with `⟨Tr U Tr U²⟩_c = -(2/g) V`. -/
theorem IsGenusSolution.expands_pair (hf : IsGenusSolution f) (hg : 1 < g) :
    Expands g K (pairSer f) fun n ↦
      2 - plaqAlpha (n + 1) ((n + 1) * g) ^ 2 - 2 * plaqY n ((n + 1) * g) := by
  have h0 := hf.expands_mid (K := K) hg
  have h2 := expands_C (K := K) hg 2
  have h := (h2.sub (h0.mul hg h0)).sub (h2.mul hg (hf.expands_Y (K := K) hg))
  have e : PowerSeries.C 2 - f * f - PowerSeries.C 2 * wilsonSer f = pairSer f := by
    rw [pairSer, map_ofNat]; ring
  rw [e] at h
  refine h.congr_sub ((isBigO_zero _ _).congr_left fun n ↦ ?_)
  rw [val_two hg]
  ring

/-! ### The coefficients -/

theorem coeff_odd_of_refl (h : refl F = F) {m : ℕ} (hm : Odd m) : coeff m F = 0 := by
  have h3 := congrArg (coeff m) h
  rw [coeff_refl, hm.neg_one_pow, neg_one_mul] at h3
  have h4 : (2 : ℝ) • coeff m F = 0 := by rw [two_smul]; linear_combination -h3
  exact (smul_eq_zero.1 h4).resolve_left two_ne_zero

theorem IsGenusSolution.refl_eq (hf : IsGenusSolution f) : refl f = f := by
  ext i : 1
  rw [coeff_refl]
  rcases Nat.even_or_odd i with h | h
  · rw [h.neg_one_pow, one_mul]
  · rw [hf.unique isGenusSolution_genusSol, coeff_genusSol_odd h, mul_zero]

theorem IsGenusSolution.refl_wilson (hf : IsGenusSolution f) :
    refl (wilsonSer f) = wilsonSer f := by
  have h3 : ∀ c, refl (shiftHom c f) = shiftHom (-c) f := fun c ↦ by
    conv_rhs => rw [← hf.refl_eq]
    rw [shiftHom_refl, neg_neg]
  rw [wilsonSer]
  simp only [map_sub, map_mul, map_add, map_pow, map_one]
  rw [hf.refl_eq, h3, h3, neg_neg]
  ring

private theorem refl_y : refl y = y := by
  ext m : 1
  rw [coeff_refl, y, PowerSeries.coeff_C]
  split_ifs with h
  · simp [h]
  · simp

private theorem refl_X_sq : refl (X ^ 2) = X ^ 2 := by
  ext m : 1
  rw [coeff_refl, PowerSeries.coeff_X_pow]
  split_ifs with h
  · simp [h]
  · simp

theorem IsGenusSolution.refl_cubic (hf : IsGenusSolution f) :
    refl (cubicSer f) = cubicSer f := by
  have h := refl_X_sq
  rw [cubicSer]
  simp only [map_sub, map_mul, map_one, map_ofNat, h, hf.refl_wilson, map_pow refl (1 - y),
    refl_y, map_pow refl f, hf.refl_eq]

theorem IsGenusSolution.refl_pair (hf : IsGenusSolution f) : refl (pairSer f) = pairSer f := by
  rw [pairSer]
  simp only [map_sub, map_mul, map_ofNat, hf.refl_wilson, map_pow, hf.refl_eq]

private theorem sum_traceCoeff (hg : 1 < g) (F : Ser) (K n : ℕ) :
    g / 2 * trunc K F (1 / g, 1 / (((n : ℝ) + 1) * g)) =
      ∑ m ∈ range K, traceCoeff F m g hg / ((n : ℝ) + 1) ^ m := by
  have hgi : 0 < 1 / g := one_div_pos.2 (by linarith)
  have hg0 : 0 < g := by linarith
  rw [trunc, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  simp only
  rw [val_eq_ev hg, traceCoeff, zpow_sub_one₀ hgi.ne', zpow_natCast, mul_comm _ g,
    ← one_div_mul_one_div, mul_pow, one_div_pow ((n : ℝ) + 1)]
  field_simp

private theorem sum_pairCoeff (hg : 1 < g) (f : Ser) (K n : ℕ) :
    -2 / g * trunc K (pairSer f) (1 / g, 1 / (((n : ℝ) + 1) * g)) =
      ∑ m ∈ range K, pairCoeff f m g hg / ((n : ℝ) + 1) ^ m := by
  have hg0 : 0 < g := by linarith
  rw [trunc, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  simp only
  rw [val_eq_ev hg, pairCoeff, ← one_div_mul_one_div, mul_pow, one_div_pow ((n : ℝ) + 1), pow_succ]
  field_simp

/-! ### The expansions of the averages -/

section Haar

open MeasureTheory

variable (μ : ∀ n : ℕ, Measure (Matrix.unitaryGroup (Fin (n + 1)) ℂ))
  [∀ n, IsProbabilityMeasure (μ n)] [∀ n, (μ n).IsMulLeftInvariant]

/-- The formal series for `⟨Tr U³⟩ / N` is asymptotic to the average. -/
theorem cube_asymptotic (hg : 1 < g) (P : ℕ) :
    (fun n : ℕ ↦ plaqAvg (μ n) ((n + 1) * g) (fun W ↦ (W * (W * W)).trace) / (n + 1) -
      ((∑ p ∈ range P, traceCoeff (cubicSer genusSol) (2 * p) g hg / ((n : ℝ) + 1) ^ (2 * p) : ℝ) :
        ℂ)) =O[atTop] fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ (2 * P) := by
  have hs := isGenusSolution_genusSol
  have h := (hs.expands_cubic (K := 2 * P) hg).const_mul_left (g / 2)
  refine (Complex.isBigO_ofReal_left.2 h).congr_left fun n ↦ ?_
  rw [plaqAvg_cube_eq (μ n) (by linarith), ← sum_even_odd (fun m ↦
    traceCoeff (cubicSer genusSol) m g hg / ((n : ℝ) + 1) ^ m) (fun m hm ↦ by
      rw [traceCoeff, coeff_odd_of_refl hs.refl_cubic hm, map_zero, mul_zero, zero_div]),
    ← sum_traceCoeff hg, ← Complex.ofReal_sub, mul_sub]

/-- The formal series for `⟨Tr U Tr U²⟩_c` is asymptotic to the correlator. -/
theorem pair_asymptotic (hg : 1 < g) (P : ℕ) :
    (fun n : ℕ ↦ plaqAvg (μ n) ((n + 1) * g) (fun W ↦ W.trace * (W * W).trace) -
        plaqAvg (μ n) ((n + 1) * g) Matrix.trace *
          plaqAvg (μ n) ((n + 1) * g) (fun W ↦ (W * W).trace) -
      ((∑ p ∈ range P, pairCoeff genusSol (2 * p) g hg / ((n : ℝ) + 1) ^ (2 * p) : ℝ) : ℂ))
        =O[atTop] fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ (2 * P) := by
  have hs := isGenusSolution_genusSol
  have h := (hs.expands_pair (K := 2 * P) hg).const_mul_left (-2 / g)
  refine (Complex.isBigO_ofReal_left.2 h).congr_left fun n ↦ ?_
  rw [plaqAvg_pair_eq (μ n) (by linarith), ← sum_even_odd (fun m ↦
    pairCoeff genusSol m g hg / ((n : ℝ) + 1) ^ m) (fun m hm ↦ by
      rw [pairCoeff, coeff_odd_of_refl hs.refl_pair hm, map_zero, mul_zero, zero_div]),
    ← sum_pairCoeff hg, ← Complex.ofReal_sub, mul_sub]

/-- **Eq. (3.47) of arXiv:1707.09625 for the integral**: there are polynomials `d_p` of degree at
most `p + 1` such that at every fixed `g > 1` and for every `P`

`⟨Tr U³⟩ / N = (g - 1)² (2 g - 5) / (2 g³) + ∑_{1 ≤ p ≤ P} d_p(g) / ((g - 1)^{3p-2} g³ N^{2p})`

up to `O(N^{-2P-2})`, `N = n + 1 → ∞`. -/
theorem exists_cubic_expansion :
    ∃ d : ℕ → ℝ[X], (∀ p, (d p).natDegree ≤ p + 1) ∧ ∀ g : ℝ, 1 < g → ∀ P : ℕ,
      (fun n : ℕ ↦ plaqAvg (μ n) ((n + 1) * g) (fun W ↦ (W * (W * W)).trace) / (n + 1) -
        (((g - 1) ^ 2 * (2 * g - 5) / (2 * g ^ 3) + ∑ p ∈ range P, (d (p + 1)).eval g /
          ((g - 1) ^ (3 * (p + 1) - 2) * g ^ 3) / ((n : ℝ) + 1) ^ (2 * (p + 1)) : ℝ) : ℂ))
            =O[atTop] fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ (2 * (P + 1)) := by
  have hs := isGenusSolution_genusSol
  choose! d hd hd' using fun (p : ℕ) (hp : 1 ≤ p) ↦ cubic_form hs hp
  refine ⟨fun p ↦ if 1 ≤ p then d p else 0, fun p ↦ ?_, fun g hg P ↦ ?_⟩
  · dsimp only
    split_ifs with h
    · exact hd p h
    · simp
  refine (cube_asymptotic μ hg (P + 1)).congr_left fun n ↦ ?_
  congr 2
  rw [sum_range_succ', mul_zero, cubic_zero hs, pow_zero, div_one, add_comm]
  congr 1
  refine sum_congr rfl fun p _ ↦ ?_
  dsimp only
  rw [ite_eq_left (Nat.le_add_left 1 p), hd' (p + 1) (Nat.le_add_left 1 p) g hg]

/-- **Eq. (3.57) of arXiv:1707.09625 for the integral**: there are polynomials `c_p` of degree at
most `p` such that at every fixed `g > 1` and for every `P`

`⟨Tr U Tr U²⟩_c = -2 (g - 1)(g - 2) / g³ + ∑_{1 ≤ p ≤ P} c_p(g) / ((g - 1)^{3p-1} g³ N^{2p})`

up to `O(N^{-2P-2})`, `N = n + 1 → ∞`. -/
theorem exists_pair_expansion :
    ∃ c : ℕ → ℝ[X], (∀ p, (c p).natDegree ≤ p) ∧ ∀ g : ℝ, 1 < g → ∀ P : ℕ,
      (fun n : ℕ ↦ plaqAvg (μ n) ((n + 1) * g) (fun W ↦ W.trace * (W * W).trace) -
          plaqAvg (μ n) ((n + 1) * g) Matrix.trace *
            plaqAvg (μ n) ((n + 1) * g) (fun W ↦ (W * W).trace) -
        ((-2 * (g - 1) * (g - 2) / g ^ 3 + ∑ p ∈ range P, (c (p + 1)).eval g /
          ((g - 1) ^ (3 * (p + 1) - 1) * g ^ 3) / ((n : ℝ) + 1) ^ (2 * (p + 1)) : ℝ) : ℂ))
            =O[atTop] fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ (2 * (P + 1)) := by
  have hs := isGenusSolution_genusSol
  choose! c hc hc' using fun (p : ℕ) (hp : 1 ≤ p) ↦ pair_form hs hp
  refine ⟨fun p ↦ if 1 ≤ p then c p else 0, fun p ↦ ?_, fun g hg P ↦ ?_⟩
  · dsimp only
    split_ifs with h
    · exact hc p h
    · simp
  refine (pair_asymptotic μ hg (P + 1)).congr_left fun n ↦ ?_
  congr 2
  rw [sum_range_succ', mul_zero, pair_zero hs, pow_zero, div_one, add_comm]
  congr 1
  refine sum_congr rfl fun p _ ↦ ?_
  dsimp only
  rw [ite_eq_left (Nat.le_add_left 1 p), hc' (p + 1) (Nat.le_add_left 1 p) g hg]

end Haar

end LGT.OneLink.Genus

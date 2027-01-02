/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.Evaluation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Compact

/-!
# The large-`N` limit at a fixed real coupling

For real `h`, `N → ∞` and `q / N → x > 0`, the function `N⁻² log H_N(h, q)` of arXiv:2008.00773
converges (`LGT.OneLink.tendsto_log_realH`). The limit is explicit in the parameter `K ∈ [0, 1)`
that solves `h² / 4 = K (1 / (1 + K) + x / (1 - K))²` (`LGT.OneLink.couplingK`):
`½ [(1 + 2 x) log (1 - K) + (x² + 2 x) log (1 + K)`
`- (1 + x)² log (((1 - K) + x (1 + K)) / (1 + x))]`
`+ K / (1 + K)² + 2 x K / (1 - K) - x K / (1 + K)` (`LGT.OneLink.limitF`).
There is no restriction on `h`: for `x > 0` no transition occurs in `H_N`.

The recurrences `LGT.OneLink.realV_mul` and `LGT.OneLink.one_sub_realV_mul` hold along `n = N`,
`N ± 1`, and are monotone in the unknowns. Every limit point of `β_n / n` therefore lies between a
subsolution and a supersolution of the limiting equation, whose solution is unique. So `β_n / n`
and `v_n` converge (`LGT.OneLink.tendsto_beta_and_v`), and `(θ log H_n)' = v_n`,
`t (log H_n)' = θ log H_n` are integrated twice by dominated convergence, with `0 ≤ v_n < 1`.
-/

open Filter Set

open scoped Topology

namespace LGT.OneLink

/-! ### The limiting functions -/

/-- `h² / 4` as a function of the parameter `K`. -/
noncomputable def couplingK (x K : ℝ) : ℝ := K * (1 / (1 + K) + x / (1 - K)) ^ 2

/-- The derivative of `couplingK` in `K`. -/
noncomputable def couplingK' (x K : ℝ) : ℝ :=
  (1 / (1 + K) + x / (1 - K)) ^ 2 +
    K * (2 * (1 / (1 + K) + x / (1 - K)) * (-1 / (1 + K) ^ 2 + x / (1 - K) ^ 2))

/-- The limit of `v_N`. -/
noncomputable def limitV (x K : ℝ) : ℝ := (1 - K) / ((1 - K) + x * (1 + K))

/-- The limit of `N⁻² θ log H_N`. -/
noncomputable def limitR (x K : ℝ) : ℝ := K / (1 + K) ^ 2 + x * K / (1 - K)

/-- The limit of `(log H_N)'`. -/
noncomputable def limitL (x K : ℝ) : ℝ :=
  (1 / (1 + K) ^ 2 + x / (1 - K)) / (1 / (1 + K) + x / (1 - K)) ^ 2

/-- The limit of `N⁻² log H_N`. -/
noncomputable def limitF (x K : ℝ) : ℝ :=
  ((1 + 2 * x) * Real.log (1 - K) + (x ^ 2 + 2 * x) * Real.log (1 + K) -
    (1 + x) ^ 2 * Real.log (((1 - K) + x * (1 + K)) / (1 + x))) / 2 +
  K / (1 + K) ^ 2 + 2 * x * K / (1 - K) - x * K / (1 + K)

section Derivatives

variable {x K : ℝ}

theorem hasDerivAt_couplingK (h0 : 0 ≤ K) (h1 : K < 1) :
    HasDerivAt (couplingK x) (couplingK' x K) K := by
  have a : HasDerivAt (fun K : ℝ ↦ 1 + K) 1 K := (hasDerivAt_id K).const_add 1
  have b : HasDerivAt (fun K : ℝ ↦ 1 - K) (-1) K := (hasDerivAt_id K).const_sub 1
  have ha : 1 + K ≠ 0 := by positivity
  have hb : 1 - K ≠ 0 := (sub_pos.mpr h1).ne'
  have := (hasDerivAt_id K).mul
    ((((hasDerivAt_const K (1 : ℝ)).div a ha).add ((hasDerivAt_const K x).div b hb)).pow 2)
  refine this.congr_deriv ?_
  simp only [couplingK', id]
  simp

theorem hasDerivAt_limitR (hx : 0 < x) (h0 : 0 ≤ K) (h1 : K < 1) :
    HasDerivAt (limitR x) (limitV x K * couplingK' x K) K := by
  have a : HasDerivAt (fun K : ℝ ↦ 1 + K) 1 K := (hasDerivAt_id K).const_add 1
  have b : HasDerivAt (fun K : ℝ ↦ 1 - K) (-1) K := (hasDerivAt_id K).const_sub 1
  have ha : 1 + K ≠ 0 := by positivity
  have hb0 : 0 < 1 - K := sub_pos.mpr h1
  have hb : 1 - K ≠ 0 := hb0.ne'
  have hc : (1 - K) + x * (1 + K) ≠ 0 := by positivity
  have := ((hasDerivAt_id K).div (a.pow 2) (pow_ne_zero 2 ha)).add
    (((hasDerivAt_id K).const_mul x).div b hb)
  refine this.congr_deriv ?_
  simp only [couplingK', limitV, id, Pi.pow_apply]
  field_simp
  ring

theorem hasDerivAt_limitF (hx : 0 < x) (h0 : 0 ≤ K) (h1 : K < 1) :
    HasDerivAt (limitF x) (limitL x K * couplingK' x K) K := by
  have a : HasDerivAt (fun K : ℝ ↦ 1 + K) 1 K := (hasDerivAt_id K).const_add 1
  have b : HasDerivAt (fun K : ℝ ↦ 1 - K) (-1) K := (hasDerivAt_id K).const_sub 1
  have ha : 1 + K ≠ 0 := by positivity
  have hb0 : 0 < 1 - K := sub_pos.mpr h1
  have hb : 1 - K ≠ 0 := hb0.ne'
  have hc : (1 - K) + x * (1 + K) ≠ 0 := by positivity
  have hd : 1 + x ≠ 0 := by positivity
  have c := (b.add (a.const_mul x)).div_const (1 + x)
  have := (((((b.log hb).const_mul (1 + 2 * x)).add ((a.log ha).const_mul (x ^ 2 + 2 * x))).sub
    ((c.log (div_ne_zero hc hd)).const_mul ((1 + x) ^ 2))).div_const 2).add
    ((hasDerivAt_id K).div (a.pow 2) (pow_ne_zero 2 ha)) |>.add
    (((hasDerivAt_id K).const_mul (2 * x)).div b hb) |>.sub
    (((hasDerivAt_id K).const_mul x).div a ha)
  refine this.congr_deriv ?_
  have hS : (1 / (1 + K) + x / (1 - K)) ≠ 0 := by positivity
  simp only [couplingK', limitL, id, Pi.pow_apply, Pi.add_apply]
  field_simp
  ring

end Derivatives

/-! ### Convergence of `β_n / n` -/

/-- The scaling regime `n → ∞`, `q / n → x`, `t / n² → s`, `t ≥ 0`, as a filter on the triples
`(n, q, t)`. -/
noncomputable def regime (x s : ℝ) : Filter (ℕ × ℕ × ℝ) :=
  comap (fun p ↦ p.1) atTop ⊓ comap (fun p ↦ (p.2.1 : ℝ) / p.1) (𝓝 x) ⊓
    comap (fun p ↦ p.2.2 / (p.1 : ℝ) ^ 2) (𝓝 s) ⊓ 𝓟 {p | 0 ≤ p.2.2}

theorem tendsto_regime {ι : Type*} {l : Filter ι} {f : ι → ℕ × ℕ × ℝ} {x s : ℝ} :
    Tendsto f l (regime x s) ↔ Tendsto (fun i ↦ (f i).1) l atTop ∧
      Tendsto (fun i ↦ ((f i).2.1 : ℝ) / (f i).1) l (𝓝 x) ∧
      Tendsto (fun i ↦ (f i).2.2 / ((f i).1 : ℝ) ^ 2) l (𝓝 s) ∧ ∀ᶠ i in l, 0 ≤ (f i).2.2 := by
  simp only [regime, tendsto_inf, tendsto_comap_iff, tendsto_principal, mem_ofPred_eq, and_assoc]
  rfl

section Regime

variable {x s : ℝ}

theorem regime_spec : Tendsto (fun p : ℕ × ℕ × ℝ ↦ p.1) (regime x s) atTop ∧
    Tendsto (fun p : ℕ × ℕ × ℝ ↦ (p.2.1 : ℝ) / p.1) (regime x s) (𝓝 x) ∧
    Tendsto (fun p : ℕ × ℕ × ℝ ↦ p.2.2 / (p.1 : ℝ) ^ 2) (regime x s) (𝓝 s) ∧
    ∀ᶠ p in regime x s, 0 ≤ p.2.2 := tendsto_regime.mp tendsto_id

theorem tendsto_succ_ratio :
    Tendsto (fun p : ℕ × ℕ × ℝ ↦ (p.1 : ℝ) / ((p.1 + 1 : ℕ) : ℝ)) (regime x s) (𝓝 1) := by
  have h := (tendsto_natCast_div_add_atTop (1 : ℝ)).comp (regime_spec (x := x) (s := s)).1
  refine h.congr fun p ↦ ?_
  simp

theorem tendsto_pred_ratio :
    Tendsto (fun p : ℕ × ℕ × ℝ ↦ ((p.1 - 1 : ℕ) : ℝ) / (p.1 : ℝ)) (regime x s) (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    refine (tendsto_natCast_div_add_atTop (1 : ℝ)).congr fun p ↦ ?_
    simp
  exact h.comp (regime_spec (x := x) (s := s)).1

theorem tendsto_regime_succ :
    Tendsto (fun p : ℕ × ℕ × ℝ ↦ (p.1 + 1, p.2)) (regime x s) (regime x s) := by
  obtain ⟨h1, h2, h3, h4⟩ := regime_spec (x := x) (s := s)
  have hr := tendsto_succ_ratio (x := x) (s := s)
  refine tendsto_regime.mpr ⟨(tendsto_add_atTop_nat 1).comp h1, ?_, ?_, h4⟩
  · have := h2.mul hr
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [h1.eventually_gt_atTop 0] with p hp
    have : (p.1 : ℝ) ≠ 0 := by positivity
    field_simp
  · have := h3.mul (hr.pow 2)
    rw [one_pow, mul_one] at this
    refine this.congr' ?_
    filter_upwards [h1.eventually_gt_atTop 0] with p hp
    have : (p.1 : ℝ) ≠ 0 := by positivity
    field_simp

theorem tendsto_regime_pred :
    Tendsto (fun p : ℕ × ℕ × ℝ ↦ (p.1 - 1, p.2)) (regime x s) (regime x s) := by
  obtain ⟨h1, h2, h3, h4⟩ := regime_spec (x := x) (s := s)
  have hr := tendsto_pred_ratio (x := x) (s := s)
  refine tendsto_regime.mpr ⟨(tendsto_sub_atTop_nat 1).comp h1, ?_, ?_, h4⟩
  · have := h2.div hr one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [h1.eventually_gt_atTop 1] with p hp
    have h5 : (p.1 : ℝ) ≠ 0 := by positivity
    have h6 : ((p.1 - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : p.1 - 1 ≠ 0)
    dsimp only [Pi.div_apply]
    field_simp
  · have := h3.div (hr.pow 2) (by simp)
    rw [one_pow, div_one] at this
    refine this.congr' ?_
    filter_upwards [h1.eventually_gt_atTop 1] with p hp
    have h5 : (p.1 : ℝ) ≠ 0 := by positivity
    have h6 : ((p.1 - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : p.1 - 1 ≠ 0)
    dsimp only [Pi.div_apply]
    field_simp

/-- `β_n / n`. -/
noncomputable def ratioY (p : ℕ × ℕ × ℝ) : ℝ := realBeta p.1 p.2.1 p.2.2 / p.1

theorem eventually_charge_pos (hx : 0 < x) : ∀ᶠ p in regime x s, 0 < p.2.1 := by
  filter_upwards [regime_spec.2.1.eventually_const_lt hx] with p hp
  by_contra h
  have : p.2.1 = 0 := by omega
  rw [this] at hp
  simp at hp

theorem eventually_ratioY_mem (hx : 0 < x) (hs : 0 ≤ s) :
    ∀ᶠ p in regime x s, ratioY p ∈ Icc 0 (s + 2) := by
  obtain ⟨h1, -, h3, h4⟩ := regime_spec (x := x) (s := s)
  filter_upwards [h1.eventually_gt_atTop 0, h3.eventually_lt_const (lt_add_one s), h4,
    eventually_charge_pos hx] with p hn ht ht0 hq
  have hn' : (0 : ℝ) < p.1 := by exact_mod_cast hn
  have b0 := realBeta_nonneg hq p.1 ht0
  have b1 := one_sub_realV_mul hq p.1 ht0
  have v0 := realV_nonneg p.1 p.2.1 ht0
  have v1 := realV_nonneg (p.1 + 1) p.2.1 ht0
  have w0 := realV_lt_one hq p.1 ht0
  have w1 := realV_lt_one hq (p.1 + 1) ht0
  refine ⟨div_nonneg b0 hn'.le, ?_⟩
  have h5 : realBeta p.1 p.2.1 p.2.2 ^ 2 ≤ p.2.2 := by
    have h6 : (1 - realV p.1 p.2.1 p.2.2) * (1 - realV (p.1 + 1) p.2.1 p.2.2) ≤ 1 := by
      nlinarith
    have h7 := mul_le_of_le_one_right ht0 h6
    have h8 : 0 ≤ realBeta p.1 p.2.1 p.2.2 * p.2.1 := by positivity
    nlinarith
  have h6 : ratioY p ^ 2 < s + 1 := by
    rw [ratioY, div_pow]
    exact (div_le_div_of_nonneg_right h5 (by positivity)).trans_lt ht
  have h7 : 0 ≤ ratioY p := div_nonneg b0 hn'.le
  nlinarith

/-- The fraction `1 - v` in terms of `σ`. -/
private noncomputable def gfun (σ : ℝ) : ℝ := 1 - 1 / (1 + σ)

/-- The recurrence passes to the limit along an ultrafilter. -/
private theorem limit_eq (hx : 0 < x) (U : Ultrafilter (ℕ × ℕ × ℝ))
    (hU : (U : Filter _) ≤ regime x s) {a b c : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (hc : Tendsto ratioY U (𝓝 c)) (ha : Tendsto (fun p : ℕ × ℕ × ℝ ↦ ratioY (p.1 - 1, p.2)) U (𝓝 a))
    (hb : Tendsto (fun p : ℕ × ℕ × ℝ ↦ ratioY (p.1 + 1, p.2)) U (𝓝 b)) :
    Tendsto (fun p : ℕ × ℕ × ℝ ↦ realV p.1 p.2.1 p.2.2) U (𝓝 (1 / (1 + (x + c + a)))) ∧
      c * (c + x) = s * (gfun (x + c + a) * gfun (x + b + c)) := by
  obtain ⟨h1, h2, h3, h4⟩ := regime_spec (x := x) (s := s)
  have hr := (tendsto_pred_ratio (x := x) (s := s)).mono_left hU
  have hr' := (tendsto_succ_ratio (x := x) (s := s)).mono_left hU
  have hv : Tendsto (fun p : ℕ × ℕ × ℝ ↦ realV p.1 p.2.1 p.2.2) U
      (𝓝 (1 / (1 + (x + c + a)))) := by
    have h5 := (((h2.mono_left hU).add hc).add (ha.mul hr)).const_add 1
    rw [mul_one] at h5
    refine (tendsto_const_nhds.div h5 (by positivity)).congr' ?_
    filter_upwards [hU (h1.eventually_gt_atTop 1), hU h4, hU (eventually_charge_pos hx)]
      with p hn ht0 hq
    obtain ⟨n, hn'⟩ : ∃ n, p.1 = n + 1 + 1 := ⟨p.1 - 2, by omega⟩
    have e := realV_mul hq (n + 1) ht0
    have b0 := realBeta_nonneg hq (n + 1 + 1) ht0
    have b1 := realBeta_nonneg hq (n + 1) ht0
    simp only [Pi.div_apply, ratioY, hn', Nat.add_sub_cancel]
    push_cast at e ⊢
    have hpos : (0 : ℝ) < n + 1 + 1 + p.2.1 + realBeta (n + 1 + 1) p.2.1 p.2.2 +
      realBeta (n + 1) p.2.1 p.2.2 := by positivity
    rw [← eq_div_iff hpos.ne'] at e
    rw [e]
    field_simp
    ring
  have hv' : Tendsto (fun p : ℕ × ℕ × ℝ ↦ realV (p.1 + 1) p.2.1 p.2.2) U
      (𝓝 (1 / (1 + (x + b + c)))) := by
    have h5 := ((((h2.mono_left hU).mul hr').add hb).add (hc.mul hr')).const_add 1
    rw [mul_one, mul_one] at h5
    refine (tendsto_const_nhds.div h5 (by positivity)).congr' ?_
    filter_upwards [hU (h1.eventually_gt_atTop 0), hU h4, hU (eventually_charge_pos hx)]
      with p hn ht0 hq
    have hn' : (0 : ℝ) < p.1 := by exact_mod_cast hn
    have e := realV_mul hq p.1 ht0
    have b0 := realBeta_nonneg hq (p.1 + 1) ht0
    have b1 := realBeta_nonneg hq p.1 ht0
    have hpos : (0 : ℝ) < p.1 + 1 + p.2.1 + realBeta (p.1 + 1) p.2.1 p.2.2 +
      realBeta p.1 p.2.1 p.2.2 := by positivity
    rw [← eq_div_iff hpos.ne'] at e
    rw [e]
    simp only [Pi.div_apply, ratioY]
    push_cast
    field_simp
    ring
  refine ⟨hv, ?_⟩
  have l1 : Tendsto (fun p : ℕ × ℕ × ℝ ↦ ratioY p * (ratioY p + (p.2.1 : ℝ) / p.1)) U
      (𝓝 (c * (c + x))) :=
    hc.mul (hc.add (h2.mono_left hU))
  have l2 := (h3.mono_left hU).mul ((hv.const_sub 1).mul (hv'.const_sub 1))
  refine tendsto_nhds_unique l1 (l2.congr' ?_)
  filter_upwards [hU (h1.eventually_gt_atTop 0), hU h4, hU (eventually_charge_pos hx)]
    with p hn ht0 hq
  have hn' : (p.1 : ℝ) ≠ 0 := by positivity
  have e := one_sub_realV_mul hq p.1 ht0
  rw [ratioY, div_mul_eq_mul_div, e]
  field_simp

private theorem gfun_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : gfun a ≤ gfun b := by
  rw [gfun, gfun]
  have := one_div_le_one_div_of_le (by positivity : 0 < 1 + a) (by linarith : 1 + a ≤ 1 + b)
  linarith

private theorem gfun_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ gfun a := by
  have := gfun_mono le_rfl ha
  simpa [gfun] using this

/-- Strict monotonicity of `c (c + x) / g(x + 2 c)²`. -/
private theorem lt_of_equations (hx : 0 < x) {y c : ℝ} (hy : 0 ≤ y) (hyc : y < c)
    (h1 : s * gfun (x + 2 * y) ^ 2 ≤ y * (y + x)) (h2 : c * (c + x) ≤ s * gfun (x + 2 * c) ^ 2) :
    False := by
  have e (z : ℝ) (hz : 0 ≤ z) : gfun (x + 2 * z) = (x + 2 * z) / (1 + (x + 2 * z)) := by
    rw [gfun]; field_simp; ring
  have hc : 0 < c := hy.trans_lt hyc
  rw [e y hy, div_pow, mul_div_assoc', div_le_iff₀ (by positivity)] at h1
  rw [e c hc.le, div_pow, mul_div_assoc', le_div_iff₀ (by positivity)] at h2
  have h3 : y * (y + x) * (x + 2 * c) ^ 2 ≤ c * (c + x) * (x + 2 * y) ^ 2 := by
    have : 0 ≤ x ^ 2 * ((c - y) * (c + y + x)) := by
      have := sub_pos.mpr hyc
      positivity
    linarith
  have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (x + 2 * y) ^ 2)
  have h5 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (x + 2 * c) ^ 2)
  have h6 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (1 + (x + 2 * y)) ^ 2)
  have h7 : 0 < c * (c + x) * (x + 2 * y) ^ 2 := by positivity
  have h8 : c * (c + x) * (x + 2 * y) ^ 2 * (1 + (x + 2 * c)) ^ 2 ≤
      c * (c + x) * (x + 2 * y) ^ 2 * (1 + (x + 2 * y)) ^ 2 := by linarith
  have h9 := le_of_mul_le_mul_left h8 h7
  have h10 : (1 + (x + 2 * y)) ^ 2 < (1 + (x + 2 * c)) ^ 2 := by gcongr
  linarith

/-- The only compact set of nonnegative numbers on which the limit equation holds, with `a` and `b`
in the set in place of the values of the neighbours, is `{y}`. -/
private theorem eq_of_shift (hx : 0 < x) (hs : 0 ≤ s) {y : ℝ} (hy : 0 ≤ y)
    (h : y * (y + x) = s * gfun (x + 2 * y) ^ 2) {Cl : Set ℝ} (hcomp : IsCompact Cl)
    (hCne : Cl.Nonempty) (h0 : ∀ c ∈ Cl, 0 ≤ c)
    (hshift : ∀ c ∈ Cl, ∃ a ∈ Cl, ∃ b ∈ Cl,
      c * (c + x) = s * (gfun (x + c + a) * gfun (x + b + c))) (c : ℝ) (hc : c ∈ Cl) : c = y := by
  have hle : ∀ c ∈ Cl, c ≤ y := by
    obtain ⟨A, hA⟩ := hcomp.exists_isGreatest hCne
    obtain ⟨a, ha, b, hb, e⟩ := hshift A hA.1
    have hA0 := h0 A hA.1
    have ha0 := h0 a ha
    have hb0 := h0 b hb
    have h1 : gfun (x + A + a) ≤ gfun (x + 2 * A) :=
      gfun_mono (by positivity) (by linarith [hA.2 ha])
    have h2 : gfun (x + b + A) ≤ gfun (x + 2 * A) :=
      gfun_mono (by positivity) (by linarith [hA.2 hb])
    have h3 : A * (A + x) ≤ s * gfun (x + 2 * A) ^ 2 := by
      rw [e, sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (gfun_nonneg (by positivity))
        (gfun_nonneg (by positivity))) hs
    have h4 : A ≤ y := by
      by_contra hlt
      exact lt_of_equations hx hy (not_le.mp hlt) h.ge h3
    exact fun c hc ↦ (hA.2 hc).trans h4
  have hge : ∀ c ∈ Cl, y ≤ c := by
    obtain ⟨B, hB⟩ := hcomp.exists_isLeast hCne
    obtain ⟨a, ha, b, hb, e⟩ := hshift B hB.1
    have hB0 := h0 B hB.1
    have h1 : gfun (x + 2 * B) ≤ gfun (x + B + a) :=
      gfun_mono (by positivity) (by linarith [hB.2 ha])
    have h2 : gfun (x + 2 * B) ≤ gfun (x + b + B) :=
      gfun_mono (by positivity) (by linarith [hB.2 hb])
    have h3 : s * gfun (x + 2 * B) ^ 2 ≤ B * (B + x) := by
      rw [e, sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (gfun_nonneg (by positivity))
        ((gfun_nonneg (by positivity)).trans h1)) hs
    have h4 : y ≤ B := by
      by_contra hlt
      exact lt_of_equations hx hB0 (not_le.mp hlt) h3 h.le
    exact fun c hc ↦ h4.trans (hB.2 hc)
  exact le_antisymm (hle c hc) (hge c hc)

/-- `β_n / n` and `v_n` converge in the scaling regime. -/
theorem tendsto_beta_and_v (hx : 0 < x) (hs : 0 ≤ s) {y : ℝ} (hy : 0 ≤ y)
    (h : y * (y + x) = s * (1 - 1 / (1 + (x + 2 * y))) ^ 2) :
    Tendsto ratioY (regime x s) (𝓝 y) ∧
      Tendsto (fun p : ℕ × ℕ × ℝ ↦ realV p.1 p.2.1 p.2.2) (regime x s)
        (𝓝 (1 / (1 + (x + 2 * y)))) := by
  have hmem := eventually_ratioY_mem hx hs
  rcases eq_or_neBot (regime x s) with hbot | hne
  · rw [hbot]; exact ⟨tendsto_bot, tendsto_bot⟩
  let Cl : Set ℝ := {c | ∃ U : Ultrafilter (ℕ × ℕ × ℝ), (U : Filter _) ≤ regime x s ∧
    Tendsto ratioY U (𝓝 c)}
  have hCl : Cl = {c | ClusterPt c (map ratioY (regime x s))} := by
    ext c; exact (mapClusterPt_iff_ultrafilter).symm
  have hsub : Cl ⊆ Icc 0 (s + 2) := by
    rintro c ⟨U, hU, hc⟩
    exact isClosed_Icc.mem_of_tendsto hc (hU hmem)
  have hcomp : IsCompact Cl :=
    isCompact_Icc.of_isClosed_subset (hCl ▸ isClosed_setOfPred_clusterPt) hsub
  -- every ultrafilter below the regime has a limit in `Cl`
  have hex (U : Ultrafilter (ℕ × ℕ × ℝ)) (hU : (U : Filter _) ≤ regime x s) :
      ∃ c ∈ Cl, Tendsto ratioY U (𝓝 c) := by
    obtain ⟨c, -, hc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := s + 2)).ultrafilter_le_nhds
      (U.map ratioY) (le_principal_iff.mpr (hU hmem))
    exact ⟨c, ⟨U, hU, hc⟩, hc⟩
  have hexm (f : ℕ × ℕ × ℝ → ℕ × ℕ × ℝ) (hf : Tendsto f (regime x s) (regime x s))
      (U : Ultrafilter (ℕ × ℕ × ℝ)) (hU : (U : Filter _) ≤ regime x s) :
      ∃ c ∈ Cl, Tendsto (fun p ↦ ratioY (f p)) U (𝓝 c) := by
    have h1 : ((U.map f : Ultrafilter _) : Filter _) ≤ regime x s := by
      rw [Ultrafilter.coe_map]; exact hf.mono_left hU
    obtain ⟨c, hcC, hc⟩ := hex _ h1
    rw [Ultrafilter.coe_map] at hc
    exact ⟨c, hcC, tendsto_map'_iff.mp hc⟩
  have hshift (U : Ultrafilter (ℕ × ℕ × ℝ)) (hU : (U : Filter _) ≤ regime x s) {c : ℝ}
      (hc : Tendsto ratioY U (𝓝 c)) : ∃ a ∈ Cl, ∃ b ∈ Cl,
        Tendsto (fun p : ℕ × ℕ × ℝ ↦ realV p.1 p.2.1 p.2.2) U (𝓝 (1 / (1 + (x + c + a)))) ∧
        c * (c + x) = s * (gfun (x + c + a) * gfun (x + b + c)) := by
    obtain ⟨a, haC, ha⟩ := hexm _ tendsto_regime_pred U hU
    obtain ⟨b, hbC, hb⟩ := hexm _ tendsto_regime_succ U hU
    have hc0 : 0 ≤ c := (hsub ⟨U, hU, hc⟩).1
    exact ⟨a, haC, b, hbC, limit_eq hx U hU (hsub haC).1 (hsub hbC).1 hc0 hc ha hb⟩
  have hCne : Cl.Nonempty := by
    obtain ⟨c, hc, -⟩ := hex (Ultrafilter.of (regime x s)) (Ultrafilter.of_le _)
    exact ⟨c, hc⟩
  have hg : gfun (x + 2 * y) = 1 - 1 / (1 + (x + 2 * y)) := rfl
  rw [← hg] at h
  have heq (c : ℝ) (hc : c ∈ Cl) : c = y :=
    eq_of_shift hx hs hy h hcomp hCne (fun c hc ↦ (hsub hc).1) (fun c ⟨U, hU, hc⟩ ↦ by
      obtain ⟨a, ha, b, hb, -, e⟩ := hshift U hU hc
      exact ⟨a, ha, b, hb, e⟩) c hc
  constructor <;> rw [tendsto_iff_ultrafilter] <;> intro U hU
  · obtain ⟨c, hcC, hc⟩ := hex U hU
    exact heq c hcC ▸ hc
  · obtain ⟨c, hcC, hc⟩ := hex U hU
    obtain ⟨a, ha, b, hb, hv, -⟩ := hshift U hU hc
    rw [heq c hcC, heq a ha] at hv
    convert hv using 3
    ring

/-- `v_n` converges to `limitV x K` when `t / n² → couplingK x K`. -/
theorem tendsto_realV (hx : 0 < x) {K : ℝ} (h0 : 0 ≤ K) (h1 : K < 1) :
    Tendsto (fun p : ℕ × ℕ × ℝ ↦ realV p.1 p.2.1 p.2.2) (regime x (couplingK x K))
      (𝓝 (limitV x K)) := by
  have hb : 0 < 1 - K := sub_pos.mpr h1
  have h := (tendsto_beta_and_v hx (s := couplingK x K) (by rw [couplingK]; positivity)
    (y := x * K / (1 - K)) (by positivity) (by rw [couplingK]; field_simp; ring)).2
  convert h using 2
  rw [limitV]
  field_simp
  ring

end Regime

/-! ### Integration -/

/-- If the derivatives converge boundedly and the values agree at `0`, the functions converge. -/
theorem tendsto_of_deriv {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {K C : ℝ}
    (hK : 0 ≤ K) {f f' : ι → ℝ → ℝ} {g g' : ℝ → ℝ}
    (hf : ∀ i, ∀ k ∈ Icc 0 K, HasDerivAt (f i) (f' i k) k)
    (hfc : ∀ i, ContinuousOn (f' i) (Icc 0 K)) (hC : ∀ᶠ i in l, ∀ k ∈ Ioc 0 K, |f' i k| ≤ C)
    (hg : ∀ k ∈ Icc 0 K, HasDerivAt g (g' k) k) (hgc : ContinuousOn g' (Icc 0 K))
    (h0 : ∀ i, f i 0 = g 0) (hlim : ∀ k ∈ Ioc 0 K, Tendsto (fun i ↦ f' i k) l (𝓝 (g' k))) :
    Tendsto (fun i ↦ f i K) l (𝓝 (g K)) := by
  have hu : uIcc 0 K = Icc 0 K := uIcc_of_le hK
  have e1 (i : ι) : ∫ k in (0 : ℝ)..K, f' i k = f i K - f i 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun k hk ↦ hf i k (hu ▸ hk))
      (ContinuousOn.intervalIntegrable (hu ▸ hfc i))
  have e2 : ∫ k in (0 : ℝ)..K, g' k = g K - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun k hk ↦ hg k (hu ▸ hk))
      (ContinuousOn.intervalIntegrable (hu ▸ hgc))
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := 0) (b := K) (l := l) (F := f') (f := g') (fun _ ↦ C)
    (Eventually.of_forall fun i ↦ by
      rw [uIoc_of_le hK]
      exact ((hfc i).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (hC.mono fun i hi ↦ MeasureTheory.ae_of_all _ fun k hk ↦ by
      rw [uIoc_of_le hK] at hk
      exact hi k hk)
    intervalIntegrable_const
    (MeasureTheory.ae_of_all _ fun k hk ↦ by
      rw [uIoc_of_le hK] at hk
      exact hlim k hk)
  simp only [e1, e2, h0] at h
  simpa using h.add_const (g 0)

theorem continuousOn_couplingK' (x : ℝ) {K : ℝ} (h1 : K < 1) :
    ContinuousOn (couplingK' x) (Icc 0 K) := by
  have ha : ∀ k ∈ Icc 0 K, 1 + k ≠ 0 := fun k hk ↦ by have := hk.1; positivity
  have hb : ∀ k ∈ Icc 0 K, 1 - k ≠ 0 := fun k hk ↦ by linarith [hk.2] |> fun h : 0 < 1 - k ↦ h.ne'
  have ha2 : ∀ k ∈ Icc 0 K, (1 + k) ^ 2 ≠ 0 := fun k hk ↦ pow_ne_zero 2 (ha k hk)
  have hb2 : ∀ k ∈ Icc 0 K, (1 - k) ^ 2 ≠ 0 := fun k hk ↦ pow_ne_zero 2 (hb k hk)
  unfold couplingK'
  fun_prop (disch := assumption)

theorem couplingK_nonneg {x K : ℝ} (h0 : 0 ≤ K) : 0 ≤ couplingK x K := by
  rw [couplingK]; positivity

@[simp] theorem couplingK_zero (x : ℝ) : couplingK x 0 = 0 := by simp [couplingK]

theorem continuousOn_realH (N q : ℕ) : ContinuousOn (realH N q) (Ici 0) := fun t _ ↦
  (hasDerivAt_evalR (seriesHt_mem_entire N q) t).continuousAt.continuousWithinAt

theorem continuousOn_realV (N q : ℕ) : ContinuousOn (realV N q) (Ici 0) := by
  unfold realV
  exact (continuousOn_const.mul ((continuousOn_realH _ _).mul (continuousOn_realH _ _))).div
    ((continuousOn_realH _ _).pow 2) fun t ht ↦ pow_ne_zero 2 (realH_pos N q ht).ne'

/-- `|θ log H_N| ≤ t`. -/
theorem abs_realR_le {q : ℕ} (hq : 0 < q) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |realR N q t| ≤ t := by
  have h := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (f := realR N q) (f' := realV N q)
    (fun s (hs : s ∈ Icc 0 t) ↦ (hasDerivAt_realR N q hs.1).hasDerivWithinAt)
    (fun s (hs : s ∈ Icc 0 t) ↦ by
      rw [Real.norm_of_nonneg (realV_nonneg N q hs.1)]
      exact (realV_lt_one hq N hs.1).le)
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  simpa [abs_of_nonneg ht] using h

section Main

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {N q : ι → ℕ} {x : ℝ}

omit [l.IsCountablyGenerated] in
theorem tendsto_regime_of_ratio (hN : Tendsto N l atTop)
    (hq : Tendsto (fun i ↦ (q i : ℝ) / N i) l (𝓝 x)) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun i ↦ (N i, q i, (N i : ℝ) ^ 2 * s)) l (regime x s) := by
  refine tendsto_regime.mpr ⟨hN, hq, ?_, Eventually.of_forall fun i ↦ by positivity⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0] with i hi
  have : (N i : ℝ) ≠ 0 := by positivity
  field_simp

omit [l.IsCountablyGenerated] in
theorem eventually_pos_of_ratio (hx : 0 < x)
    (hq : Tendsto (fun i ↦ (q i : ℝ) / N i) l (𝓝 x)) : ∀ᶠ i in l, 0 < q i := by
  filter_upwards [hq.eventually_const_lt hx] with i hi
  by_contra h
  have : q i = 0 := by omega
  rw [this] at hi
  simp at hi

theorem exists_bound_couplingK' (x : ℝ) {K : ℝ} (h1 : K < 1) :
    ∃ C, ∀ k ∈ Icc 0 K, |couplingK' x k| ≤ C :=
  isCompact_Icc.exists_bound_of_continuousOn (continuousOn_couplingK' x h1)

private theorem abs_mul_le_of {n a b C : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ C) :
    |a * (n ^ 2 * b) / n ^ 2| ≤ C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans hb
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using hC
  · have : a * (n ^ 2 * b) / n ^ 2 = a * b := by field_simp
    rw [this, abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans (one_mul C).le

/-- `N⁻² θ log H_N` converges. -/
theorem tendsto_realR (hx : 0 < x) (hN : Tendsto N l atTop)
    (hq : Tendsto (fun i ↦ (q i : ℝ) / N i) l (𝓝 x)) {K : ℝ} (h0 : 0 ≤ K) (h1 : K < 1) :
    Tendsto (fun i ↦ realR (N i) (q i) ((N i : ℝ) ^ 2 * couplingK x K) / (N i : ℝ) ^ 2) l
      (𝓝 (limitR x K)) := by
  obtain ⟨C, hC⟩ := exists_bound_couplingK' x h1
  have hk1 : ∀ k ∈ Icc 0 K, k < 1 := fun k hk ↦ hk.2.trans_lt h1
  have hcont : ContinuousOn (couplingK x) (Icc 0 K) := fun k hk ↦
    (hasDerivAt_couplingK hk.1 (hk1 k hk)).continuousAt.continuousWithinAt
  refine tendsto_of_deriv (C := C) h0
    (f := fun i k ↦ realR (N i) (q i) ((N i : ℝ) ^ 2 * couplingK x k) / (N i : ℝ) ^ 2)
    (f' := fun i k ↦ realV (N i) (q i) ((N i : ℝ) ^ 2 * couplingK x k) *
      ((N i : ℝ) ^ 2 * couplingK' x k) / (N i : ℝ) ^ 2)
    (g := limitR x) (g' := fun k ↦ limitV x k * couplingK' x k) ?_ ?_ ?_
    (fun k hk ↦ hasDerivAt_limitR hx hk.1 (hk1 k hk)) ?_ (fun i ↦ by simp [limitR]) ?_
  · intro i k hk
    have hs := couplingK_nonneg (x := x) hk.1
    exact ((hasDerivAt_realR (N i) (q i) (by positivity)).comp k
      ((hasDerivAt_couplingK hk.1 (hk1 k hk)).const_mul _)).div_const _
  · intro i
    refine ((((continuousOn_realV _ _).comp (continuousOn_const.mul hcont) fun k hk ↦ ?_)).mul
      (continuousOn_const.mul (continuousOn_couplingK' x h1))).div_const _
    have hs := couplingK_nonneg (x := x) hk.1
    exact mem_Ici.mpr (mul_nonneg (sq_nonneg _) hs)
  · filter_upwards [eventually_pos_of_ratio hx hq] with i hi k hk
    have hs := couplingK_nonneg (x := x) hk.1.le
    have ht : 0 ≤ (N i : ℝ) ^ 2 * couplingK x k := by positivity
    refine abs_mul_le_of ?_ (hC k (Ioc_subset_Icc_self hk))
    rw [abs_of_nonneg (realV_nonneg _ _ ht)]
    exact (realV_lt_one hi _ ht).le
  · have hV : ContinuousOn (limitV x) (Icc 0 K) := fun k hk ↦ by
      have hb := hk1 k hk
      have hb' : 0 < 1 - k := sub_pos.mpr hb
      have := hk.1
      have hc : (1 - k) + x * (1 + k) ≠ 0 := by positivity
      unfold limitV
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
    exact hV.mul (continuousOn_couplingK' x h1)
  · intro k hk
    have h := (tendsto_realV hx hk.1.le (hk1 k (Ioc_subset_Icc_self hk))).comp
      (tendsto_regime_of_ratio hN hq (couplingK_nonneg (x := x) hk.1.le))
    refine (h.mul_const (couplingK' x k)).congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with i hi
    have : (N i : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply]
    field_simp

/-- **The large-`N` limit at fixed real coupling.** Let `N → ∞` and `q / N → x > 0`. For
`0 ≤ K < 1` and `t = (N h / 2)²` with `h² / 4 = K (1 / (1 + K) + x / (1 - K))²`,
`N⁻² log H_N(h, q) → limitF x K`. -/
theorem tendsto_log_realH (hx : 0 < x) (hN : Tendsto N l atTop)
    (hq : Tendsto (fun i ↦ (q i : ℝ) / N i) l (𝓝 x)) {K : ℝ} (h0 : 0 ≤ K) (h1 : K < 1) :
    Tendsto (fun i ↦ Real.log (realH (N i) (q i) ((N i : ℝ) ^ 2 * couplingK x K)) / (N i : ℝ) ^ 2)
      l (𝓝 (limitF x K)) := by
  obtain ⟨C, hC⟩ := exists_bound_couplingK' x h1
  have hk1 : ∀ k ∈ Icc 0 K, k < 1 := fun k hk ↦ hk.2.trans_lt h1
  have hcont : ContinuousOn (couplingK x) (Icc 0 K) := fun k hk ↦
    (hasDerivAt_couplingK hk.1 (hk1 k hk)).continuousAt.continuousWithinAt
  have hspos : ∀ k ∈ Ioc 0 K, 0 < couplingK x k := fun k hk ↦ by
    have := hk.1
    have hb : 0 < 1 - k := sub_pos.mpr (hk1 k (Ioc_subset_Icc_self hk))
    rw [couplingK]; positivity
  have hD (N q : ℕ) : ContinuousOn
      (fun t ↦ evalR (PowerSeries.derivative (seriesHt N q)) t / realH N q t) (Ici 0) := by
    refine ContinuousOn.div (fun t _ ↦ ?_) (continuousOn_realH N q)
      fun t ht ↦ (realH_pos N q ht).ne'
    exact (hasDerivAt_evalR (derivative_mem_entire
      (seriesHt_mem_entire N q)) t).continuousAt.continuousWithinAt
  refine tendsto_of_deriv (C := C) h0
    (f := fun i k ↦ Real.log (realH (N i) (q i) ((N i : ℝ) ^ 2 * couplingK x k)) / (N i : ℝ) ^ 2)
    (f' := fun i k ↦ (fun t ↦ evalR (PowerSeries.derivative (seriesHt (N i) (q i))) t /
      realH (N i) (q i) t) ((N i : ℝ) ^ 2 * couplingK x k) *
      ((N i : ℝ) ^ 2 * couplingK' x k) / (N i : ℝ) ^ 2)
    (g := limitF x) (g' := fun k ↦ limitL x k * couplingK' x k) ?_ ?_ ?_
    (fun k hk ↦ hasDerivAt_limitF hx hk.1 (hk1 k hk)) ?_ (fun i ↦ ?_) ?_
  · intro i k hk
    have hs := couplingK_nonneg (x := x) hk.1
    exact ((hasDerivAt_log_realH (N i) (q i) (by positivity)).comp k
      ((hasDerivAt_couplingK hk.1 (hk1 k hk)).const_mul _)).div_const _
  · intro i
    refine ((((hD _ _).comp (continuousOn_const.mul hcont) fun k hk ↦ ?_)).mul
      (continuousOn_const.mul (continuousOn_couplingK' x h1))).div_const _
    have hs := couplingK_nonneg (x := x) hk.1
    exact mem_Ici.mpr (mul_nonneg (sq_nonneg _) hs)
  · filter_upwards [eventually_pos_of_ratio hx hq, hN.eventually_gt_atTop 0] with i hi hNi k hk
    have hs := hspos k hk
    have hN' : (0 : ℝ) < N i := by exact_mod_cast hNi
    have ht : 0 < (N i : ℝ) ^ 2 * couplingK x k := by positivity
    refine abs_mul_le_of ?_ (hC k (Ioc_subset_Icc_self hk))
    have h2 := abs_realR_le hi (N i) ht.le
    rw [realR_eq, abs_mul, abs_of_pos ht] at h2
    exact le_of_mul_le_mul_left (by rwa [mul_one]) ht
  · have hL : ContinuousOn (limitL x) (Icc 0 K) := fun k hk ↦ by
      have hb := hk1 k hk
      have hb' : 0 < 1 - k := sub_pos.mpr hb
      have h3 := hk.1
      have e1 : 1 - k ≠ 0 := hb'.ne'
      have e2 : 1 + k ≠ 0 := by positivity
      have e3 : (1 + k) ^ 2 ≠ 0 := by positivity
      have e4 : (1 / (1 + k) + x / (1 - k)) ^ 2 ≠ 0 := by positivity
      unfold limitL
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
    exact hL.mul (continuousOn_couplingK' x h1)
  · have h2 : realH (N i) (q i) 0 = 1 := by
      have := realV_at_zero 0 0
      rw [realH, evalR, tsum_eq_single 0 fun m hm ↦ by simp [hm]]
      simp [constantCoeff_seriesHt]
    have h3 : (1 + x) / (1 + x) = 1 := div_self (by positivity)
    simp [h2, limitF, h3]
  · intro k hk
    have hs := hspos k hk
    have hkk := hk1 k (Ioc_subset_Icc_self hk)
    have h := (tendsto_realR hx hN hq hk.1.le hkk).div_const (couplingK x k)
    have e : limitR x k / couplingK x k = limitL x k := by
      have hb' : 0 < 1 - k := sub_pos.mpr hkk
      have h3 := hk.1
      rw [limitR, couplingK, limitL]
      field_simp
    rw [e] at h
    refine (h.mul_const (couplingK' x k)).congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with i hi
    have : (N i : ℝ) ≠ 0 := by positivity
    rw [realR_eq]
    field_simp

end Main

/-- Every coupling is attained by the parameter `K`. -/
theorem exists_couplingK {x s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) :
    ∃ K, 0 ≤ K ∧ K < 1 ∧ couplingK x K = s := by
  -- at `1 - K = x / (x + s + 1)` the coupling exceeds `s`
  let K₀ : ℝ := max (1 / 2) (1 - x / (s + 1))
  have hx' : 0 < x / (s + 1) := by positivity
  have h1 : K₀ < 1 := max_lt (by norm_num) (by linarith)
  have h2 : 1 / 2 ≤ K₀ := le_max_left _ _
  have h0 : 0 ≤ K₀ := by linarith
  have h3 : 1 - K₀ ≤ x / (s + 1) := by have := le_max_right (1 / 2 : ℝ) (1 - x / (s + 1)); linarith
  have hb : 0 < 1 - K₀ := sub_pos.mpr h1
  have h4 : s + 1 ≤ x / (1 - K₀) := by
    rw [le_div_iff₀ hb]
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
  have h5 : s ≤ couplingK x K₀ := by
    rw [couplingK]
    have h6 : s + 1 ≤ 1 / (1 + K₀) + x / (1 - K₀) := by
      have : 0 ≤ 1 / (1 + K₀) := by positivity
      linarith
    have h7 : (s + 1) ^ 2 ≤ (1 / (1 + K₀) + x / (1 - K₀)) ^ 2 := by gcongr
    have h8 : 0 ≤ (1 / (1 + K₀) + x / (1 - K₀)) ^ 2 := by positivity
    nlinarith
  have hcont : ContinuousOn (couplingK x) (Icc 0 K₀) := fun k hk ↦
    (hasDerivAt_couplingK hk.1 (hk.2.trans_lt h1)).continuousAt.continuousWithinAt
  obtain ⟨K, hK, e⟩ := intermediate_value_Icc h0 hcont ⟨by rwa [couplingK_zero], h5⟩
  exact ⟨K, hK.1, hK.2.trans_lt h1, e⟩

end LGT.OneLink

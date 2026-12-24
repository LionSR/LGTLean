/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.Basic

/-!
# The order of a product formula

Let `𝔸` be a complete normed real algebra and `H ∈ 𝔸`. A curve `𝒮 : ℝ → 𝔸` has order `p` with
respect to `H` if `𝒮(t) = e^{tH} + O(t^{p+1})` as `t → 0`. For the product `𝒮(t) = ∏_{X ∈ r}
e^{tX}` of exponentials along a list the file proves

* the equivalence of the order conditions on the additive, the exponentiated and the multiplicative
  error, and on the derivatives at `0`;
* that the order is at least `1` exactly when `∑_{X ∈ r} X = H`, and, as a consequence, the bound
  `‖e^{t ∑ X}‖ ≤ e^{|t| ∑ ω_X}` from bounds `‖e^{uX}‖ ≤ e^{|u| ω_X}` on the factors;
* that a curve with `𝒮(t) 𝒮(-t) = 1` of odd order `p` has order `p + 1`;
* that Suzuki's formula `𝒮_{2k}` has order `2k`.

These statements mention no gauge theory and belong in QICLean.

Source: Childs, Su, Tran, Wiebe and Zhu, "A Theory of Trotter Error", arXiv:1912.08854:
`order.tex`, line 13 (the conditions on the derivatives) and line 76 (rules for order
conditions); `theory.tex`, lines 57–82 (the three types of error) and 103–120 (the equivalent order
conditions); `prelim.tex`, lines 134–151 (order `2k` of `𝒮_{2k}`, which the source quotes from
Suzuki). The conditions are proved for curves with `p + 1` continuous derivatives at `0`, where the
rule of line 76 and the theorem of lines 103–120 assume infinitely many.

## Main definitions

* `ProductFormula.IsOrder S H p` — `S(t) - e^{tH} = O(t^{p+1})`.

## Main results

* `ProductFormula.isBigO_pow_iff_iteratedDeriv`, `ProductFormula.isBigO_pow_succ_iff_deriv` — the
  conditions on the derivatives.
* `ProductFormula.isOrder_tfae` — the equivalent order conditions.
* `ProductFormula.isOrder_one_iff` — order `1` is `∑ X = H`.
* `ProductFormula.expGrowth_sum` — growth of `e^{t ∑ X}`.
* `ProductFormula.IsOrder.succ_of_symmetric` — symmetric curves gain an order.
* `ProductFormula.isOrder_suzukiList` — `𝒮_{2k+2}` has order `2k + 2`.
-/

open NormedSpace Set Filter Asymptotics
open scoped Topology

namespace ProductFormula

/-! ### Orders of vanishing of curves -/

section Vanishing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}

/-- A curve that is differentiable near `0`, vanishes at `0` and has derivative `O(t^n)` is
`O(t^{n+1})`, by the mean value inequality. -/
private theorem isBigO_pow_succ_of_deriv {n : ℕ} (hf : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t)
    (h0 : f 0 = 0) (h : deriv f =O[𝓝 0] fun t : ℝ ↦ t ^ n) :
    f =O[𝓝 0] fun t : ℝ ↦ t ^ (n + 1) := by
  obtain ⟨C, hC0, hC⟩ := h.exists_nonneg
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hf.and hC.bound)
  refine IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rw [mem_ball_zero_iff] at ht
  have hs : ∀ u ∈ Metric.closedBall (0 : ℝ) |t|, u ∈ Metric.ball (0 : ℝ) δ := fun u hu ↦
    Metric.closedBall_subset_ball ht hu
  have h1 := (convex_closedBall (0 : ℝ) |t|).norm_image_sub_le_of_norm_deriv_le (f := f)
    (C := C * |t| ^ n) (fun u hu ↦ (hball u (hs u hu)).1) (fun u hu ↦ ?_)
    (Metric.mem_closedBall_self (abs_nonneg t)) (y := t) (by simp)
  · rwa [h0, sub_zero, sub_zero, mul_assoc, Real.norm_eq_abs, ← pow_succ, ← Real.norm_eq_abs,
      ← norm_pow] at h1
  · refine (hball u (hs u hu)).2.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg u) (mem_closedBall_zero_iff.mp hu) n

/-- A curve with `n + 1` continuous derivatives has a derivative with `n` of them. -/
private theorem contDiffAt_deriv {n : ℕ} (hf : ContDiffAt ℝ (n + 1 : ℕ) f 0) :
    ContDiffAt ℝ n (deriv f) 0 :=
  (hf.fderiv_right (m := n) (by push_cast; exact le_rfl)).clm_apply contDiffAt_const

private theorem isBigO_pow_of_iteratedDeriv {n : ℕ} (hf : ContDiffAt ℝ n f 0)
    (h : ∀ i < n, iteratedDeriv i f 0 = 0) : f =O[𝓝 0] fun t : ℝ ↦ t ^ n := by
  induction n generalizing f with
  | zero => simpa using hf.continuousAt.isBigO_one ℝ
  | succ n ih =>
    refine isBigO_pow_succ_of_deriv ?_ (by simpa using h 0 n.succ_pos)
      (ih (contDiffAt_deriv hf) fun i hi ↦ ?_)
    · exact (hf.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by simp)
    · rw [← iteratedDeriv_succ']
      exact h (i + 1) (by omega)

/-- The derivatives at `0` of a polynomial of degree less than `n`. -/
private theorem iteratedDeriv_sum_pow_smul {n : ℕ} (c : ℕ → E) {i : ℕ} (hi : i < n) :
    iteratedDeriv i (fun t : ℝ ↦ ∑ j ∈ Finset.range n, t ^ j • c j) 0 =
      (i.factorial : ℝ) • c i := by
  simp (disch := fun_prop) only [iteratedDeriv_fun_sum, iteratedDeriv_smul_const,
    iteratedDeriv_fun_pow_zero]
  simp [ite_smul, Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_range.mpr hi)]

/-- A polynomial of degree less than `n` that is `O(t^n)` vanishes. -/
theorem eq_zero_of_sum_pow_smul_isBigO {n : ℕ} {c : ℕ → E}
    (h : (fun t : ℝ ↦ ∑ i ∈ Finset.range n, t ^ i • c i) =O[𝓝 0] fun t : ℝ ↦ t ^ n) :
    ∀ i < n, c i = 0 := by
  replace h := h.mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    have h0 : c 0 = 0 := by
      have h1 := h.trans_tendsto (((continuous_pow (n + 1)).tendsto' (0 : ℝ) 0 (by simp)).mono_left
        nhdsWithin_le_nhds)
      have h2 : Continuous fun t : ℝ ↦ ∑ i ∈ Finset.range (n + 1), t ^ i • c i := by fun_prop
      have h3 := tendsto_nhds_unique ((h2.tendsto 0).mono_left nhdsWithin_le_nhds) h1
      simpa [Finset.sum_range_succ'] using h3
    have h1 : (fun t : ℝ ↦ ∑ i ∈ Finset.range n, t ^ i • c (i + 1)) =O[𝓝[≠] 0]
        fun t : ℝ ↦ t ^ n := by
      refine ((isBigO_refl (fun t : ℝ ↦ t⁻¹) (𝓝[≠] 0)).smul h).congr' ?_ ?_ <;>
        filter_upwards [self_mem_nhdsWithin] with t ht
      · rw [Finset.sum_range_succ', h0, smul_zero, add_zero, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, pow_succ', inv_mul_cancel_left₀ ht]
      · rw [smul_eq_mul, pow_succ', inv_mul_cancel_left₀ ht]
    rintro (- | i) hi
    · exact h0
    · exact ih h1 i (by omega)

/-- **The order condition for derivatives** (arXiv:1912.08854, `order.tex`, `lem:order_cond_deriv`,
line 13): a curve with `n` continuous derivatives is `O(t^n)` exactly when its derivatives of order
less than `n` vanish at `0`. -/
theorem isBigO_pow_iff_iteratedDeriv {n : ℕ} (hf : ContDiffAt ℝ n f 0) :
    f =O[𝓝 0] (fun t : ℝ ↦ t ^ n) ↔ ∀ i < n, iteratedDeriv i f 0 = 0 := by
  refine ⟨fun h ↦ ?_, isBigO_pow_of_iteratedDeriv hf⟩
  set c : ℕ → E := fun i ↦ (i.factorial : ℝ)⁻¹ • iteratedDeriv i f 0 with hc
  have hP : ContDiffAt ℝ n (fun t : ℝ ↦ ∑ j ∈ Finset.range n, t ^ j • c j) 0 := by fun_prop
  have h1 : (fun t : ℝ ↦ f t - ∑ j ∈ Finset.range n, t ^ j • c j) =O[𝓝 0] fun t : ℝ ↦ t ^ n :=
    isBigO_pow_of_iteratedDeriv (hf.sub hP) fun i hi ↦ by
      rw [iteratedDeriv_fun_sub (hf.of_le (by exact_mod_cast hi.le))
        (hP.of_le (by exact_mod_cast hi.le)), iteratedDeriv_sum_pow_smul c hi, hc,
        smul_inv_smul₀ (by exact_mod_cast i.factorial_ne_zero), sub_self]
  intro i hi
  have h2 := eq_zero_of_sum_pow_smul_isBigO ((h.sub h1).congr_left fun t ↦ sub_sub_cancel _ _) i hi
  exact (smul_eq_zero_iff_right (by positivity)).mp h2

/-- **The differentiation rule** (arXiv:1912.08854, `order.tex`, `prop:order_cond_rule`, line 76): a
curve with `n + 1` continuous derivatives that vanishes at `0` is `O(t^{n+1})` exactly when its
derivative is `O(t^n)`. -/
theorem isBigO_pow_succ_iff_deriv {n : ℕ} (hf : ContDiffAt ℝ (n + 1 : ℕ) f 0) (h0 : f 0 = 0) :
    f =O[𝓝 0] (fun t : ℝ ↦ t ^ (n + 1)) ↔ deriv f =O[𝓝 0] fun t : ℝ ↦ t ^ n := by
  rw [isBigO_pow_iff_iteratedDeriv hf, isBigO_pow_iff_iteratedDeriv (contDiffAt_deriv hf)]
  simp only [← iteratedDeriv_succ']
  refine ⟨fun h i hi ↦ h (i + 1) (by omega), fun h i hi ↦ ?_⟩
  rcases i with - | i
  · simpa using h0
  · exact h i (by omega)

variable [CompleteSpace E]

/-- An analytic curve is `O(t^n)` exactly when it is `t^n` times an analytic curve. -/
theorem isBigO_pow_iff_exists (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    f =O[𝓝 0] (fun t : ℝ ↦ t ^ n) ↔
      ∃ g : ℝ → E, AnalyticAt ℝ g 0 ∧ ∀ t, f t = t ^ n • g t := by
  constructor
  · intro h
    obtain ⟨g, hg, hfg⟩ := hf.exists_eq_sum_add_pow_mul n
    refine ⟨g, hg, fun t ↦ ?_⟩
    rw [hfg, Finset.sum_eq_zero fun i hi ↦ by
      rw [(isBigO_pow_iff_iteratedDeriv hf.contDiffAt).mp h i (Finset.mem_range.mp hi), smul_zero],
      zero_add]
  · rintro ⟨g, hg, hfg⟩
    have h1 : (fun t : ℝ ↦ t ^ n • g t) =O[𝓝 0] fun t : ℝ ↦ t ^ n • (1 : ℝ) :=
      (isBigO_refl _ _).smul (hg.continuousAt.isBigO_one ℝ)
    simp only [smul_eq_mul, mul_one] at h1
    exact h1.congr_left fun t ↦ (hfg t).symm

end Vanishing

/-! ### The equivalent order conditions -/

section Order

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- **Order `p`**: `S(t) = e^{tH} + O(t^{p+1})` as `t → 0` (arXiv:1912.08854, `prelim.tex`,
lines 148–151). -/
def IsOrder (S : ℝ → 𝔸) (H : 𝔸) (p : ℕ) : Prop :=
  (fun t : ℝ ↦ S t - exp (t • H)) =O[𝓝 0] fun t : ℝ ↦ t ^ (p + 1)

omit [NormedAlgebra ℝ 𝔸] in
/-- Multiplying a curve on the left by an invertible continuous curve does not change its order of
vanishing. -/
theorem isBigO_mul_left_iff {U V : ℝ → 𝔸} (hU : ContinuousAt U 0) (hV : ContinuousAt V 0)
    (hVU : ∀ t, V t * U t = 1) {f : ℝ → 𝔸} {g : ℝ → ℝ} :
    (fun t ↦ U t * f t) =O[𝓝 0] g ↔ f =O[𝓝 0] g := by
  have key : ∀ {W h : ℝ → 𝔸}, ContinuousAt W 0 → h =O[𝓝 0] g →
      (fun t ↦ W t * h t) =O[𝓝 0] g := fun hW hh ↦ by
    simpa only [one_mul] using (hW.isBigO_one ℝ).mul hh
  refine ⟨fun h ↦ (key hV h).congr_left fun t ↦ ?_, key hU⟩
  rw [← mul_assoc, hVU, one_mul]

omit [NormedAlgebra ℝ 𝔸] in
/-- Multiplying a curve on the right by an invertible continuous curve does not change its order
of vanishing. -/
theorem isBigO_mul_right_iff {U V : ℝ → 𝔸} (hU : ContinuousAt U 0) (hV : ContinuousAt V 0)
    (hUV : ∀ t, U t * V t = 1) {f : ℝ → 𝔸} {g : ℝ → ℝ} :
    (fun t ↦ f t * U t) =O[𝓝 0] g ↔ f =O[𝓝 0] g := by
  have key : ∀ {W h : ℝ → 𝔸}, ContinuousAt W 0 → h =O[𝓝 0] g →
      (fun t ↦ h t * W t) =O[𝓝 0] g := fun hW hh ↦ by
    simpa only [mul_one] using hh.mul (hW.isBigO_one ℝ)
  refine ⟨fun h ↦ (key hV h).congr_left fun t ↦ ?_, key hU⟩
  rw [mul_assoc, hUV, mul_one]

variable [CompleteSpace 𝔸]

private theorem continuousAt_exp_smul (X : 𝔸) : ContinuousAt (fun t : ℝ ↦ exp (t • X)) 0 :=
  (analyticAt_exp_smul X 0).continuousAt

private theorem analyticAt_exp_neg_smul (X : 𝔸) :
    AnalyticAt ℝ (fun t : ℝ ↦ exp ((-t) • X)) 0 := by
  simpa only [neg_smul, smul_neg] using analyticAt_exp_smul (-X) 0

/-- **The equivalent order conditions** (arXiv:1912.08854, `theory.tex`, lines 103–120). Let `S` be
a curve with `p + 1` continuous derivatives at `0`, with `S(0) = 1` and with inverse `R` continuous
at `0`. With the additive,
exponentiated and multiplicative errors
`𝒯 = S⁻¹ (S' - H S)`, `ℰ = (S' - H S) S⁻¹`, `ℳ = e^{-tH} S - 1` the following are equivalent:
`S = e^{tH} + O(t^{p+1})`; `𝒯 = O(t^p)`; `ℰ = O(t^p)`; `ℳ = O(t^{p+1})`; the derivatives of
`S - e^{tH}` of order at most `p` vanish at `0`; and `S' - H S = O(t^p)`. -/
theorem isOrder_tfae {S R : ℝ → 𝔸} {p : ℕ} (hS : ContDiffAt ℝ (p + 1 : ℕ) S 0) (h0 : S 0 = 1)
    (hR : ContinuousAt R 0) (hSR : ∀ t, S t * R t = 1) (hRS : ∀ t, R t * S t = 1) (H : 𝔸) :
    List.TFAE [IsOrder S H p,
      (fun t ↦ R t * (deriv S t - H * S t)) =O[𝓝 0] fun t : ℝ ↦ t ^ p,
      (fun t ↦ (deriv S t - H * S t) * R t) =O[𝓝 0] fun t : ℝ ↦ t ^ p,
      (fun t : ℝ ↦ exp ((-t) • H) * S t - 1) =O[𝓝 0] fun t : ℝ ↦ t ^ (p + 1),
      ∀ i ≤ p, iteratedDeriv i (fun t : ℝ ↦ S t - exp (t • H)) 0 = 0,
      (fun t ↦ deriv S t - H * S t) =O[𝓝 0] fun t : ℝ ↦ t ^ p] := by
  have hn := (analyticAt_exp_neg_smul H).continuousAt
  tfae_have 1 ↔ 4 := by
    rw [IsOrder, ← isBigO_mul_left_iff hn (continuousAt_exp_smul H)
      fun t ↦ exp_smul_mul_exp_neg_smul H t]
    simp only [mul_sub, exp_neg_smul_mul_exp_smul]
  tfae_have 4 ↔ 6 := by
    rw [isBigO_pow_succ_iff_deriv
      (((analyticAt_exp_neg_smul H).contDiffAt.mul hS).sub contDiffAt_const) (by simp [h0]),
      ← isBigO_mul_left_iff (f := fun t ↦ deriv S t - H * S t) hn
        (continuousAt_exp_smul H) fun t ↦ exp_smul_mul_exp_neg_smul H t]
    refine isBigO_congr ((hS.eventually (by simp)).mono fun t ht ↦ ?_) .rfl
    have hd : HasDerivAt (fun u : ℝ ↦ exp ((-u) • H)) (-(exp ((-t) • H) * H)) t := by
      have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) H (-t)).scomp t (hasDerivAt_neg t)
      rwa [neg_one_smul] at h
    rw [((hd.fun_mul (ht.differentiableAt (by simp)).hasDerivAt).sub_const 1).deriv]
    noncomm_ring
  tfae_have 2 ↔ 6 := isBigO_mul_left_iff hR hS.continuousAt hSR
  tfae_have 3 ↔ 6 := isBigO_mul_right_iff hR hS.continuousAt hRS
  tfae_have 1 ↔ 5 := by
    rw [IsOrder, isBigO_pow_iff_iteratedDeriv (hS.sub (analyticAt_exp_smul H 0).contDiffAt)]
    simp only [Nat.lt_succ_iff]
  tfae_finish

omit [CompleteSpace 𝔸] in
/-- A curve of order `p` has every lower order. -/
theorem IsOrder.mono {S : ℝ → 𝔸} {H : 𝔸} {p q : ℕ} (h : IsOrder S H p) (hq : q ≤ p) :
    IsOrder S H q := by
  refine h.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
  rw [mem_ball_zero_iff] at ht
  rw [one_mul, norm_pow, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) ht.le (Nat.succ_le_succ hq)

/-- A curve of order `p` is `e^{tH}` plus `t^{p+1}` times an analytic curve. -/
theorem isOrder_iff_exists {S : ℝ → 𝔸} (hS : AnalyticAt ℝ S 0) (H : 𝔸) (p : ℕ) :
    IsOrder S H p ↔
      ∃ g : ℝ → 𝔸, AnalyticAt ℝ g 0 ∧ ∀ t, S t = exp (t • H) + t ^ (p + 1) • g t := by
  rw [IsOrder, isBigO_pow_iff_exists (hS.fun_sub (analyticAt_exp_smul H 0))]
  simp only [sub_eq_iff_eq_add']

/-- **Order one** of a product of exponentials is the condition that the exponents add up to
`H`. -/
theorem isOrder_one_iff (r : List 𝔸) (H : 𝔸) : IsOrder (expProd r) H 1 ↔ r.sum = H := by
  have hd : HasDerivAt (fun t : ℝ ↦ expProd r t - exp (t • H)) (r.sum - H) 0 := by
    have h := (hasDerivAt_expProd r 0).sub (hasDerivAt_exp_smul_const (𝕂 := ℝ) H 0)
    rwa [expProdDeriv_zero, zero_smul, exp_zero, one_mul] at h
  rw [IsOrder, isBigO_pow_iff_iteratedDeriv ((analyticAt_expProd r 0).fun_sub
    (analyticAt_exp_smul H 0)).contDiffAt, ← sub_eq_zero (a := r.sum), ← hd.deriv]
  refine ⟨fun h ↦ by simpa using h 1 (by norm_num), fun h i hi ↦ ?_⟩
  interval_cases i
  · simp [expProd_zero]
  · simpa using h

/-! ### Growth -/

omit [CompleteSpace 𝔸] in
/-- `‖e^{uX}‖ ≤ e^{|u| ω}` for every real `u`. For `ω = 0` the exponentials of the real multiples of
`X` are contractions, as for a skew-adjoint element of a C*-algebra. -/
def ExpGrowth (X : 𝔸) (ω : ℝ) : Prop :=
  ∀ u : ℝ, ‖exp (u • X)‖ ≤ Real.exp (|u| * ω)

omit [CompleteSpace 𝔸] in
theorem expGrowth_zero_iff {X : 𝔸} : ExpGrowth X 0 ↔ ∀ u : ℝ, ‖exp (u • X)‖ ≤ 1 := by
  simp [ExpGrowth]

omit [CompleteSpace 𝔸] in
theorem ExpGrowth.norm_one_le {X : 𝔸} {ω : ℝ} (h : ExpGrowth X ω) : ‖(1 : 𝔸)‖ ≤ 1 := by
  simpa using h 0

omit [CompleteSpace 𝔸] in
theorem ExpGrowth.smul {X : 𝔸} {ω : ℝ} (h : ExpGrowth X ω) (a : ℝ) :
    ExpGrowth (a • X) (|a| * ω) := fun u ↦ by
  rw [smul_smul, ← mul_assoc, ← abs_mul]
  exact h _

omit [CompleteSpace 𝔸] in
/-- `‖∏_{X ∈ r} e^{tX}‖ ≤ e^{|t| ∑ ω_X}` if `‖e^{uX}‖ ≤ e^{|u| ω_X}` for the factors. -/
theorem norm_expProd_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) {r : List 𝔸} {ws : List ℝ}
    (hr : List.Forall₂ ExpGrowth r ws) (t : ℝ) : ‖expProd r t‖ ≤ Real.exp (|t| * ws.sum) := by
  induction hr with
  | nil => simpa using h1
  | cons hX _ ih =>
    rw [expProd_cons, List.sum_cons, mul_add, add_comm, Real.exp_add]
    exact (norm_mul_le _ _).trans
      (mul_le_mul ih (hX t) (norm_nonneg _) (Real.exp_pos _).le)

/-- `‖e^{tX}‖ ≤ e^{|t| ‖X‖}` in a normed algebra with `‖1‖ ≤ 1`. -/
theorem expGrowth_norm (h1 : ‖(1 : 𝔸)‖ ≤ 1) (X : 𝔸) : ExpGrowth X ‖X‖ := by
  intro t
  have h : ∀ n : ℕ, ‖((n.factorial : ℝ)⁻¹) • (t • X) ^ n‖ ≤
      ((n.factorial : ℝ)⁻¹) • (|t| * ‖X‖) ^ n := fun n ↦ by
    rw [norm_smul, norm_inv, Real.norm_natCast, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases n with - | n
    · simpa using h1
    · refine (norm_pow_le' _ n.succ_pos).trans_eq ?_
      rw [norm_smul, Real.norm_eq_abs]
  have hs := exp_series_hasSum_exp' (𝕂 := ℝ) (|t| * ‖X‖)
  rw [Real.exp_eq_exp_ℝ, ← hs.tsum_eq, ← (exp_series_hasSum_exp' (𝕂 := ℝ) (t • X)).tsum_eq]
  exact tsum_of_norm_bounded hs.summable.hasSum h

/-- **Growth of the exponential of a sum.** If `‖e^{uX}‖ ≤ e^{|u| ω_X}` for every `X ∈ r` and
real `u`, then `‖e^{t ∑ X}‖ ≤ e^{|t| ∑ ω_X}`. In particular the exponentials of the real multiples
of a sum are contractions when those of the summands are. The proof is the Lie product formula
`e^{t ∑ X} = lim_n (∏ e^{tX/n})^n`. -/
theorem expGrowth_sum (h1 : ‖(1 : 𝔸)‖ ≤ 1) {r : List 𝔸} {ws : List ℝ}
    (hr : List.Forall₂ ExpGrowth r ws) : ExpGrowth r.sum ws.sum := by
  intro t
  set H := r.sum with hH
  set L := ws.sum
  set L' := max L ‖H‖
  obtain ⟨C, hC⟩ := ((isOrder_one_iff r H).mpr rfl).bound
  have ht : Tendsto (fun n : ℕ ↦ t / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat t
  have hle : ∀ᶠ n : ℕ in atTop, ‖expProd r (t / n) ^ n - exp (t • H)‖ ≤
      Real.exp (|t| * L') * C * t ^ 2 / n := by
    filter_upwards [ht.eventually hC, eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    set M := Real.exp (|t / n| * L') with hM
    have hS : ‖expProd r (t / n)‖ ≤ M := (norm_expProd_le h1 hr _).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)))
    have hE : ‖exp ((t / n) • H)‖ ≤ M := (expGrowth_norm h1 _ _).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)))
    have hpow : exp ((t / n) • H) ^ n = exp (t • H) := by
      let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
      rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ hn'.ne']
    have hM1 : M ^ (n - 1) ≤ Real.exp (|t| * L') := by
      rw [hM, ← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      rw [abs_div, Nat.abs_cast]
      have hL : 0 ≤ |t| * L' := mul_nonneg (abs_nonneg _) (le_max_of_le_right (norm_nonneg _))
      calc ((n - 1 : ℕ) : ℝ) * (|t| / n * L') ≤ n * (|t| / n * L') := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) ?_
            rw [div_mul_eq_mul_div]
            positivity
        _ = |t| * L' := by field_simp
    rw [← hpow]
    refine (ProductFormula.norm_pow_sub_pow_le hS hE n).trans ?_
    calc (n : ℝ) * M ^ (n - 1) * ‖expProd r (t / n) - exp ((t / n) • H)‖
        ≤ n * Real.exp (|t| * L') * (C * ‖(t / n) ^ (1 + 1)‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM1 hn'.le) hn (norm_nonneg _)
            (mul_nonneg hn'.le (Real.exp_pos _).le)
      _ = _ := by
        rw [one_add_one_eq_two, Real.norm_of_nonneg (sq_nonneg _)]
        field_simp
  have hlim : Tendsto (fun n : ℕ ↦ expProd r (t / n) ^ n) atTop (𝓝 (exp (t • H))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (.of_forall fun n ↦ norm_nonneg _) hle
      (tendsto_const_div_atTop_nhds_zero_nat _)
  refine le_of_tendsto hlim.norm (eventually_gt_atTop 0 |>.mono fun n hn ↦ ?_)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (norm_pow_le' _ hn).trans ((pow_le_pow_left₀ (norm_nonneg _)
    (norm_expProd_le h1 hr _) n).trans_eq ?_)
  rw [← Real.exp_natCast_mul, abs_div, Nat.abs_cast, ← mul_assoc, mul_div_cancel₀ _ hn'.ne']

/-- Growth of the exponential of a sum over a family. For `ω = 0`: the exponentials of the real
multiples of a sum are contractions when those of the summands are. -/
theorem expGrowth_gen {κ : Type*} {A : κ → 𝔸} {ω : κ → ℝ} (hA : ∀ k, ExpGrowth (A k) (ω k))
    (h1 : ‖(1 : 𝔸)‖ ≤ 1) (l : List κ) : ExpGrowth (gen A l) (l.map ω).sum :=
  expGrowth_sum h1 (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    (List.forall₂_same.mpr fun k _ ↦ hA k)))

omit [CompleteSpace 𝔸] in
/-- The growth of the factors of a product formula. -/
theorem expGrowth_exponents {κ : Type*} {A : κ → 𝔸} {ω : κ → ℝ}
    (hA : ∀ k, ExpGrowth (A k) (ω k)) (l : List (ℝ × κ)) :
    List.Forall₂ ExpGrowth (exponents A l) (l.map fun x ↦ |x.1| * ω x.2) := by
  induction l with
  | nil => exact .nil
  | cons x l ih => exact .cons ((hA x.2).smul x.1) ih

/-! ### Raising the order -/

/-- A curve of order `p` satisfies `S(0) = 1`. -/
theorem IsOrder.apply_zero {S : ℝ → 𝔸} {H : 𝔸} {p : ℕ} (hS : AnalyticAt ℝ S 0)
    (h : IsOrder S H p) : S 0 = 1 := by
  obtain ⟨g, -, hg⟩ := (isOrder_iff_exists hS H p).mp h
  simpa using hg 0

private theorem isOrder_succ_of_eq {S g : ℝ → 𝔸} {H : 𝔸} {p : ℕ} (hS : AnalyticAt ℝ S 0)
    (hg : AnalyticAt ℝ g 0) (h0 : g 0 = 0)
    (hSg : ∀ t, S t = exp (t • H) + t ^ (p + 1) • g t) : IsOrder S H (p + 1) := by
  obtain ⟨g', hg', hgg'⟩ := (isBigO_pow_iff_exists hg 1).mp
    ((isBigO_pow_iff_iteratedDeriv (n := 1) hg.contDiffAt).mpr fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      simpa using h0)
  refine (isOrder_iff_exists hS H (p + 1)).mpr ⟨g', hg', fun t ↦ ?_⟩
  rw [hSg, hgg', smul_smul, ← pow_add]

/-- **A symmetric curve has even order**: if `S(t) S(-t) = 1` and `S` has odd order `p`, then `S`
has order `p + 1`. -/
theorem IsOrder.succ_of_symmetric {S : ℝ → 𝔸} {H : 𝔸} {p : ℕ} (hS : AnalyticAt ℝ S 0)
    (hsymm : ∀ t, S t * S (-t) = 1) (hp : Odd p) (h : IsOrder S H p) : IsOrder S H (p + 1) := by
  obtain ⟨g, hg, hSg⟩ := (isOrder_iff_exists hS H p).mp h
  refine isOrder_succ_of_eq hS hg ?_ hSg
  have hneg : ContinuousAt (fun t : ℝ ↦ -t) 0 := continuous_neg.continuousAt
  have hS' : ContinuousAt (fun t ↦ S (-t)) 0 :=
    ContinuousAt.comp (g := S) (by rw [neg_zero]; exact hS.continuousAt) hneg
  have hg' : ContinuousAt (fun t ↦ g (-t)) 0 :=
    ContinuousAt.comp (g := g) (by rw [neg_zero]; exact hg.continuousAt) hneg
  -- the coefficient of `t^{p+1}` in `S(t) S(-t) = 1`
  have hc : ContinuousAt (fun t ↦ g t * S (-t) + exp (t • H) * g (-t)) 0 :=
    (hg.continuousAt.mul hS').add ((continuousAt_exp_smul H).mul hg')
  have hz : ∀ t : ℝ, t ≠ 0 → g t * S (-t) + exp (t • H) * g (-t) = 0 := by
    intro t ht
    have h1 := hsymm t
    have h2 : S (-t) = exp ((-t) • H) + t ^ (p + 1) • g (-t) := by
      rw [hSg (-t), hp.add_one.neg_pow]
    have h3 : S t * S (-t) = 1 + t ^ (p + 1) • (g t * S (-t) + exp (t • H) * g (-t)) := by
      conv_lhs => rw [hSg t, add_mul]
      conv_lhs => enter [1]; rw [h2]
      rw [mul_add, exp_smul_mul_exp_neg_smul, smul_mul_assoc, mul_smul_comm, smul_add]
      abel
    rw [h1, left_eq_add] at h3
    exact (smul_eq_zero.mp h3).resolve_left (pow_ne_zero _ ht)
  have h0 := tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hz t ht).symm))
  simp only [neg_zero, h.apply_zero hS, zero_smul, exp_zero, mul_one, one_mul] at h0
  rw [← two_smul ℝ] at h0
  exact (smul_eq_zero.mp h0).resolve_left two_ne_zero

/-- **Composition of formulas of order `p`.** For a curve `S` of order `p` the product
`∏_i S(u_i t)` is `e^{(∑ u_i) tH} + (∑ u_i^{p+1}) t^{p+1} C + O(t^{p+2})`, where `C` is the
coefficient of `t^{p+1}` in `S(t) - e^{tH}`. Hence it has order `p + 1` if `∑ u_i = 1` and
`∑ u_i^{p+1} = 0`: the principle of Suzuki's recursion (arXiv:1912.08854, `prelim.tex`,
lines 134–141). -/
theorem IsOrder.prod_scaled {S : ℝ → 𝔸} {H : 𝔸} {p : ℕ} (hS : ∀ t, AnalyticAt ℝ S t)
    (h : IsOrder S H p) (us : List ℝ) (h1 : us.sum = 1)
    (h0 : (us.map fun u ↦ u ^ (p + 1)).sum = 0) :
    IsOrder (fun t ↦ (us.map fun u ↦ S (t * u)).prod) H (p + 1) := by
  obtain ⟨g, hg, hSg⟩ := (isOrder_iff_exists (hS 0) H p).mp h
  have hm : ∀ u : ℝ, AnalyticAt ℝ (fun t : ℝ ↦ t * u) 0 := fun u ↦ by fun_prop
  have hSu : ∀ u : ℝ, AnalyticAt ℝ (fun t : ℝ ↦ S (t * u)) 0 := fun u ↦
    AnalyticAt.comp (g := S) (f := fun t : ℝ ↦ t * u) (hS _) (hm u)
  have key : ∀ us : List ℝ, AnalyticAt ℝ (fun t ↦ (us.map fun u ↦ S (t * u)).prod) 0 ∧
      ∃ G : ℝ → 𝔸, AnalyticAt ℝ G 0 ∧ G 0 = (us.map fun u ↦ u ^ (p + 1)).sum • g 0 ∧
        ∀ t, (us.map fun u ↦ S (t * u)).prod =
          exp ((t * us.sum) • H) + t ^ (p + 1) • G t := by
    intro us
    induction us with
    | nil => exact ⟨analyticAt_const, 0, analyticAt_const, by simp, fun t ↦ by simp⟩
    | cons u us ih =>
      obtain ⟨ha, G, hG, hG0, hGt⟩ := ih
      have hgu : AnalyticAt ℝ (fun t : ℝ ↦ g (t * u)) 0 :=
        AnalyticAt.comp (g := g) (f := fun t : ℝ ↦ t * u) (by rwa [zero_mul]) (hm u)
      have he : AnalyticAt ℝ (fun t : ℝ ↦ exp ((t * u) • H)) 0 :=
        AnalyticAt.comp (g := fun t : ℝ ↦ exp (t • H)) (f := fun t : ℝ ↦ t * u)
          (analyticAt_exp_smul H _) (hm u)
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      refine ⟨(hSu u).fun_mul ha, fun t ↦ u ^ (p + 1) • g (t * u) *
        (us.map fun u ↦ S (t * u)).prod + exp ((t * u) • H) * G t,
        ((hgu.fun_const_smul).fun_mul ha).fun_add (he.fun_mul hG), ?_, fun t ↦ ?_⟩
      · have hp1 : (us.map fun u ↦ S (0 * u)).prod = 1 := by
          rw [hGt 0]; simp
        dsimp only
        rw [hp1]
        simp only [zero_mul, zero_smul, exp_zero, mul_one, one_mul, hG0, add_smul]
      · have hadd : exp ((t * u) • H) * exp ((t * us.sum) • H) =
            exp ((t * (u + us.sum)) • H) := by
          let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
          rw [← exp_add_of_commute (((Commute.refl H).smul_left _).smul_right _), ← add_smul,
            mul_add]
        conv_lhs => rw [hSg, add_mul]
        conv_lhs => enter [1]; rw [hGt t]
        rw [mul_add, hadd, mul_pow, mul_smul (t ^ (p + 1)), smul_mul_assoc, mul_smul_comm, smul_add,
          add_assoc, add_comm (t ^ (p + 1) • (u ^ (p + 1) • g (t * u) * _))]
  obtain ⟨ha, G, hG, hG0, hGt⟩ := key us
  refine isOrder_succ_of_eq ha hG (by rw [hG0, h0, zero_smul]) fun t ↦ ?_
  rw [hGt, h1, mul_one]

end Order

/-! ### The orders of the formulas of Lie, Strang and Suzuki -/

section Formulas

variable {𝔸 κ : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A : κ → 𝔸)

/-- `𝒮₁` has order `1`. -/
theorem isOrder_lieList (order : List κ) :
    IsOrder (productFormula A (lieList order)) (gen A order) 1 := by
  refine (isOrder_one_iff _ _).mpr ?_
  simp only [exponents, lieList, List.map_map, Function.comp_def, one_smul, gen]

/-- `𝒮₂` has order `2`. -/
theorem isOrder_strangList (order : List κ) :
    IsOrder (productFormula A (strangList order)) (gen A order) 2 := by
  refine IsOrder.succ_of_symmetric (p := 1) (analyticAt_expProd _ 0)
    (productFormula_mul_neg A (strangList_reverse order)) odd_one
    ((isOrder_one_iff _ _).mpr ?_)
  have h : (exponents A (order.map fun k ↦ (1 / 2, k))).sum = (1 / 2 : ℝ) • gen A order := by
    induction order with
    | nil => simp
    | cons a l ih => rw [List.map_cons, exponents_cons, List.sum_cons, ih, gen_cons, smul_add]
  rw [strangList, exponents_append, List.sum_append, exponents_reverse, List.sum_reverse, h,
    ← add_smul, add_halves, one_smul]

/-- The equation `4u^{2k+3} + (1 - 4u)^{2k+3} = 0` of Suzuki's coefficient. -/
theorem suzukiCoeff_eq (k : ℕ) :
    4 * suzukiCoeff k ^ (2 * k + 3) + (1 - 4 * suzukiCoeff k) ^ (2 * k + 3) = 0 := by
  set c := (4 : ℝ) ^ (1 / (2 * k + 3 : ℝ)) with hc
  have hu : suzukiCoeff k * (4 - c) = 1 := by
    have h := (suzukiCoeff_mem k).1
    refine one_div_mul_cancel fun h0 ↦ ?_
    rw [suzukiCoeff, ← hc, h0] at h
    norm_num at h
  have h1 : 1 - 4 * suzukiCoeff k = -(suzukiCoeff k * c) := by linear_combination -hu
  have hcp : c ^ (2 * k + 3) = 4 := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    push_cast
    rw [one_div_mul_cancel (by positivity), Real.rpow_one]
  have hodd : Odd (2 * k + 3) := ⟨k + 1, by ring⟩
  rw [h1, hodd.neg_pow, mul_pow, hcp]
  ring

/-- **Suzuki's formula `𝒮_{2k}` has order `2k`** (arXiv:1912.08854, `prelim.tex`, lines 134–151):
the formula `suzukiList order k`, which is `𝒮_{2k+2}`, has order `2k + 2`. -/
theorem isOrder_suzukiList (order : List κ) (k : ℕ) :
    IsOrder (productFormula A (suzukiList order k)) (gen A order) (2 * k + 2) := by
  induction k with
  | zero => exact isOrder_strangList A order
  | succ k ih =>
    refine IsOrder.succ_of_symmetric (p := 2 * k + 3) (analyticAt_expProd _ 0)
      (productFormula_mul_neg A (suzukiList_reverse order _)) ⟨k + 1, by ring⟩ ?_
    set u := suzukiCoeff k with hu
    have h := IsOrder.prod_scaled (fun t ↦ analyticAt_expProd _ t) ih [u, u, 1 - 4 * u, u, u]
      (by simp only [List.sum_cons, List.sum_nil]; ring) (by
        have := suzukiCoeff_eq k
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        linear_combination this)
    refine h.congr_left fun t ↦ ?_
    rw [productFormula_suzukiList_succ]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_two,
      mul_assoc]
    rfl

end Formulas

end ProductFormula

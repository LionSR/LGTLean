/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# The asymptotics of `A_N(q)`

Equation `ANq_as` of arXiv:2008.00773: `N^{q N} A_N(q) = e^{N² f(x) + o(N²)}`, `x = q / N`, with
`f(x) = (3/2) x - ½ (1 + x)² log (1 + x) + ½ x² log x` (`LGT.OneLink.weightF`). It is proved here
for `N → ∞`, `q / N → x > 0` (`LGT.OneLink.tendsto_log_coeffA`), from the asymptotics
`Σ_{m < M} log m! = ½ M² log M - ¾ M² + o(M²)` of the Barnes function. The error `O(N)` in the
exponent, which the source states, is not proved.
-/

open Finset Filter Asymptotics

open scoped Nat Topology

namespace LGT.OneLink

/-- `Σ_{m < M} log m!`, the logarithm of the Barnes function `G(M + 1)`. -/
noncomputable def logBarnes (M : ℕ) : ℝ := ∑ m ∈ range M, Real.log (m ! : ℝ)

/-- The leading part `½ u² log u - ¾ u²` of `logBarnes`. -/
noncomputable def barnesLead (u : ℝ) : ℝ := u ^ 2 * Real.log u / 2 - 3 / 4 * u ^ 2

private theorem tendsto_increment : Tendsto (fun m : ℕ ↦
    (Real.log (m ! : ℝ) - (barnesLead ((m + 1 : ℕ) : ℝ) - barnesLead m)) / m) atTop (𝓝 0) := by
  have hc : Tendsto (fun m : ℕ ↦ (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hc
  -- `m log (1 + 1/m) → 1`
  have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) * Real.log (1 + 1 / m)) atTop (𝓝 1) :=
    (Real.tendsto_mul_log_one_add_div_atTop 1).comp hc
  have h2 : Tendsto (fun m : ℕ ↦ Real.log (Stirling.stirlingSeq m)) atTop
      (𝓝 (Real.log √Real.pi)) :=
    ((Real.continuousAt_log (by positivity)).tendsto).comp Stirling.tendsto_stirlingSeq_sqrt_pi
  have h3 : Tendsto (fun m : ℕ ↦ Real.log (1 + 1 / m)) atTop (𝓝 0) := by
    have := h1.mul hinv
    rw [one_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have : (m : ℝ) ≠ 0 := by positivity
    field_simp
  -- the total
  have h4 := (((h1.mul hinv).neg.add ((h1.div_const 2).const_sub (1 / 2))).add
    ((h2.add_const (3 / 4 + Real.log 2 / 2)).mul hinv)).sub ((h3.div_const 2).mul hinv)
  have e : -(1 * 0) + (1 / 2 - 1 / 2) + (Real.log √Real.pi + (3 / 4 + Real.log 2 / 2)) * 0 -
      0 / 2 * 0 = (0 : ℝ) := by ring
  rw [e] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e1 : Real.log ((m + 1 : ℕ) : ℝ) = Real.log m + Real.log (1 + 1 / m) := by
    rw [← Real.log_mul hm'.ne' (by positivity)]
    congr 1; push_cast; field_simp
  have e2 := Stirling.log_stirlingSeq_formula m
  rw [Real.log_div hm'.ne' (Real.exp_ne_zero 1), Real.log_exp,
    Real.log_mul two_ne_zero hm'.ne'] at e2
  have e3 : Real.log (m ! : ℝ) = Real.log (Stirling.stirlingSeq m) +
      1 / 2 * (Real.log 2 + Real.log m) + m * (Real.log m - 1) := by linarith
  rw [e3, barnesLead, barnesLead, e1]
  push_cast
  field_simp
  ring

/-- `Σ_{m < M} log m! = ½ M² log M - ¾ M² + o(M²)`. -/
theorem tendsto_logBarnes :
    Tendsto (fun M : ℕ ↦ (logBarnes M - barnesLead M) / (M : ℝ) ^ 2) atTop (𝓝 0) := by
  let d : ℕ → ℝ := fun m ↦ Real.log (m ! : ℝ) - (barnesLead ((m + 1 : ℕ) : ℝ) - barnesLead m)
  have h1 : d =o[atTop] fun m : ℕ ↦ (m : ℝ) := by
    refine (isLittleO_iff_tendsto' ?_).mpr tendsto_increment
    filter_upwards [eventually_gt_atTop 0] with m hm h
    exact absurd h (by positivity)
  have hsum (M : ℕ) : ∑ m ∈ range M, (m : ℝ) = M * (M - 1) / 2 := by
    induction M with
    | zero => simp
    | succ M ih => rw [sum_range_succ, ih]; push_cast; ring
  have h2 := h1.sum_range (fun m ↦ by positivity) (by
    simp only [hsum]
    refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.atTop_div_const two_pos)
    filter_upwards [eventually_ge_atTop 2] with M hM
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith)
  have h3 : (fun M ↦ ∑ m ∈ range M, (m : ℝ)) =O[atTop] fun M : ℕ ↦ (M : ℝ) ^ 2 := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun M ↦ ?_)
    rw [hsum, one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_le]
    have h4 : (0 : ℝ) ≤ M := by positivity
    have h5 : (0 : ℝ) ≤ M * (M - 1) / 2 := by rw [← hsum]; positivity
    constructor <;> nlinarith
  refine (((h2.trans_isBigO h3).tendsto_div_nhds_zero)).congr fun M ↦ ?_
  congr 1
  have e : ∑ m ∈ range M, (barnesLead ((m + 1 : ℕ) : ℝ) - barnesLead m) = barnesLead M := by
    rw [sum_range_sub fun m : ℕ ↦ barnesLead m]; simp [barnesLead]
  simp only [d, sum_sub_distrib, logBarnes]
  rw [← sum_sub_distrib, e]

/-- `f(x) = (3/2) x - ½ (1 + x)² log (1 + x) + ½ x² log x`, equation `fx_as` of
arXiv:2008.00773. -/
noncomputable def weightF (x : ℝ) : ℝ :=
  3 / 2 * x - (1 + x) ^ 2 * Real.log (1 + x) / 2 + x ^ 2 * Real.log x / 2

theorem log_coeffA (N q : ℕ) :
    Real.log (coeffA N q) = logBarnes N + logBarnes q - logBarnes (q + N) := by
  rw [coeffA_eq, Real.log_prod fun i _ ↦ by positivity]
  have h1 : ∑ i ∈ range N, Real.log ((i ! : ℝ) / (q + i)!) =
      logBarnes N - ∑ i ∈ range N, Real.log ((q + i)! : ℝ) := by
    rw [logBarnes, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ Real.log_div (by positivity) (by positivity)
  have h2 : logBarnes (q + N) = logBarnes q + ∑ i ∈ range N, Real.log ((q + i)! : ℝ) := by
    rw [logBarnes, sum_range_add, logBarnes]
  rw [h1, h2]
  ring

/-- **Equation `ANq_as` of arXiv:2008.00773**, with the error `o(N²)` in the exponent:
`N⁻² log (N^{q N} A_N(q)) → f(x)`. -/
theorem tendsto_log_coeffA {ι : Type*} {l : Filter ι} {N q : ι → ℕ} {x : ℝ} (hx : 0 < x)
    (hN : Tendsto N l atTop) (hq : Tendsto (fun i ↦ (q i : ℝ) / N i) l (𝓝 x)) :
    Tendsto (fun i ↦ (q i * N i * Real.log (N i) + Real.log (coeffA (N i) (q i))) / (N i : ℝ) ^ 2)
      l (𝓝 (weightF x)) := by
  have hNr : Tendsto (fun i ↦ (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hNpos : ∀ᶠ i in l, (0 : ℝ) < N i := hNr.eventually_gt_atTop 0
  have hqpos : ∀ᶠ i in l, (0 : ℝ) < (q i : ℝ) / N i := hq.eventually_const_lt hx
  have hqr : Tendsto (fun i ↦ (q i : ℝ)) l atTop := by
    refine (hq.pos_mul_atTop hx hNr).congr' ?_
    filter_upwards [hNpos] with i hi
    field_simp
  have hqn : Tendsto q l atTop := tendsto_natCast_atTop_iff.mp hqr
  -- the remainders
  have r1 := tendsto_logBarnes.comp hN
  have r2 := (tendsto_logBarnes.comp hqn).mul (hq.pow 2)
  have r3 := (tendsto_logBarnes.comp (hqn.atTop_add_nonneg fun i ↦ Nat.zero_le (N i))).mul
    ((hq.add_const 1).pow 2)
  have hcont : ContinuousAt weightF x := by
    have h1 : x ≠ 0 := hx.ne'
    have h2 : 1 + x ≠ 0 := by positivity
    unfold weightF
    fun_prop (disch := assumption)
  have h := ((hcont.tendsto.comp hq).add (r1.add r2)).sub r3
  rw [zero_mul, zero_mul, add_zero, add_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hNpos, hqpos] with i hi hqi
  have hq0 : (0 : ℝ) < q i := by
    by_contra hneg
    have : (q i : ℝ) / N i ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hi.le
    linarith
  have l1 : Real.log ((q i : ℝ) / N i) = Real.log (q i) - Real.log (N i) :=
    Real.log_div hq0.ne' hi.ne'
  have l2 : Real.log (1 + (q i : ℝ) / N i) = Real.log ((q i : ℝ) + N i) - Real.log (N i) := by
    rw [← Real.log_div (by positivity) hi.ne']; congr 1; field_simp; ring
  simp only [Function.comp_apply, weightF]
  rw [log_coeffA, l1, l2]
  push_cast
  simp only [barnesLead]
  have h3 : (q i : ℝ) + N i ≠ 0 := by positivity
  field_simp
  ring

end LGT.OneLink

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.AverageSign

/-!
# A lower bound on the average sign of the Wilson expansion

Setting: `SU(N)` lattice gauge theory on the torus `(ℤ/L)^d`, with `U_p` the product of the link
variables around the plaquette `p`. In the expansion of the Wilson weight in powers of `tr U_p`
and `tr U_p†`, the occupation numbers `n_p`, `n̄_p` have the weight
`W(n, n̄) = ∫ ∏_p (tr U_p)^{n_p} (tr U_p†)^{n̄_p} dU` (`weight`), with the normalized Haar measure
on the links. The Wilson partition function is `Z = ∫ ∏_p exp(2 t Re tr U_p) dU` with `t = β/(2N)`
(`partition`). It is the sum over the occupations of `∏_q t^{n_q} / n_q! · W(n)`, and
`absolutePartition` is the sum of the absolute values of these terms. Their quotient is the
average sign (`averageSign`).

For `N ≥ 2`, `L ≥ 2` and `t ≥ 0` this file proves that the average sign is at least
`exp(-2 t N P) = exp(-β P)`, with `P` the number of plaquettes.

*Idea of the proof.* The traces `tr U_p` have mean zero, so `e^x ≥ 1 + x`, applied to the whole
exponent, gives `Z ≥ 1`. Since `|W(n)| ≤ N^{∑ n_q}`, the sum of the absolute values is at most
`exp(2 t N P)`.

## Main results

* `LGT.DualWeights.one_le_partition`, `LGT.DualWeights.absolutePartition_le`,
  `LGT.DualWeights.exp_le_averageSign`
-/

open MeasureTheory Finset

noncomputable section

namespace LGT.DualWeights

variable {N d L : ℕ}

/-- The trace has Haar mean zero on `SU(N)`, for `N ≥ 2`. -/
theorem integral_tr_zero (hN : 2 ≤ N) : ∫ U, tr U ∂haar N = 0 := by
  have : Nontrivial (Fin N) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; exact hN)
  change (∫ U, ∑ i, entry U i i ∂haar N) = 0
  rw [integral_finsetSum _ fun i _ ↦ integrable_of_continuous (continuous_entry i i)]
  refine sum_eq_zero fun i _ ↦ ?_
  obtain ⟨j, hj⟩ := exists_ne i
  have h := integral_mul_left_eq_self (μ := haar N)
    (fun U : SU N ↦ entry U i i) (phase hj.symm (-1))
  simp only [entry_phase_mul, ite_true, Circle.coe_neg, Circle.coe_one, neg_one_mul,
    integral_neg] at h
  linear_combination (-(1 / 2 : ℂ)) * h

variable [NeZero L]

omit [NeZero L] in
private theorem continuous_plaquette (p : Plaquette d L) :
    Continuous (fun U : Link d L → SU N ↦ tr (plaquetteVariable U p)) := by
  apply continuous_tr.comp
  unfold plaquetteVariable
  fun_prop

/-- The trace of a plaquette has mean zero, for `N ≥ 2` and `L ≥ 2`. -/
theorem integral_plaquette_zero (hN : 2 ≤ N) (hL : 2 ≤ L) (p : Plaquette d L) :
    ∫ U, tr (plaquetteVariable U p) ∂linkMeasure N _ = 0 := by
  have : Fact (1 < L) := ⟨hL⟩
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
  have hx : x + Pi.single j 1 ≠ x := by
    intro he
    have := congrFun he j
    simp at this
  rw [integral_link (continuous_plaquette _) (x, i)]
  have hz (U : Link d L → SU N) :
      (∫ g, tr (plaquetteVariable (Function.update U (x, i) g)
        (x, ⟨(i, j), hij⟩)) ∂haar N) = 0 := by
    simp only [plaquetteVariable, Function.update_self, Function.update_of_ne
      (show (x + Pi.single i 1, j) ≠ (x, i) by simp [hij.ne']), Function.update_of_ne
      (show (x + Pi.single j 1, i) ≠ (x, i) by simp [hx]), Function.update_of_ne
      (show (x, j) ≠ (x, i) by simp [hij.ne']), mul_assoc]
    rw [integral_mul_right_eq_self, integral_tr_zero hN]
  simp only [hz, integral_zero]

/-- Let `T_q(x)` be continuous on a compact probability space and let `T_{(p, true)}` have mean
zero for every plaquette `p`. Then the integral of `∏_p exp(2 t Re T_{(p, true)})` is at least
`1`, by `e^y ≥ 1 + y`. -/
theorem one_le_boltzmann {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → Oriented d L → ℂ) (hc : ∀ q, Continuous fun x ↦ T x q)
    (hz : ∀ p, ∫ x, T x (p, true) ∂μ = 0) (t : ℝ) :
    1 ≤ ∫ x, boltzmann t ∅ (T x) ∂μ := by
  let A (p : Plaquette d L) (x : X) := t * (2 * (T x (p, true)).re)
  have hi (q : Oriented d L) : Integrable (fun x ↦ T x q) μ :=
    (hc q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi' (p : Plaquette d L) (_ : p ∈ univ) : Integrable (A p) μ :=
    ((hi _).re.const_mul _).const_mul _
  have hm (p : Plaquette d L) : ∫ x, A p x ∂μ = 0 := by
    unfold A
    rw [integral_const_mul, integral_const_mul]
    have h := integral_re (hi (p, true))
    rw [hz] at h
    exact (congrArg (fun a : ℝ ↦ t * (2 * a)) h).trans (by simp)
  refine le_trans (le_of_eq ?_) (integral_mono
    ((integrable_finsetSum _ hi').add (integrable_const (1 : ℝ)))
    (integrable_boltzmann μ T hc t _) ?_)
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_finsetSum _ hi') (integrable_const _), integral_finsetSum _ hi']
    simp [hm]
  intro U
  refine (Real.add_one_le_exp _).trans_eq ?_
  simp [boltzmann, Real.exp_sum, A]

/-- The Wilson partition function of `SU(N)` is at least `1`, for `N ≥ 2` and `L ≥ 2`. -/
theorem one_le_partition (hN : 2 ≤ N) (hL : 2 ≤ L) (t : ℝ) :
    1 ≤ partition N t (∅ : Finset (Plaquette d L)) :=
  one_le_boltzmann (linkMeasure N _)
    (fun U q ↦ tr (plaquetteVariable U q.1)) (fun q ↦ continuous_plaquette q.1)
    (integral_plaquette_zero hN hL) t

/-- The sum of `∏_q t^{n_q} / n_q!` over all occupations is `e^{2t}` to the power of the number of
plaquettes. -/
theorem tsum_taylor (d L : ℕ) [NeZero L] (t : ℝ) :
    (∑' n : Occupations d L, taylor t n) = Real.exp (2 * t) ^ Fintype.card (Plaquette d L) := by
  have h := hasSum_prod_pi (E := Oriented d L)
    (f := fun _ (k : ℕ) ↦ (t : ℂ) ^ k / k.factorial)
    fun _ ↦ NormedSpace.norm_expSeries_div_summable (t : ℂ)
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_tsum, taylor, Complex.ofReal_prod, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_pow]
  rw [h.tsum_eq, Fintype.prod_prod_type]
  simp only [Fintype.card_bool, sq, (NormedSpace.expSeries_div_hasSum_exp (t : ℂ)).tsum_eq,
    ← Complex.exp_eq_exp_ℂ, ← Complex.exp_add, ← two_mul, prod_const, card_univ,
    Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- The sum of the absolute values of the terms of the expansion is at most `e^{2tN}` to the power
of the number of plaquettes, for `t ≥ 0`. -/
theorem absolutePartition_le (N d L : ℕ) [NeZero L] {t : ℝ} (ht : 0 ≤ t) :
    absolutePartition N d L t ≤ Real.exp (2 * t * N) ^ Fintype.card (Plaquette d L) := by
  rw [mul_assoc, ← tsum_taylor]
  refine Summable.tsum_le_tsum ?_ (hasSum_weight N d L t).summable.norm (summable_taylor _)
  intro n
  rw [← splitWeight_empty, splitWeight, ← integral_const_mul]
  refine (norm_integral_le_of_norm_le_const (C := taylor (t * N) n) ?_).trans_eq
    (by rw [probReal_univ, mul_one])
  apply Filter.Eventually.of_forall
  intro W
  simpa only [selectedProduct, kernelProduct, prod_empty, one_mul, traceProduct,
    abs_of_nonneg ht] using
    norm_taylor_mul_le t n (splitTrace ∅ W) (norm_splitTrace_le ∅ W)

/-- **Lower bound on the average sign**: with `β = 2 t N` it is at least `e^{-β}` to the power of
the number of plaquettes, for `N ≥ 2`, `L ≥ 2` and `t ≥ 0`. -/
theorem exp_le_averageSign (hN : 2 ≤ N) (d : ℕ) (hL : 2 ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-(2 * t * N)) ^ Fintype.card (Plaquette d L) ≤ averageSign N d L t := by
  have hp := (partition_pos _ _ _).trans_le (partition_le_absolutePartition N d L t)
  rw [averageSign, le_div_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left (absolutePartition_le N d L ht) (by positivity)).trans ?_
  rw [← mul_pow, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_pow]
  exact one_le_partition hN hL t

end LGT.DualWeights

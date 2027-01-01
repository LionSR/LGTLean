/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochMeasureLimit

/-!
# Recurrence of a finite energy list

A finite trace is a sum of phases that simultaneously return
arbitrarily close to one. If the weighted lists have a limiting
energy measure, the same traces at a fixed time converge to its
characteristic function.
-/

open Filter MeasureTheory Topology

noncomputable section

namespace LGT

/-- Each entry of the list contributes its phase with weight `w`. -/
def finiteBandTrace {m : ℕ} (w : ℝ) (E : Fin m → ℝ) (t : ℝ) : ℂ :=
  w • ∑ j, Complex.exp (t * E j * Complex.I)

/-- The late-time limit superior at fixed volume is the full weight. -/
theorem limsup_norm_finiteBandTrace {m : ℕ} {w : ℝ} (hw : 0 ≤ w) (E : Fin m → ℝ) :
    limsup (fun t ↦ ‖finiteBandTrace w E t‖) atTop = w * m := by
  have hb (t) : ‖finiteBandTrace w E t‖ ≤ w * m := by
    rw [finiteBandTrace, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
    apply mul_le_mul_of_nonneg_left _ hw
    refine (norm_sum_le _ _).trans ?_
    simp only [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    simp
  have hu := isBoundedUnder_of_eventually_le (f := atTop) (Eventually.of_forall hb)
  refine le_antisymm (limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le _
      (Eventually.of_forall fun t ↦ norm_nonneg (finiteBandTrace w E t)))
    (Eventually.of_forall hb)) (le_limsup_of_le hu ?_)
  intro c hc
  obtain ⟨r, hr, h⟩ := exists_tendsto_energy_phases (Set.finite_range E)
  have ht : Tendsto (fun n ↦ finiteBandTrace w E (r n)) atTop (𝓝 (w • (m : ℂ))) := by
    have hh := tendsto_finsetSum Finset.univ fun j _ ↦ h (E j) (Set.mem_range_self j)
    simpa [finiteBandTrace] using hh.const_smul w
  have hv := le_of_tendsto ht.norm ((tendsto_natCast_atTop_atTop.comp hr).eventually hc)
  simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw] using hv

/-- Convergence at every fixed time. -/
theorem IsEnergyMeasureLimit.tendsto_trace {m : ℕ → ℕ} {w : ℕ → ℝ} {E : ∀ i, Fin (m i) → ℝ}
    {ν : Measure ℝ} [IsFiniteMeasure ν] (h : IsEnergyMeasureLimit w E ν) (t : ℝ) :
    Tendsto (fun i ↦ finiteBandTrace (w i) (E i) t) atTop (𝓝 (charFun ν t)) := by
  let f := fun x : ℝ ↦ Complex.exp (t * x * Complex.I)
  have hf : Continuous f := by unfold f; fun_prop
  have hb (x) : ‖f x‖ = 1 := by
    unfold f
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hl (A : ℂ →L[ℝ] ℝ) (ha : ∀ z, |A z| ≤ ‖z‖) :
      Tendsto (fun i ↦ A (finiteBandTrace (w i) (E i) t)) atTop (𝓝 (A (charFun ν t))) := by
    have hc : Continuous (fun x ↦ A (f x)) := A.continuous.comp hf
    have ht := h hc.measurable (C := 1)
      (fun x ↦ (ha (f x)).trans_eq (hb x)) (ae_of_all _ fun _ ↦ hc.continuousAt)
    rw [charFun_apply_real, ← A.integral_comp_comm (integrable_return ν t)]
    simpa only [finiteBandTrace, map_smul, map_sum, smul_eq_mul] using ht
  have hre := hl Complex.reCLM Complex.abs_re_le_norm
  have him := hl Complex.imCLM Complex.abs_im_le_norm
  simpa only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.re_add_im]
    using hre.ofReal.add (him.ofReal.mul_const Complex.I)

/-- If the limiting recurring weight is smaller, the finite
trace and the limiting trace differ by more than any prescribed
amount below the deficit at arbitrarily late times. -/
theorem frequently_lt_norm_sub_charFun {ν : Measure ℝ} [IsFiniteMeasure ν]
    {T : ℝ → ℂ} {a b d : ℝ} (hT : limsup (fun t ↦ ‖T t‖) atTop = a)
    (hν : limsup (fun t ↦ ‖charFun ν t‖) atTop = b) (hd : b + d < a) :
    ∃ᶠ t in atTop, d < ‖T t - charFun ν t‖ := by
  obtain ⟨r, hr, hr'⟩ := exists_between hd
  have hl := frequently_lt_of_lt_limsup
    (isCoboundedUnder_le_of_eventually_le _ (Eventually.of_forall fun t ↦ norm_nonneg (T t)))
    (hr'.trans_eq hT.symm)
  have hu := eventually_lt_of_limsup_lt (show limsup (fun t ↦ ‖charFun ν t‖) atTop < r - d by
    rw [hν]; linarith only [hr])
    (isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun t ↦ norm_charFun_le (μ := ν) t))
  exact (hl.and_eventually hu).mono fun t ht ↦ by
    linarith only [ht.1, ht.2, norm_le_norm_sub_add (T t) (charFun ν t)]

end LGT

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrbitLaw
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Sampling an orbit at discrete times

Let `μ` be a finite measure on `ℝ` that is concentrated on the half-open interval `[a, a + w)`. In
`L²(μ)` every function `e ↦ e^{-ite}`, `t ∈ ℝ`, is a limit of linear combinations of the functions
with the discrete times `t = 2π n / w`, `n ∈ ℤ`. For a vector with the spectral measure `μ` this
means that the orbit under `e^{-itH}` lies in the closed span of its values at these times. The
measure may have atoms.

For the proof, the interval is identified with a circle of length `w`, where the functions with
discrete times are the characters. Their span is dense in the continuous functions and hence in `L²`
of the image of `μ`. An atom at each end of a closed interval would be identified on the circle,
which is why the interval is half-open.

## Main results

* `ManyBody.UnitaryFlow.energyWave_mem_sample_closure`: the statement above.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

noncomputable section

namespace ManyBody.UnitaryFlow

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a w : ℝ}

/-- Let `w > 0` and let `μ` be concentrated on `[a, a + w)`. For every real `t`, the function
`e ↦ e^{-ite}` belongs to the closed linear span in `L²(μ)` of the functions `e ↦ e^{-i(2πn/w)e}`,
`n ∈ ℤ`. -/
theorem energyWave_mem_sample_closure (hw : 0 < w)
    (hμ : ∀ᵐ e ∂μ, e ∈ Ico a (a + w)) (t : ℝ) :
    energyWave μ t ∈ (Submodule.span ℂ
      (range fun i : ℤ ↦ energyWave μ (i * (2 * π / w)))).topologicalClosure := by
  have : Fact (0 < w) := ⟨hw⟩
  let q (e : ℝ) : AddCircle w := e
  let ρ := μ.map q
  have hq : MeasurePreserving q μ ρ := ⟨(AddCircle.continuous_mk' w).measurable, rfl⟩
  let V : Lp ℂ 2 ρ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ q hq
  let F := ContinuousMap.toLp (E := ℂ) 2 ρ ℂ
  let S := Submodule.span ℂ (range fun i : ℤ ↦ energyWave μ (i * (2 * π / w)))
  let R := (Submodule.span ℂ (range (@AddCircle.fourier w))).map F.toLinearMap
  have hd : R.topologicalClosure = ⊤ :=
    (ContinuousMap.toLp_denseRange ℂ ρ ℂ (by simp : (2 : ℝ≥0∞) ≠ ∞))
      |>.topologicalClosure_map_submodule
      AddCircle.span_fourier_closure_eq_top
  have hV (z : Lp ℂ 2 ρ) : V z =ᵐ[μ] z ∘ q := Lp.coeFn_compMeasurePreserving z hq
  have hm : R ≤ S.topologicalClosure.comap V.toLinearMap := by
    refine Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    change V (F (AddCircle.fourier i)) ∈ S.topologicalClosure
    apply S.le_topologicalClosure
    refine Submodule.subset_span ⟨-i, ?_⟩
    apply Lp.ext
    refine (coe_energyWave _ _).trans (EventuallyEq.symm ?_)
    apply (hV _).trans
    apply (hq.quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp ρ (AddCircle.fourier i))).trans
    refine ae_of_all _ fun e ↦ ?_
    change AddCircle.fourier i (e : AddCircle w) = _
    rw [AddCircle.fourier_coe_apply, energyPhase]
    push_cast
    congr 1
    ring
  have hc : R.topologicalClosure ≤ S.topologicalClosure.comap V.toLinearMap :=
    R.topologicalClosure_minimal hm (S.isClosed_topologicalClosure.preimage V.continuous)
  rw [hd] at hc
  let f := AddCircle.liftIco w a (energyPhase t)
  have hf : MemLp f 2 ρ := by
    refine MemLp.of_bound ?_ 1 (ae_of_all _ fun z ↦ ?_)
    · change AEStronglyMeasurable
        (fun z ↦ energyPhase t (AddCircle.measurableEquivIco w a z).val) ρ
      have hm := (AddCircle.measurableEquivIco w a).measurable
      unfold energyPhase
      exact (by fun_prop : Measurable _).aestronglyMeasurable
    · simp [f, AddCircle.liftIco]
  have he : V (hf.toLp f) = energyWave μ t := by
    apply Lp.ext
    refine ((hV _).trans (hq.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)).trans
      (EventuallyEq.trans ?_ (coe_energyWave μ t).symm)
    filter_upwards [hμ] with e he
    exact AddCircle.liftIco_coe_apply he
  rw [← he]
  exact hc (Submodule.mem_top (x := hf.toLp f))

end ManyBody.UnitaryFlow

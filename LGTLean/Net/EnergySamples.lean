/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrbitLaw
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Sampling an arbitrary spectral measure in a half-open interval

The sampled exponentials span the cyclic space even when the measure
has atoms. Push the energy law onto the circle, approximate there in
the square norm of the resulting measure, and pull the approximation
back. The half-open convention prevents identification of two atoms.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

noncomputable section

namespace ManyBody.UnitaryFlow

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a w : ℝ}

/-- The time samples at spacing `2π / w` span every time translate when
the energy lies almost surely in one half-open interval of length `w`. -/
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

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MomentumShift
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Haar measure of the momentum torus in angular coordinates

The Haar probability measure of the torus `(ℝ/ℤ)^D` (`ManyBody.momentumMeasure D`) has as its image
under the coordinates `k = 2π t` (`LGT.physicalMomentum`) the Lebesgue measure on the cube
`[0, 2π]^D` divided by the volume `(2π)^D`. Integrals over momenta can therefore be written as
`(2π)^{-D} ∫_{[0, 2π]^D} dk`.

## Main results

* `LGT.map_physicalMomentum`: the image measure.
-/

open Filter ManyBody MeasureTheory Set UnitAddTorus

noncomputable section

namespace LGT

private theorem map_unit_coordinate :
    Measure.map (fun t : UnitAddCircle ↦ (AddCircle.equivIco 1 0 t).val)
      AddCircle.haarAddCircle = volume.restrict (Icc 0 1) := by
  have hm : Measurable (fun t : UnitAddCircle ↦ (AddCircle.equivIco 1 0 t).val) :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable
  have hp := AddCircle.measurePreserving_mk 1 0
  have he : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp
  rw [← he, ← hp.map_eq, Measure.map_map hm hp.measurable,
    Measure.restrict_congr_set (Ioc_ae_eq_Icc.trans Ico_ae_eq_Icc.symm)]
  refine (Measure.map_congr (g := id) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
    exact AddCircle.equivIco_coe_of_mem hy
  rw [Measure.map_id, Measure.restrict_congr_set Ico_ae_eq_Icc, zero_add]

/-- The image of the Haar probability measure on `(ℝ/ℤ)^D` under `t ↦ 2π t ∈ [0, 2π)^D` is
`(2π)^{-D}` times the Lebesgue measure on the cube `[0, 2π]^D`. -/
theorem map_physicalMomentum (D : ℕ) :
    (momentumMeasure D).map physicalMomentum =
      ENNReal.ofReal ((2 * Real.pi) ^ D)⁻¹ •
        volume.restrict (Icc (0 : Fin D → ℝ) (fun _ ↦ 2 * Real.pi)) := by
  let f (t : UnitAddTorus (Fin D)) (j : Fin D) := (AddCircle.equivIco 1 0 (t j)).val
  have hf : MeasurePreserving f (momentumMeasure D) (volume.restrict (Icc 0 (fun _ ↦ 1))) := by
    have h : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    rw [volume_pi, ← pi_univ_Icc, Measure.restrict_pi_pi]
    exact measurePreserving_pi _ _ (fun _ ↦
      ⟨measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable,
        map_unit_coordinate⟩)
  let r := 2 * Real.pi
  have hr : 0 < r := by unfold r; positivity
  let g (x : Fin D → ℝ) := r • x
  have hg : Measurable g := by unfold g; fun_prop
  have he : g ⁻¹' (Icc 0 (fun _ ↦ r)) = Icc 0 (fun _ ↦ 1) := by
    ext x
    change (0 ≤ r • x ∧ r • x ≤ fun _ ↦ r) ↔ _
    simp only [Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
      mul_nonneg_iff_of_pos_left hr, mul_le_iff_le_one_right hr]
  change Measure.map (g ∘ f) _ = _
  rw [← Measure.map_map hg hf.measurable, hf.map_eq, ← he, ← Measure.restrict_map hg
    measurableSet_Icc]
  unfold g
  rw [Measure.map_addHaar_smul _ hr.ne', Module.finrank_pi, Fintype.card_fin,
    abs_of_pos (by positivity), Measure.restrict_smul]

end LGT

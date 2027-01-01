/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ReturnAmplitude
import LGTLean.Reduction.BlochAtoms

/-!
# Return to the origin in an analytic Bloch band

We sum the return amplitudes over all internal coordinates of
one cell, using Lebesgue measure on the momentum cube. In this
Bloch description each momentum contributes the phases of all
its energies, repeated according to multiplicity.
The frequencies that survive are the flat energies, with their
minimum multiplicities. A crossing may change the index of a
flat energy in the ordered list.
-/

open Filter MeasureTheory Polynomial Set Topology
open scoped ENNReal

noncomputable section

namespace LGT

variable {D n : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

instance (F : (Fin D → ℝ) → ℝ) : IsFiniteMeasure (blochLevelMeasure F) := by
  have : IsFiniteMeasure
      (volume.restrict (Icc (0 : Fin D → ℝ) (fun _ ↦ 2 * Real.pi))) :=
    isFiniteMeasure_restrict.2 isCompact_Icc.measure_lt_top.ne
  exact Measure.isFiniteMeasure_map _ F

instance (E : (Fin D → ℝ) → Fin n → ℝ) : IsFiniteMeasure (blochEnergyMeasure E) := by
  unfold blochEnergyMeasure
  infer_instance

variable {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}
  {M : (Fin D → ℂ) → Matrix Q Q ℂ}

/-- For any finite energy distribution absolutely continuous with
respect to the Bloch density of states the only possible persistent
frequencies are flat energies. Their total mass is the recurring
amplitude. -/
theorem IsOrderedBlochSpectrum.limsup_norm_charFun
    (h : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) E)
    (hM : ∀ i j, DifferentiableOn ℂ (fun k ↦ M k i j) (momentumStrip (1 / 16)))
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≪ blochEnergyMeasure E) :
    limsup (fun t ↦ ‖charFun μ t‖) atTop =
      μ.real (flatEnergies (fun k : Fin D → ℝ ↦ M fun i ↦ k i)) :=
  limsup_norm_charFun_of_finite h.finite_flatEnergies
    ((hμ.restrict _).trans (h.blochEnergyMeasure_absolutelyContinuous hM))

/-- The characteristic function of the density of states is obtained
by integrating the phases of all the levels, counting multiplicity. -/
theorem IsOrderedBlochSpectrum.charFun_blochEnergyMeasure
    {A : (Fin D → ℝ) → Matrix Q Q ℂ} (h : IsOrderedBlochSpectrum A E) (t : ℝ) :
    charFun (blochEnergyMeasure E) t =
      ∑ i, ∫ k in Icc (0 : Fin D → ℝ) (fun _ ↦ 2 * Real.pi),
        Complex.exp (t * E k i * Complex.I) := by
  rw [charFun_apply_real, blochEnergyMeasure,
    integral_finsetSum_measure (fun _ _ ↦ integrable_return _ t)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact integral_map ((continuous_apply i).comp h.continuous).aemeasurable
    (integrable_return (blochLevelMeasure (fun k ↦ E k i)) t).aestronglyMeasurable

/-- At time `t` the surviving part is the sum of phases of the
flat energies, each weighted by the smallest algebraic multiplicity
in any fibre and the volume of the momentum cube. -/
theorem IsOrderedBlochSpectrum.tendsto_charFun_sub_flat
    (h : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) E)
    (hM : ∀ i j, DifferentiableOn ℂ (fun k ↦ M k i j) (momentumStrip (1 / 16))) :
    Tendsto (fun t : ℝ ↦ charFun (blochEnergyMeasure E) t -
      ∑ z ∈ h.finite_flatEnergies.toFinset,
        ((sInf (range (fun q : Fin D → ℝ ↦ rootMultiplicity (z : ℂ)
          (M fun i ↦ q i).charpoly)) : ℕ) * (2 * Real.pi) ^ D : ℝ) •
            Complex.exp (t * z * Complex.I)) atTop (𝓝 0) := by
  refine (tendsto_charFun_sub_restrict h.finite_flatEnergies.measurableSet
    (h.blochEnergyMeasure_absolutelyContinuous hM)).congr fun t ↦ ?_
  rw [charFun_restrict_finite h.finite_flatEnergies]
  simp only [Measure.real, h.blochEnergyMeasure_singleton hM, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi)]

/-- Decay holds precisely when no real energy belongs to every fibre. -/
theorem IsOrderedBlochSpectrum.tendsto_charFun_iff
    (h : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) E)
    (hM : ∀ i j, DifferentiableOn ℂ (fun k ↦ M k i j) (momentumStrip (1 / 16))) :
    Tendsto (charFun (blochEnergyMeasure E)) atTop (𝓝 0) ↔
      flatEnergies (fun k : Fin D → ℝ ↦ M fun i ↦ k i) = ∅ := by
  rw [tendsto_charFun_zero_iff_of_finite h.finite_flatEnergies
    (h.blochEnergyMeasure_absolutelyContinuous hM)]
  constructor
  · intro h₀
    exact Set.eq_empty_iff_forall_notMem.2 fun z hz ↦
      ((h.blochEnergyMeasure_singleton_pos_iff hM z).2 hz).not_ge
        ((measure_mono (singleton_subset_iff.mpr hz)).trans h₀.le)
  · intro h₀
    rw [h₀, measure_empty]

/-- The number of flat levels, counting the common multiplicity of
each energy. At a crossing a fixed ordered index need not stay flat. -/
def IsOrderedBlochSpectrum.flatCount {A : (Fin D → ℝ) → Matrix Q Q ℂ}
    (h : IsOrderedBlochSpectrum A E) : ℕ :=
  ∑ z ∈ h.finite_flatEnergies.toFinset,
    sInf (range (fun q ↦ rootMultiplicity (z : ℂ) (A q).charpoly))

/-- If one level rises between two momenta then at least one degree
of freedom is missing from the common flat multiplicities. -/
theorem IsOrderedBlochSpectrum.flatCount_lt_of_lt
    {A : (Fin D → ℝ) → Matrix Q Q ℂ} (h : IsOrderedBlochSpectrum A E)
    {k k' : Fin D → ℝ} {i : Fin (Fintype.card Q)} (hi : E k i < E k' i) :
    h.flatCount < Fintype.card Q := by
  classical
  obtain ⟨z, hz, hz'⟩ := (Set.Icc_infinite hi).exists_notMem_finite h.finite_flatEnergies
  have hc : Continuous (fun p ↦ E p i) := (continuous_apply i).comp h.continuous
  obtain ⟨p, hp⟩ := intermediate_value_univ k k' hc hz
  let S := h.finite_flatEnergies.toFinset
  have hp' : E p i ∉ S := by simpa [S, hp] using hz'
  calc
    h.flatCount ≤ ∑ z ∈ S, rootMultiplicity (z : ℂ) (A p).charpoly :=
      Finset.sum_le_sum fun z _ ↦ Nat.sInf_le (mem_range_self p)
    _ = ∑ j, if E p j ∈ S then 1 else 0 := by
      simp_rw [h.rootMultiplicity_eq_sum]
      rw [Finset.sum_comm]
      simp
    _ < ∑ _j : Fin (Fintype.card Q), 1 :=
      Finset.sum_lt_sum (fun j _ ↦ by split <;> simp)
        ⟨i, Finset.mem_univ _, by simp [hp']⟩
    _ = Fintype.card Q := by simp

/-- The limit superior of the Bloch return in units of one momentum
cube is the integer number of flat levels. -/
theorem IsOrderedBlochSpectrum.limsup_norm_bloch_return
    (h : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) E)
    (hM : ∀ i j, DifferentiableOn ℂ (fun k ↦ M k i j) (momentumStrip (1 / 16))) :
    limsup (fun t ↦ ‖charFun (blochEnergyMeasure E) t‖) atTop =
      h.flatCount * (2 * Real.pi) ^ D := by
  have h₀ := charFun_restrict_finite (μ := blochEnergyMeasure E) h.finite_flatEnergies 0
  rw [charFun_zero, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter] at h₀
  rw [h.limsup_norm_charFun hM Measure.AbsolutelyContinuous.rfl]
  apply Complex.ofReal_injective
  rw [h₀]
  simp [Measure.real, h.blochEnergyMeasure_singleton hM, ENNReal.toReal_ofReal
    Real.pi_pos.le, flatCount, Finset.sum_mul]

/-- The initial amplitude includes a full momentum cube for each level. -/
theorem IsOrderedBlochSpectrum.blochEnergyMeasure_real_univ
    {A : (Fin D → ℝ) → Matrix Q Q ℂ} (h : IsOrderedBlochSpectrum A E) :
    (blochEnergyMeasure E).real univ = Fintype.card Q * (2 * Real.pi) ^ D := by
  have ht := h.charFun_blochEnergyMeasure 0
  rw [charFun_zero] at ht
  apply Complex.ofReal_injective
  rw [ht]
  simp [Measure.real, Real.volume_Icc_pi, ENNReal.toReal_ofReal Real.pi_pos.le]

end LGT

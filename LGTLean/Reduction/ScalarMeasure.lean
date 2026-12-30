/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ScalarBand
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The distribution of energy in a wave packet

For a scalar band, push the momentum distribution `|Ux|² dt` forward by the
dispersion relation. The measure is finite, with all moments given by the
corresponding matrix elements of powers of the Hamiltonian. If the uniform
distribution of energies is absolutely continuous, so is this measure for
every packet. In particular the band has no normalizable eigenvectors.
-/

open Filter ManyBody Matrix MeasureTheory UnitAddTorus
open scoped InnerProductSpace ENNReal

noncomputable section

/-- The generator has no eigenvalues in the open window of radius `γ` around `e`. -/
def ManyBody.UnitaryFlow.NoEigenvaluesInWindow {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (H : UnitaryFlow K) (e γ : ℝ) : Prop :=
  ∀ (x : K) (z : ℂ), ‖z - (e : ℂ)‖ < γ → (x, z • x) ∈ H.generator.graph → x = 0

namespace LGT.OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] [Unique Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {F : UnitAddTorus (Fin D) → Matrix Q Q ℂ}
  (R : OneParticleBand H M s e δ γ c C F)

/-- Probability law of an energy measurement in a normalized packet,
written as a pushforward. For general packets the total mass is `‖x‖²`. -/
def energyMeasure (x : R.space) : Measure ℝ :=
  Measure.map (fun t ↦ (F t default default).re)
    ((momentumMeasure D).withDensity (fun t ↦ ENNReal.ofReal (‖R.scalarFourier x t‖ ^ 2)))

instance (x : R.space) : IsFiniteMeasure (R.energyMeasure x) := by
  have h : MemLp (fun t ↦ R.scalarFourier x t) ((2 : ℕ) : ℝ≥0∞) (momentumMeasure D) := by
    push_cast
    exact Lp.memLp _
  have h' := (h.integrable_norm_pow (by decide)).hasFiniteIntegral
  have : IsFiniteMeasure ((momentumMeasure D).withDensity
      (fun t ↦ ENNReal.ofReal (‖R.scalarFourier x t‖ ^ 2))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simpa [HasFiniteIntegral, ofReal_norm, Real.eNorm_eq_ofReal, sq_nonneg] using h'
  exact Measure.isFiniteMeasure_map _ _

include R in
theorem aemeasurable_scalar :
    AEMeasurable (fun t ↦ (F t default default).re) (momentumMeasure D) := by
  have h : AEMeasurable (fun t ↦ R.matrix t default default) (momentumMeasure D) :=
    (R.representation.measurable _ _).add aemeasurable_const
  refine (Complex.continuous_re.measurable.comp_aemeasurable h).congr ?_
  filter_upwards [R.matrix_eq] with t ht using by simp [ht]

include R in
theorem scalar_real :
    ∀ᵐ t ∂momentumMeasure D, ((F t default default).re : ℂ) = F t default default := by
  filter_upwards [R.matrix_eq, R.hermitian] with t ht hr
  rw [← ht]
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp (hr.apply _ _)).symm

theorem scalar_energy_pow (x : R.space) (n : ℕ) : ∀ᵐ t ∂momentumMeasure D,
    R.scalarFourier ((R.energy ^ n) x) t =
      ((F t default default).re : ℂ) ^ n * R.scalarFourier x t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    filter_upwards [ih, R.scalar_real, R.scalar_energy ((R.energy ^ n) x)] with t ht hr ha
    rw [ha, ht, pow_succ', mul_assoc, hr]

/-- A matrix element of any measurable function of the energy in a packet.
The hypothesis states its action in momentum space. -/
theorem integral_energyMeasure {x y : R.space} {φ : ℝ → ℂ} (hφ : Measurable φ)
    (hy : ∀ᵐ t ∂momentumMeasure D, R.scalarFourier y t =
      φ (F t default default).re * R.scalarFourier x t) :
    ∫ u : ℝ, φ u ∂R.energyMeasure x = ⟪x, y⟫_ℂ := by
  have hd : Measurable (fun t ↦ ENNReal.ofReal (‖R.scalarFourier x t‖ ^ 2)) :=
    ((Lp.stronglyMeasurable _).measurable.norm.pow_const _).ennreal_ofReal
  rw [energyMeasure, integral_map (R.aemeasurable_scalar.mono_ac
    (withDensity_absolutelyContinuous _ _)) hφ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd (Eventually.of_forall fun _ ↦
      ENNReal.ofReal_lt_top), ← R.scalarFourier.inner_map_map, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hy] with t ht
  rw [ht, ENNReal.toReal_ofReal (sq_nonneg _), ← smul_eq_mul, inner_smul_right,
    inner_self_eq_norm_sq_to_K, Complex.real_smul, mul_comm, Complex.ofReal_pow]
  rfl

/-- All moments of the energy distribution agree with the Hamiltonian. -/
theorem energyMeasure_moment (x : R.space) (n : ℕ) :
    ∫ u : ℝ, (u : ℂ) ^ n ∂R.energyMeasure x = ⟪x, (R.energy ^ n) x⟫_ℂ :=
  R.integral_energyMeasure (φ := fun u ↦ (u : ℂ) ^ n) (by fun_prop) (R.scalar_energy_pow x n)

theorem energyMeasure_univ (x : R.space) :
    R.energyMeasure x Set.univ = ENNReal.ofReal (‖x‖ ^ 2) := by
  have h := R.energyMeasure_moment x 0
  simp only [pow_zero, integral_const, Complex.real_smul, mul_one, one_apply_eq_self,
    inner_self_eq_norm_sq_to_K, Measure.real] at h
  have h' : (R.energyMeasure x Set.univ).toReal = ‖x‖ ^ 2 := by
    exact_mod_cast (show (((R.energyMeasure x Set.univ).toReal : ℝ) : ℂ) = (‖x‖ : ℂ) ^ 2 from h)
  rw [← h', ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- When the energy distribution at uniform momentum is absolutely continuous,
the same holds for every normalizable wave packet. -/
theorem energyMeasure_absolutelyContinuous
    (hf : QuasiMeasurePreserving (fun t ↦ (F t default default).re) (momentumMeasure D) volume)
    (x : R.space) : R.energyMeasure x ≪ volume :=
  (hf.mono_left (withDensity_absolutelyContinuous _ _)).absolutelyContinuous

/-- No energy eigenstate in an absolutely continuous scalar band. -/
theorem eq_zero_of_scalar_eigenvalue
    (hf : QuasiMeasurePreserving (fun t ↦ (F t default default).re) (momentumMeasure D) volume)
    {x : R.space} {z : ℂ} (hx : R.energy x = z • x) : x = 0 := by
  have hn : ∀ᵐ u : ℝ ∂volume, u ≠ z.re := by
    simp only [ae_iff, not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
  apply R.scalarFourier.injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [R.scalar_energy x, hf.ae hn, Lp.coeFn_smul z (R.scalarFourier x),
    Lp.coeFn_zero ℂ 2 (momentumMeasure D)] with t ht hne hz h0
  rw [hx, map_smul, hz, Pi.smul_apply, smul_eq_mul] at ht
  rw [h0, Pi.zero_apply]
  exact (mul_eq_mul_right_iff.mp ht).resolve_left fun h ↦ hne (congrArg Complex.re h.symm)

include R in
/-- **No hidden eigenstate in the sector.** The eigenvector may be any vector
in the physical sector. The isolation of the band puts it in the domain of
the scalar Fourier transform. -/
theorem eq_zero_of_eigenvalue_in_window [CompleteSpace K]
    (hf : QuasiMeasurePreserving (fun t ↦ (F t default default).re) (momentumMeasure D) volume)
    {x : K} (hx : x ∈ M) {z : ℂ} (hz : ‖z - (e : ℂ)‖ < γ)
    (he : (x, z • x) ∈ H.generator.graph) : x = 0 := by
  have h : ℂ ∙ x ≤ R.space := by
    refine R.maximal (norm_nonneg _) hz ((Submodule.span_singleton_le_iff_mem _ _).2 hx) ?_
    intro y hy
    refine ⟨z • y, Submodule.smul_mem _ _ hy, ?_, ?_⟩
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [smul_comm z a]
      exact H.generator.graph.smul_mem a he
    · rw [← sub_smul, norm_smul]
  let u : R.space := ⟨x, h (Submodule.mem_span_singleton_self x)⟩
  have hu : R.energy u = z • u := Subtype.ext (H.generator.mem_graph_snd_inj (R.graph u) he rfl)
  exact congrArg Subtype.val (R.eq_zero_of_scalar_eigenvalue hf hu)

include R in
/-- The same exclusion for eigenvectors of the generator restricted to the sector. -/
theorem noEigenvaluesInWindow [CompleteSpace K]
    (hf : QuasiMeasurePreserving (fun t ↦ (F t default default).re) (momentumMeasure D) volume)
    (hM : H.Preserves M) : (H.restrict hM).NoEigenvaluesInWindow e γ := by
  intro x z hz he
  have h := (UnitaryFlow.mem_generator_graph_restrict hM (x := x) (y := z • x)).mp he
  exact Subtype.ext (R.eq_zero_of_eigenvalue_in_window hf x.property hz h)

end LGT.OneParticleBand

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PacketRealization
import LGTLean.Net.GroundFlow

/-!
# Flat energies and normalizable states

An energy is present at every momentum if and only if it is the
energy of a normalizable eigenstate in the band. The implication from
a flat level to a state uses the realization theorem for packet laws
with the Dirac measure as target. This statement concerns an analytic
dispersion matrix and allows degeneracies.
-/

open Filter ManyBody Matrix MeasureTheory UnitAddTorus
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LGT.OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {A : (Fin D → ℝ) → Matrix Q Q ℂ}
  (R : OneParticleBand H M s e δ γ c C (A ∘ physicalMomentum))
  {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ} [CompleteSpace K]

/-- Characterization of the energy law by the original time evolution. -/
theorem packetMeasure_eq_iff (hE : IsOrderedBlochSpectrum A E) (x : R.space)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    R.packetMeasure E x = ν ↔ ∀ u, ⟪(x : K), H u x⟫_ℂ = charFun ν (-u) := by
  have := R.isFiniteMeasure_packetMeasure hE x
  constructor
  · rintro rfl u
    exact (R.charFun_packetMeasure hE x u).symm
  intro h
  apply Measure.ext_of_charFun
  funext u
  simpa only [neg_neg] using (R.charFun_packetMeasure hE x (-u)).trans (h (-u))

/-- A probability measure is realized by a single state of the band
exactly when it is absolutely continuous with respect to the density of states. -/
theorem exists_survival_iff (hE : IsOrderedBlochSpectrum A E)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (∃ x : R.space, ‖x‖ = 1 ∧ ∀ u, ⟪(x : K), H u x⟫_ℂ = charFun ν (-u)) ↔
      ν ≪ blochEnergyMeasure E := by
  simp_rw [← R.packetMeasure_eq_iff hE]
  exact R.exists_unit_packet_iff hE ν

private theorem dirac_iff_eigenstate (H : UnitaryFlow K) {x : K} (hx : ‖x‖ = 1) (z : ℝ) :
    (∀ u, ⟪x, H u x⟫_ℂ = charFun (Measure.dirac z) (-u)) ↔
      (x, (z : ℂ) • x) ∈ H.generator.graph := by
  have h (u : ℝ) : charFun (Measure.dirac z) (-u) =
      (Complex.exp ((z * u : ℝ) * Complex.I))⁻¹ := by
    rw [charFun_apply_real, integral_dirac, ← Complex.exp_neg]
    congr 1
    push_cast
    ring
  have he (u) : ⟪x, H u x⟫_ℂ = charFun (Measure.dirac z) (-u) ↔
      ⟪x, H.rotate z u x⟫_ℂ = 1 := by
    rw [h, UnitaryFlow.rotate_apply, inner_smul_right]
    rw [← one_div, eq_div_iff (Complex.exp_ne_zero _), mul_comm]
  simp_rw [he]
  constructor
  · intro hs
    have hz : (x, 0) ∈ (H.rotate z).generator.graph := by
      apply UnitaryFlow.mem_generator_graph_zero_iff.mpr
      intro u
      symm
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      rw [norm_sub_sq (𝕜 := ℂ), hs, LinearIsometry.norm_map, hx]
      norm_num
    simpa using UnitaryFlow.mem_generator_graph_of_rotate z hz
  intro hz u
  have ht := UnitaryFlow.mem_generator_graph_rotate z hz
  rw [sub_self, UnitaryFlow.mem_generator_graph_zero_iff] at ht
  rw [ht, inner_self_eq_norm_sq_to_K, hx]
  simp

/-- The probability law of a unit vector is concentrated at one energy
if and only if it is an eigenvector of the ambient generator. -/
theorem packetMeasure_eq_dirac_iff (hE : IsOrderedBlochSpectrum A E)
    {x : R.space} (hx : ‖x‖ = 1) (z : ℝ) :
    R.packetMeasure E x = Measure.dirac z ↔ ((x : K), (z : ℂ) • (x : K)) ∈ H.generator.graph :=
  (R.packetMeasure_eq_iff hE x _).trans (dirac_iff_eigenstate H hx z)

theorem exists_band_eigenstate_iff (hE : IsOrderedBlochSpectrum A E) (z : ℝ) :
    (∃ x : R.space, ‖x‖ = 1 ∧ ((x : K), (z : ℂ) • (x : K)) ∈ H.generator.graph) ↔
      0 < blochEnergyMeasure E {z} := by
  have he : (∃ x : R.space, ‖x‖ = 1 ∧ ((x : K), (z : ℂ) • (x : K)) ∈ H.generator.graph) ↔
      Measure.dirac z ≪ blochEnergyMeasure E := by
    rw [← R.exists_unit_packet_iff hE]
    exact exists_congr fun x ↦ and_congr_right fun hx ↦ (R.packetMeasure_eq_dirac_iff hE hx z).symm
  rw [he]
  constructor
  · intro h
    exact pos_of_ne_zero fun hz ↦ by simpa using h hz
  intro h s hs
  have hn : z ∉ s := fun hz ↦
    h.not_ge ((measure_mono (Set.singleton_subset_iff.mpr hz)).trans hs.le)
  simp [Measure.dirac_apply, hn]

variable {B : (Fin D → ℂ) → Matrix Q Q ℂ}
  (S : OneParticleBand H M s e δ γ c C
    ((fun k : Fin D → ℝ ↦ B fun j ↦ k j) ∘ physicalMomentum))
  (hE : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ B fun j ↦ k j) E)
  (hB : ∀ i j, DifferentiableOn ℂ (fun k ↦ B k i j) (momentumStrip (1 / 16)))

include hB hE in
/-- The point spectrum in an analytic band consists exactly of the flat energies. -/
theorem exists_band_eigenstate_iff_flat (z : ℝ) :
    (∃ x : S.space, ‖x‖ = 1 ∧ ((x : K), (z : ℂ) • (x : K)) ∈ H.generator.graph) ↔
      z ∈ flatEnergies (fun k : Fin D → ℝ ↦ B fun j ↦ k j) :=
  (S.exists_band_eigenstate_iff hE z).trans (hE.blochEnergyMeasure_singleton_pos_iff hB z)

include S hB hE in
/-- Within the separation radius the same criterion tests eigenstates
of the entire sector, without assuming membership in the band. -/
theorem exists_sector_eigenstate_iff_flat (hM : H.Preserves M) (z : ℝ)
    (hz : |z - e| < γ) :
    (∃ x : M, ‖x‖ = 1 ∧ (x, (z : ℂ) • x) ∈ (H.restrict hM).generator.graph) ↔
      z ∈ flatEnergies (fun k : Fin D → ℝ ↦ B fun j ↦ k j) := by
  rw [← S.exists_band_eigenstate_iff_flat hE hB z]
  constructor
  · rintro ⟨x, hx, he⟩
    let J := LinearMap.prod (LinearMap.id : K →ₗ[ℂ] K) ((z : ℂ) • LinearMap.id)
    let W := M ⊓ H.generator.graph.comap J
    have hw : W ≤ S.space := by
      refine S.maximal (abs_nonneg _) hz inf_le_left fun y hy ↦
        ⟨_, W.smul_mem (z : ℂ) hy, hy.2, ?_⟩
      rw [← sub_smul, norm_smul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have he' := (UnitaryFlow.mem_generator_graph_restrict hM).mp he
    exact ⟨⟨x, hw ⟨x.property, he'⟩⟩, hx, he'⟩
  rintro ⟨x, hx, he⟩
  exact ⟨⟨x, S.frame.isolated.le x.property⟩, hx,
    (UnitaryFlow.mem_generator_graph_restrict hM).mpr he⟩

end LGT.OneParticleBand

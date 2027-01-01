/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProbeDensity
import LGTLean.Reduction.PacketRealization
import LGTLean.Net.TimeCorrelation

/-!
# A single local trajectory detects the spectral type of the band

Suppose a vector has the same two-time correlation as each local probe
in one cell. The probes may have different projections on the band.
There is nevertheless a single contraction from the given trajectory
onto a packet trajectory with the mean projected law. This law has
exactly the same null sets as the density of states of the whole band.
-/

open Filter ManyBody Matrix MeasureTheory Set Topology UnitAddTorus
open scoped InnerProductSpace ENNReal lp

noncomputable section

namespace LGT.OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {A : (Fin D → ℝ) → Matrix Q Q ℂ}
  (R : OneParticleBand H M s e δ γ c C (A ∘ physicalMomentum))
  {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ} [Nonempty Q]

open ManyBody.UnitaryFlow

/-- The arithmetic mean of the cell's projected spectral measures. -/
def meanProbeMeasure (E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ) : Measure ℝ :=
  ENNReal.ofReal ((Fintype.card Q : ℝ)⁻¹) •
    ∑ q, R.packetMeasure E (R.probePacket (0, q))

omit [Nonempty Q] in
theorem isFiniteMeasure_meanProbeMeasure (hE : IsOrderedBlochSpectrum A E) :
    IsFiniteMeasure (R.meanProbeMeasure E) := by
  constructor
  rw [meanProbeMeasure, smul_apply, smul_eq_mul, sum_apply]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr
    (ENNReal.sum_ne_top.mpr fun q _ ↦ ?_))
  have := R.isFiniteMeasure_packetMeasure hE (R.probePacket (0, q))
  exact measure_ne_top _ _

theorem meanProbeMeasure_real (U : Set ℝ) :
    Fintype.card Q * (R.meanProbeMeasure E).real U =
      (∑ q, R.packetMeasure E (R.probePacket (0, q))).real U := by
  have hn : (Fintype.card Q : ℝ) ≠ 0 := by positivity
  rw [Measure.real_def, meanProbeMeasure, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), mul_inv_cancel_left₀ hn, Measure.real_def]

/-- The mean projected law is of maximal spectral type in the band. -/
theorem meanProbeMeasure_null_iff (hE : IsOrderedBlochSpectrum A E) (U : Set ℝ) :
    R.meanProbeMeasure E U = 0 ↔ blochEnergyMeasure E U = 0 := by
  rw [R.blochEnergyMeasure_null_iff_probePacket hE, meanProbeMeasure, smul_apply, smul_eq_mul,
    mul_eq_zero, sum_apply, Finset.sum_eq_zero_iff]
  simp [show 0 < (Fintype.card Q : ℝ) by positivity]

theorem charFun_meanProbeMeasure (hE : IsOrderedBlochSpectrum A E) (t : ℝ) :
    (Fintype.card Q : ℂ) * charFun (R.meanProbeMeasure E) t =
      ∑ q, charFun (R.packetMeasure E (R.probePacket (0, q))) t := by
  simp only [charFun_apply_real, meanProbeMeasure]
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), ← Complex.coe_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast, smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]
  exact integral_finsetSum_measure fun q _ ↦ by
    have := R.isFiniteMeasure_packetMeasure hE (R.probePacket (0, q))
    exact Integrable.of_bound (by fun_prop) 1 (by simp [Complex.norm_exp])

variable [CompleteSpace K]

/-- Every local trajectory with the common Gram matrix maps contractively
onto the orbit of a vector whose energy law has maximal spectral type.
In particular the packet and map are fixed for the entire real line. -/
theorem exists_meanProbe_contraction (hE : IsOrderedBlochSpectrum A E) {x : K}
    (hx : ∀ q t r, H.timeCorrelation t r (s (0, q)) (s (0, q)) =
      H.timeCorrelation t r x x) :
    ∃ (y : R.space) (P : K →L[ℂ] K), R.packetMeasure E y = R.meanProbeMeasure E ∧
      ‖P‖ ≤ 1 ∧ ∀ t, P (H t x) = H t y := by
  have := R.isFiniteMeasure_meanProbeMeasure hE
  obtain ⟨y, hy⟩ := (R.exists_packetMeasure_iff hE (R.meanProbeMeasure E)).mpr
    (fun U hU ↦ (R.meanProbeMeasure_null_iff hE U).mpr hU)
  obtain ⟨P, hp, hP⟩ := R.exists_probeProjection
  have hc (t r) : (Fintype.card Q : ℂ) * ⟪H t y, H r y⟫_ℂ =
      ∑ q, ⟪P (H t (s (0, q))), P (H r (s (0, q)))⟫_ℂ := by
    simp only [hP, H.inner_apply_left, ← H.map_add]
    rw [← R.charFun_packetMeasure hE y, hy, R.charFun_meanProbeMeasure hE]
    exact Finset.sum_congr rfl fun q _ ↦ R.charFun_packetMeasure hE (R.probePacket (0, q)) _
  obtain ⟨W, hW, hw⟩ := exists_contraction_of_mean_inner (u := fun t ↦ H t x)
    (v := fun q t ↦ H t (s (0, q))) (w := fun t ↦ H t y) hp hx hc
  exact ⟨y, W, hy, hW, hw⟩

/-- The full rate bounds the width of the mean projected law, with no
division by the number of local labels. -/
theorem meanProbe_width_le_orbitRate (hE : IsOrderedBlochSpectrum A E) {x : K}
    (hx : ∀ q t r, H.timeCorrelation t r (s (0, q)) (s (0, q)) =
      H.timeCorrelation t r x x) {ε : ℝ} (hε : 0 < ε) :
    energyWidth (R.meanProbeMeasure E) (ε ^ 2) / (2 * Real.pi) ≤ H.orbitRate x ε := by
  obtain ⟨y, P, hy, hp, hP⟩ := R.exists_meanProbe_contraction hE hx
  have he := tendsto_nhds_unique (H.tendsto_orbitRate (y : K) hε)
    (R.tendsto_orbitDimension hE y hε)
  rw [← hy, ← he]
  exact orbitRate_le_of_contraction hε P hp hP

include R in
/-- A lower density bound on one energy level gives an estimate for
every positive tolerance. The cell size occurs only in the error term. -/
theorem probe_rate_of_common_inner (hE : IsOrderedBlochSpectrum A E) {x : K}
    (hx : ∀ q t r, H.timeCorrelation t r (s (0, q)) (s (0, q)) =
      H.timeCorrelation t r x x) {i : Fin (Fintype.card Q)}
    {I : Set ℝ} (hf : volume I ≠ ∞) {a b ε : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hε : 0 < ε)
    (h : ENNReal.ofReal a • volume.restrict I ≤
      ENNReal.ofReal b • blochLevelMeasure (fun k ↦ E k i)) :
    let α := c * ((2 * Real.pi) ^ D)⁻¹ * a
    α * volume.real I ≤ b * Fintype.card Q * ε ^ 2 + α * (2 * Real.pi * H.orbitRate x ε) := by
  intro α
  have hc := R.frame.lower_pos
  have hα : 0 < α := by unfold α; positivity
  have := R.isFiniteMeasure_meanProbeMeasure hE
  have ht := density_le_loss_add_width (μ := R.meanProbeMeasure E) hf hα
    (by positivity : 0 ≤ b * Fintype.card Q) (by positivity : 0 < ε ^ 2) fun U hU ↦ by
      rw [mul_assoc b, R.meanProbeMeasure_real]
      exact R.density_le_sum_probePacket hE ha.le hb h U hU
  have he := (div_le_iff₀ (by positivity)).mp (R.meanProbe_width_le_orbitRate hE hx hε)
  rw [mul_comm (H.orbitRate _ _)] at he
  exact ht.trans (add_le_add_right (mul_le_mul_of_nonneg_left he hα.le) _)

/-- Every part of the mean law can be selected by a contraction on the
given orbit, in its canonical spectral representation. -/
theorem exists_contraction_of_le_meanProbeMeasure (hE : IsOrderedBlochSpectrum A E) {x : K}
    (hx : ∀ q t r, H.timeCorrelation t r (s (0, q)) (s (0, q)) =
      H.timeCorrelation t r x x) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν ≤ R.meanProbeMeasure E) :
    ∃ P : K →L[ℂ] Lp ℂ 2 ν, ‖P‖ ≤ 1 ∧ ∀ t, P (H t x) = energyWave ν t := by
  obtain ⟨y, P, hy, hp, hP⟩ := R.exists_meanProbe_contraction hE hx
  have := R.isFiniteMeasure_meanProbeMeasure hE
  have hg (s t : ℝ) : ⟪H s y, H t y⟫_ℂ = charFun (R.meanProbeMeasure E) (s - t) := by
    rw [H.inner_apply_left, ← H.map_add, ← R.charFun_packetMeasure hE y, hy]
    congr 1
    ring
  obtain ⟨Q, hq, hQ⟩ := exists_orbit_contraction (u := fun t ↦ H t y)
    hν hg (inner_energyWave ν)
  exact ⟨Q.comp P, (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hq).trans hp),
    fun t ↦ by rw [ContinuousLinearMap.comp_apply, hP, hQ]⟩

end LGT.OneParticleBand

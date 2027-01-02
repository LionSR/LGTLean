/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CombinedWidth
import LGTLean.Reduction.ProbeOrbit
import LGTLean.Reduction.ProbeMeasure

/-!
# A lower bound on the growth of the orbit of a local vector

Let `H t = e^{-ith}` be a unitary group on a Hilbert space `K`, and
`R : LGT.OneParticleBand H M s e δ γ c C F` an isolated spectral subspace `R.space` of `h` in the
sector `M ⊆ K` (`LGTLean/Reduction/OneParticleBand.lean`). The unitary `R.fourier` maps `R.space`
onto `L²(𝕋^D; ℂ^Q)`, where `h` is multiplication by a Hermitian matrix `R.matrix t`, similar to
`F t` for almost every `t`. A packet is a vector of `R.space`. Here `F = A ∘ physicalMomentum`, with
`t ∈ 𝕋^D` read as a momentum in `[0, 2π)^D`, and `IsOrderedBlochSpectrum A E` says that the
continuous functions `E k 0 ≥ E k 1 ≥ …` list the eigenvalues of `A k` with their multiplicities.

`H.orbitRate x ε` is the infimum over `T > 0` of `1/T` times the least dimension of a fixed subspace
that contains `H t x`, `0 ≤ t ≤ T`, up to the error `ε`. Let `c` be the lower Riesz constant of the
projections of the vectors `s (n, q)` onto the band, and let `N = |Q|`. Suppose that one level
`E · i` has an energy distribution of density at least `a / b` on a set `I` of finite length at
least `2w`, and that `b N ε² ≤ c (2π)^{-D} a w`. Then there is one `q`, for all errors `0 < ε' ≤ ε`,
with

        H.orbitRate (s (0, q)) ε' ≥ w / (2π N).

The bound holds for the vector `s (0, q)` itself and not only for its projection onto the band.

## Main results

* `LGT.OneParticleBand.exists_probe_rate_of_density`.
-/

open Filter ManyBody Matrix MeasureTheory Set Topology UnitAddTorus
open scoped InnerProductSpace ENNReal lp

noncomputable section

namespace LGT.OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {A : (Fin D → ℝ) → Matrix Q Q ℂ}
  (R : OneParticleBand H M s e δ γ c C (A ∘ physicalMomentum))
  {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}

open ManyBody.UnitaryFlow

/-- If `a · volume ≤ b · (distribution of the level i)` on `I`, the energy distributions of the
projections of the vectors `s (0, q)` satisfy `c (2π)^{-D} a · |U ∩ I| ≤ b ∑_q μ_q(U)` for every
measurable `U`. -/
theorem density_le_sum_probePacket (hE : IsOrderedBlochSpectrum A E)
    {i : Fin (Fintype.card Q)} {I : Set ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ENNReal.ofReal a • volume.restrict I ≤
      ENNReal.ofReal b • blochLevelMeasure (fun k ↦ E k i)) (U : Set ℝ) (hu : MeasurableSet U) :
    (c * ((2 * Real.pi) ^ D)⁻¹ * a) * volume.real (U ∩ I) ≤
      b * (∑ q, R.packetMeasure E (R.probePacket (0, q))).real U := by
  let L := blochLevelMeasure (fun k ↦ E k i)
  have he : a * volume.real (U ∩ I) ≤ b * L.real U := by
    have hu' := h U
    rw [smul_apply, smul_apply, Measure.restrict_apply hu, smul_eq_mul, smul_eq_mul] at hu'
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)) hu'
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,
      ENNReal.toReal_ofReal hb] at h'
  have hl : L.real U ≤ (blochEnergyMeasure E).real U := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    rw [blochEnergyMeasure, sum_apply]
    exact Finset.single_le_sum (f := fun j ↦ blochLevelMeasure (fun k ↦ E k j) U)
      (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  have hm := (R.sum_probePacket_measure_bounds hE).1 U
  rw [R.sum_cellPacket_measure hE, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at hm
  have hf : (∑ q, R.packetMeasure E (R.probePacket (0, q))) U ≠ ∞ := by
    rw [sum_apply]
    refine ENNReal.sum_ne_top.mpr fun q _ ↦ ?_
    have := R.isFiniteMeasure_packetMeasure hE (R.probePacket (0, q))
    exact measure_ne_top _ _
  have ht := ENNReal.toReal_mono hf hm
  have hc := R.frame.lower_pos
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_ofReal (by positivity)] at ht
  apply le_trans _ (mul_le_mul_of_nonneg_left ht hb)
  calc
    _ = c * ((2 * Real.pi) ^ D)⁻¹ * (a * volume.real (U ∩ I)) := by ring
    _ ≤ c * ((2 * Real.pi) ^ D)⁻¹ * (b * (blochEnergyMeasure E).real U) :=
      mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hl hb)) (by positivity)
    _ = _ := by unfold Measure.real; ring

include R in
/-- If the distribution of one level has density at least `a / b` on a set of finite length at least
`2w`, and `b |Q| ε² ≤ c (2π)^{-D} a w`, then some vector `s (0, q)` satisfies
`w ≤ |Q| · 2π · H.orbitRate (s (0, q)) δ` for every `0 < δ ≤ ε`. The index `q` does not depend on
`δ`. -/
theorem exists_probe_rate_of_density [CompleteSpace K] [Nonempty Q]
    (hE : IsOrderedBlochSpectrum A E) {i : Fin (Fintype.card Q)}
    {I : Set ℝ} (hf : volume I ≠ ∞) {w a b ε : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hε : 0 < ε) (hw : 2 * w ≤ volume.real I)
    (h : ENNReal.ofReal a • volume.restrict I ≤
      ENNReal.ofReal b • blochLevelMeasure (fun k ↦ E k i))
    (he : b * (Fintype.card Q * ε ^ 2) ≤ (c * ((2 * Real.pi) ^ D)⁻¹ * a) * w) :
    ∃ q, ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      w ≤ Fintype.card Q * (2 * Real.pi) * H.orbitRate (s (0, q)) δ := by
  let μ (q : Q) := R.packetMeasure E (R.probePacket (0, q))
  have : ∀ q, IsFiniteMeasure (μ q) := fun _ ↦ R.isFiniteMeasure_packetMeasure hE _
  have hc := R.frame.lower_pos
  obtain ⟨q, hq⟩ := exists_energyWidth_lower_of_density μ hf
    (by positivity) hb (by positivity : 0 < ε ^ 2) hw
    (R.density_le_sum_probePacket hE ha.le hb h) he
  refine ⟨q, fun δ hδ hδε ↦ ?_⟩
  have hr := (R.probe_width_le_orbitRate hE (0, q) hε).trans
    (H.orbitRate_antitone _ hδ hδε)
  rw [mul_assoc, mul_comm (2 * Real.pi)]
  exact hq.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp hr)
    (Nat.cast_nonneg _))

end LGT.OneParticleBand

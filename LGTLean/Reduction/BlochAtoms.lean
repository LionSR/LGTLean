/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AnalyticMultiplicity
import LGTLean.Reduction.BlochContinuousPart

/-!
# The atoms of the density of states of a Bloch matrix

Let `A k`, `k ∈ ℝ^D`, be a family of matrices with the eigenvalues `E k 0 ≥ E k 1 ≥ …`, continuous
in `k` and listed with multiplicity (`IsOrderedBlochSpectrum A E`). Its density of states, without
normalization, is the measure `blochEnergyMeasure E`, the sum over the levels of the images of the
Lebesgue measure on `[0, 2π]^D`. If `A` is the restriction of a family `M` holomorphic in the strip
`momentumStrip (1/16)`, this file proves

    blochEnergyMeasure E {z} = (2π)^D · min_k (multiplicity of z as an eigenvalue of A k),

so the atoms are the flat energies, the numbers that are eigenvalues at every real momentum. Outside
the flat energies the measure is absolutely continuous. The multiplicity of `z` takes its least
value at almost every `k`, because the derivatives of the characteristic polynomial at `z` are
analytic in `k`.

## Main definitions

* `LGT.blochEnergyMeasure`.

## Main results

* `LGT.IsOrderedBlochSpectrum.blochEnergyMeasure_singleton`.
* `LGT.IsOrderedBlochSpectrum.blochEnergyMeasure_singleton_pos_iff`.
* `LGT.IsOrderedBlochSpectrum.blochEnergyMeasure_absolutelyContinuous`.
-/

open Filter MeasureTheory Polynomial Set
open scoped ENNReal

noncomputable section

namespace LGT

variable {D : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The density of states of the levels `E k i`, without normalization: the sum over `i` of the
images of the Lebesgue measure on `[0, 2π]^D` under `k ↦ E k i`. For measurable levels its total
mass is `n (2π)^D`. -/
def blochEnergyMeasure {n : ℕ} (E : (Fin D → ℝ) → Fin n → ℝ) : Measure ℝ :=
  ∑ i, blochLevelMeasure (fun k ↦ E k i)

variable {A : (Fin D → ℝ) → Matrix Q Q ℂ}
  {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}

/-- The multiplicity of `z` as a root of the characteristic polynomial of `A k` is the number of the
levels with `E k i = z`. -/
theorem IsOrderedBlochSpectrum.rootMultiplicity_eq_sum (h : IsOrderedBlochSpectrum A E)
    (k : Fin D → ℝ) (z : ℝ) :
    rootMultiplicity (z : ℂ) (A k).charpoly = ∑ i, if E k i = z then 1 else 0 := by
  classical
  rw [← count_roots, h.roots, Multiset.count_map]
  change ({i | (z : ℂ) = E k i} : Finset _).card = _
  rw [Finset.card_filter]
  simp only [Complex.ofReal_inj, eq_comm (a := z)]

/-- The multiplicity of a fixed number `z` is a measurable function of the momentum. -/
theorem IsOrderedBlochSpectrum.measurable_rootMultiplicity (h : IsOrderedBlochSpectrum A E)
    (z : ℝ) : Measurable (fun k ↦ rootMultiplicity (z : ℂ) (A k).charpoly) := by
  simp_rw [h.rootMultiplicity_eq_sum]
  exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite
    (measurableSet_eq_fun ((continuous_apply i).comp h.continuous).measurable measurable_const)
    measurable_const measurable_const

/-- The mass of `{z}` is the integral over `[0, 2π]^D` of the multiplicity of `z` as an eigenvalue.
-/
theorem IsOrderedBlochSpectrum.blochEnergyMeasure_singleton_eq_integral
    (h : IsOrderedBlochSpectrum A E) (z : ℝ) :
    blochEnergyMeasure E {z} =
      ∫⁻ k in Icc (0 : Fin D → ℝ) (fun _ ↦ 2 * Real.pi),
        (rootMultiplicity (z : ℂ) (A k).charpoly : ℝ≥0∞) := by
  let S := fun i ↦ (fun k ↦ E k i) ⁻¹' ({z} : Set ℝ)
  have hs (i) : MeasurableSet (S i) :=
    ((continuous_apply i).comp h.continuous).measurable (measurableSet_singleton _)
  have he (k) : (rootMultiplicity (z : ℂ) (A k).charpoly : ℝ≥0∞) =
      ∑ i, (S i).indicator (1 : (Fin D → ℝ) → ℝ≥0∞) k := by
    simp [h.rootMultiplicity_eq_sum, S, Set.indicator]
  simp_rw [he]
  rw [blochEnergyMeasure, sum_apply, lintegral_finsetSum _
    (fun i _ ↦ measurable_one.indicator (hs i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_indicator_one (hs i)]
  exact Measure.map_apply ((continuous_apply i).comp h.continuous).measurable
    (measurableSet_singleton _)

variable {M : (Fin D → ℂ) → Matrix Q Q ℂ}

/-- For a holomorphic family and a fixed `z`, the multiplicity of `z` takes its least value over all
real momenta at almost every momentum. The exceptional null set may depend on `z`. -/
theorem IsOrderedBlochSpectrum.ae_rootMultiplicity
    (h : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) E)
    (hM : ∀ i j, DifferentiableOn ℂ (fun k ↦ M k i j) (momentumStrip (1 / 16)))
    (z : ℝ) :
    ∀ᵐ k : Fin D → ℝ ∂volume, rootMultiplicity (z : ℂ) (M fun i ↦ k i).charpoly =
      sInf (range (fun q : Fin D → ℝ ↦ rootMultiplicity (z : ℂ) (M fun i ↦ q i).charpoly)) :=
  ae_rootMultiplicity_eq_sInf (P := fun q : Fin D → ℝ ↦ (M fun i ↦ q i).charpoly)
    (analyticAt_bloch_charpoly hM) (fun _ ↦ Matrix.charpoly_monic _ |>.ne_zero) z
    (h.measurable_rootMultiplicity z)

/-- **The mass of an atom.** For a holomorphic family the mass of `{z}` is `(2π)^D` times the least
multiplicity of `z` as an eigenvalue over the real momenta. -/
theorem IsOrderedBlochSpectrum.blochEnergyMeasure_singleton
    (h : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) E)
    (hM : ∀ i j, DifferentiableOn ℂ (fun k ↦ M k i j) (momentumStrip (1 / 16)))
    (z : ℝ) :
    blochEnergyMeasure E {z} =
      ↑(sInf (range (fun q : Fin D → ℝ ↦ rootMultiplicity (z : ℂ)
        (M fun i ↦ q i).charpoly)) : ℕ) * ENNReal.ofReal (2 * Real.pi) ^ D := by
  rw [h.blochEnergyMeasure_singleton_eq_integral]
  refine (lintegral_congr_ae (ae_restrict_of_ae ((h.ae_rootMultiplicity hM z).mono
    fun k hk ↦ congrArg Nat.cast hk))).trans ?_
  rw [setLIntegral_const]
  simp [Real.volume_Icc_pi]

/-- For a holomorphic family the density of states has an atom at `z` if and only if `z` is an
eigenvalue at every real momentum. -/
theorem IsOrderedBlochSpectrum.blochEnergyMeasure_singleton_pos_iff
    (h : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) E)
    (hM : ∀ i j, DifferentiableOn ℂ (fun k ↦ M k i j) (momentumStrip (1 / 16)))
    (z : ℝ) :
    0 < blochEnergyMeasure E {z} ↔ z ∈ flatEnergies (fun k : Fin D → ℝ ↦ M fun i ↦ k i) := by
  let m := fun q : Fin D → ℝ ↦ rootMultiplicity (z : ℂ) (M fun i ↦ q i).charpoly
  have he (q : Fin D → ℝ) : 0 < m q ↔ (z : ℂ) ∈ spectrum ℂ (M fun i ↦ q i) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero
  rw [h.blochEnergyMeasure_singleton hM]
  obtain ⟨q, hq⟩ := Nat.sInf_mem (range_nonempty m)
  constructor
  · intro hpos k
    apply (he k).1
    refine lt_of_lt_of_le ?_ (Nat.sInf_le (mem_range_self (f := m) k))
    by_contra! hle
    have hz : sInf (range m) = 0 := Nat.eq_zero_of_le_zero hle
    change 0 < (↑(sInf (range m)) : ℝ≥0∞) * _ at hpos
    simp [hz] at hpos
  · intro hz
    have hr : 0 < sInf (range m) := hq ▸ (he q).2 (hz q)
    exact ENNReal.mul_pos (Nat.cast_pos.2 hr).ne' (by positivity)

/-- For a holomorphic family the density of states is absolutely continuous with respect to the
Lebesgue measure outside the flat energies. -/
theorem IsOrderedBlochSpectrum.blochEnergyMeasure_absolutelyContinuous
    (h : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) E)
    (hM : ∀ i j, DifferentiableOn ℂ (fun k ↦ M k i j) (momentumStrip (1 / 16))) :
    (blochEnergyMeasure E).restrict
      (flatEnergies (fun k : Fin D → ℝ ↦ M fun j ↦ k j))ᶜ ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h₀ ↦ ?_
  rw [Measure.restrict_apply hs, blochEnergyMeasure, sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi := h.absolutelyContinuous_compl_flat hM i h₀
  rwa [Measure.restrict_apply hs] at hi

end LGT

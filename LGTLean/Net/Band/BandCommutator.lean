/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Band.FlatBand
import QICLean.ManyBody.Hamiltonian.LowEnergyCommutator

/-!
# Locality of observables compressed to a narrow band

For a low band of width `δ` and an energy `Δ` from its lower edge to the
rest of the spectrum, one pays `4 T δ` in the commutator estimate for
an exactly degenerate ground space. The time `T` can be chosen below
the time for a signal to cross the distance between the supports.

The input for an exact ground space is Hastings, arXiv:cond-mat/0508554,
Appendix B, (B2), in the form of `ManyBody.norm_groundCompression_commutator_le`.
The argument for a finite band uses the norm estimate of `IsGappedVacua.exists_flat`.
These results can move to QICLean with `IsGappedVacua`.
-/

open Matrix ManyBody GaussianFilter MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.IsGappedVacua

variable {n J : Type*} [Fintype n] [DecidableEq n]
  {H K : Matrix n n ℂ} {v : J → EuclideanSpace ℂ n} {E δ Δ : ℝ}

/-- The perturbation of a Heisenberg observable grows at most linearly in time. -/
theorem norm_heisenberg_sub_le (hH : H.IsHermitian) (hK : K.IsHermitian)
    (A : Matrix n n ℂ) (t : ℝ) :
    ‖heisenbergEvolution K t A - heisenbergEvolution H t A‖ ≤ 2 * ‖A‖ * ‖K - H‖ * |t| :=
  norm_heisenbergEvolution_sub_le_of_commutator_bound hH A t _ fun s _ ↦ by
    simpa only [norm_heisenbergEvolution hK] using
      norm_commutator_le (K - H) (heisenbergEvolution K s A)

/-- A finite time interval suffices for a commutator estimate on the Gaussian average. -/
theorem norm_filter_commutator_le (hK : K.IsHermitian) {T ε : ℝ} (hT : 0 < T)
    (hΔ : 0 < Δ) (hε : 0 ≤ ε) {A B : Matrix n n ℂ}
    (hprop : ∀ t : ℝ, |t| ≤ T →
      ‖heisenbergEvolution K t A * B - B * heisenbergEvolution K t A‖ ≤ ε) :
    ‖gaussianFilteredTerm (T * Δ) Δ K A * B - B * gaussianFilteredTerm (T * Δ) Δ K A‖ ≤
      ε + 2 * ‖B‖ * ‖A‖ * Real.exp (-(T * Δ) / 2) := by
  let μ := gaussianReal 0 (T * Δ / Δ ^ 2).toNNReal
  let U (t : ℝ) := heisenbergEvolution K t A
  have hint : Integrable U μ := integrable_intertwinerIntegrand _ hK hK A
  have heq : gaussianFilteredTerm (T * Δ) Δ K A * B - B * gaussianFilteredTerm (T * Δ) Δ K A =
      ∫ t, (U t * B - B * U t) ∂μ := by
    rw [integral_sub (hint.mul_const B) (hint.const_mul B),
      integral_mul_const_of_integrable hint, integral_const_mul_of_integrable hint]
    rfl
  have hglob (t : ℝ) : ‖U t * B - B * U t‖ ≤ 2 * ‖B‖ * ‖A‖ := by
    simpa only [U, norm_heisenbergEvolution hK] using norm_commutator_le (U t) B
  have hsplit : Integrable (fun t ↦ U t * B - B * U t) μ :=
    (hint.mul_const B).sub (hint.const_mul B)
  rw [heq, ← integral_add_compl (s := Set.Icc (-T) T) measurableSet_Icc hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_setIntegral_le_of_norm_le_const (C := ε) (measure_lt_top _ _)
      fun t ht ↦ hprop t (abs_le.mpr ht)).trans (mul_le_of_le_one_right hε measureReal_le_one)
  · refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun t _ ↦ hglob t).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hr : -(T * Δ) ^ 2 / (2 * (T * Δ)) = -(T * Δ) / 2 := by field_simp
    simpa only [hr] using measure_compl_Icc_le_div_sq (ΔE := Δ) (mul_pos hT hΔ).le hT.le

/-- **Commutators in an isolated band.** The propagation hypothesis concerns
the original Hamiltonian. No bound on the number of states in the band or
on the dimension of the ambient Hilbert space enters the conclusion. -/
theorem norm_band_commutator_le [Nonempty J] (h : IsGappedVacua H v E δ Δ)
    (hδ : 0 ≤ δ) (hsep : δ < Δ) {T ε : ℝ} (hT : 0 < T) (hε : 0 ≤ ε)
    {A B : Matrix n n ℂ} (hprop : ∀ t : ℝ, |t| ≤ T →
      ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤ ε) :
    let P := (Submodule.span ℂ (Set.range v)).starProjection
    let C (X : Matrix n n ℂ) := P * toEuclideanCLM (n := n) (𝕜 := ℂ) X * P
    ‖C A * C B - C B * C A‖ ≤ ε + 4 * ‖A‖ * ‖B‖ * (T * δ + Real.exp (-(T * Δ) / 2)) := by
  obtain ⟨K, hK, hgap, hP, hnorm, _⟩ := h.exists_flat hδ hsep
  have hΔ := hδ.trans_lt hsep
  have hp (t : ℝ) (ht : |t| ≤ T) :
      ‖heisenbergEvolution K t A * B - B * heisenbergEvolution K t A‖ ≤
        ε + 4 * ‖A‖ * ‖B‖ * (T * δ) := by
    have hc := norm_commutator_le (heisenbergEvolution K t A - heisenbergEvolution H t A) B
    let X := heisenbergEvolution K t A
    let Y := heisenbergEvolution H t A
    have he : X * B - B * X = Y * B - B * Y + ((X - Y) * B - B * (X - Y)) := by
      noncomm_ring
    change ‖X * B - B * X‖ ≤ _
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add (hprop t ht) (hc.trans ?_))
    calc
      _ ≤ 2 * ‖B‖ * (2 * ‖A‖ * ‖K - H‖ * |t|) :=
        mul_le_mul_of_nonneg_left (norm_heisenberg_sub_le h.isHermitian hK _ _) (by positivity)
      _ ≤ 2 * ‖B‖ * (2 * ‖A‖ * δ * T) := by gcongr
      _ = _ := by ring
  have h₁ := norm_filter_commutator_le hK hT hΔ (by positivity) hp
  have h₂ := norm_groundCompression_commutator_le (mul_pos hT hΔ).le hΔ hK hgap A B
  simp only [groundCompression, hP] at h₂
  dsimp only
  refine h₂.trans ((add_le_add_left h₁ _).trans_eq ?_)
  ring

end LGT.IsGappedVacua

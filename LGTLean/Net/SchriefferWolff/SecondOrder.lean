/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.GeneralGapInverse
import LGTLean.Net.SchriefferWolff.Perturbation

/-!
# The second-order Schrieffer–Wolff Hamiltonian, with error bounds

The second order of `LGTLean.Net.SchriefferWolff.Perturbation` stated without the inverse of
`[H₀, ·]`: for any block-off-diagonal `S₁` with `[H₀, S₁] = V_od`,

`H_eff ≈ p₀ H₀ + p₀ V p₀ + (1 / 2) p₀ [S₁, V_od] p₀`,

with error at most `(125 / 8) ‖V‖³ / Δ²` for `5 ‖V‖ ≤ Δ` when one part of the spectrum lies in a
ball and the other outside the concentric ball of radius larger by `Δ`, and at most
`(125 π² / 32) ‖V‖³ / Δ²` for `5 π ‖V‖ ≤ 2 Δ` for two parts in general position at distance `Δ`.

The file states no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, `Heff` and `H1`, lines 981 and 1003, where no error bound is given.

## Main results

* `ManyBody.SchriefferWolff.norm_effective_sub_le_of_isBallSeparated`
* `ManyBody.SchriefferWolff.norm_effective_sub_le_of_hasSpectralGap`
-/

namespace ManyBody

namespace SchriefferWolff

variable {A : Type*} [CStarAlgebra A] {H₀ V S₁ : A} {s : Set ℝ} {Δ : ℝ}

private theorem norm_effective_sub_le_aux {κ : ℝ} (hΔ : 0 < Δ) (hH : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (hs : HasSpectralGap H₀ s Δ) {L : A →L[ℂ] A}
    (hL : IsGapInverse (spectralProj s H₀) H₀ κ L) (hκ : Δ⁻¹ ≤ κ) (hv : 5 * κ * ‖V‖ ≤ 1)
    (hS : IsOffDiag (spectralProj s H₀) S₁) (hS' : ⁅H₀, S₁⁆ = offDiag (spectralProj s H₀) V) :
    ‖DirectRotation.effective (spectralProj s H₀) (spectralProj (nearSpectrum H₀ s (Δ / 2))
          (H₀ + V)) (H₀ + V) -
        (spectralProj s H₀ * H₀ + spectralProj s H₀ * V * spectralProj s H₀ +
          (1 / 2 : ℂ) • (spectralProj s H₀ * ⁅S₁, offDiag (spectralProj s H₀) V⁆ *
            spectralProj s H₀))‖ ≤ 125 / 8 * κ ^ 2 * ‖V‖ ^ 3 := by
  have h := norm_effective_sub_second_order_le hH hV hs hΔ hL hκ (ε := 1) (by simpa using hv)
  rwa [perturbedProj, Complex.ofReal_one, one_smul, one_smul, one_pow, one_smul, abs_one,
    one_mul, effectiveCoeff_two, generatorCoeff_one V hL, (hL.eq_iff hS).mpr
      (mem_graph_innerDerivation.mpr hS')] at h

/-- **The second-order effective Hamiltonian with error bound.** Let `H₀` and `V` be self-adjoint
elements of a C*-algebra, let the spectrum of `H₀` in `s` and the rest be separated by a ball with
margin `Δ`, for instance by the ends of an interval, and let `5 ‖V‖ ≤ Δ`. Source:
arXiv:1105.0675, `Heff` and `H1`, lines 981 and 1003. -/
theorem norm_effective_sub_le_of_isBallSeparated (hΔ : 0 < Δ) (hH : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (hs : IsBallSeparated H₀ s Δ) (hv : 5 * ‖V‖ ≤ Δ)
    (hS : IsOffDiag (spectralProj s H₀) S₁) (hS' : ⁅H₀, S₁⁆ = offDiag (spectralProj s H₀) V) :
    ‖DirectRotation.effective (spectralProj s H₀) (spectralProj (nearSpectrum H₀ s (Δ / 2))
          (H₀ + V)) (H₀ + V) -
        (spectralProj s H₀ * H₀ + spectralProj s H₀ * V * spectralProj s H₀ +
          (1 / 2 : ℂ) • (spectralProj s H₀ * ⁅S₁, offDiag (spectralProj s H₀) V⁆ *
            spectralProj s H₀))‖ ≤ 125 / 8 * ‖V‖ ^ 3 / Δ ^ 2 := by
  obtain ⟨L, hL⟩ := exists_isGapInverse hΔ hH hs
  refine (norm_effective_sub_le_aux hΔ hH hV hs.hasSpectralGap hL le_rfl ?_ hS hS').trans_eq ?_
  · rw [mul_right_comm, ← div_eq_mul_inv, div_le_one hΔ]
    exact hv
  · rw [inv_pow]
    ring

/-- **The second-order effective Hamiltonian for any separated part of the spectrum.** The parts
may interlace: only the distance `Δ` between them is used, and `5 π ‖V‖ ≤ 2 Δ`. Source:
arXiv:1105.0675, `Heff` and `H1`, lines 981 and 1003, for an interval. -/
theorem norm_effective_sub_le_of_hasSpectralGap (hΔ : 0 < Δ) (hH : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (hs : HasSpectralGap H₀ s Δ) (hv : 5 * Real.pi * ‖V‖ ≤ 2 * Δ)
    (hS : IsOffDiag (spectralProj s H₀) S₁) (hS' : ⁅H₀, S₁⁆ = offDiag (spectralProj s H₀) V) :
    ‖DirectRotation.effective (spectralProj s H₀) (spectralProj (nearSpectrum H₀ s (Δ / 2))
          (H₀ + V)) (H₀ + V) -
        (spectralProj s H₀ * H₀ + spectralProj s H₀ * V * spectralProj s H₀ +
          (1 / 2 : ℂ) • (spectralProj s H₀ * ⁅S₁, offDiag (spectralProj s H₀) V⁆ *
            spectralProj s H₀))‖ ≤ 125 * Real.pi ^ 2 / 32 * ‖V‖ ^ 3 / Δ ^ 2 := by
  obtain ⟨L, hL⟩ := exists_isGapInverse_of_hasSpectralGap hΔ hH hs
  have hΔ2 : 0 < 2 * Δ := by positivity
  refine (norm_effective_sub_le_aux hΔ hH hV hs hL ?_ ?_ hS hS').trans_eq ?_
  · rw [inv_eq_one_div, div_le_div_iff₀ hΔ hΔ2, one_mul]
    exact mul_le_mul_of_nonneg_right Real.two_le_pi hΔ.le
  · rw [show 5 * (Real.pi / (2 * Δ)) * ‖V‖ = 5 * Real.pi * ‖V‖ / (2 * Δ) by ring, div_le_one hΔ2]
    exact hv
  · rw [div_pow]
    field_simp
    ring

end SchriefferWolff

end ManyBody

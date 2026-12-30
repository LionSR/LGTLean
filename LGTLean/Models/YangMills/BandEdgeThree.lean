/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.RelativeThree
import LGTLean.Reduction.QuadraticBand

/-!
# The lowest mode of the SU(3) symbol

The even trial wave supplies the upper bound. Every vector of zero
mean has an energy at least `2D` in units of the even hopping above
the energy of the constant vector at rest. This gives multiplicity
one for the lowest branch near zero, even after perturbation.
-/

open Matrix ManyBody Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ} {a β : ℝ}

theorem exists_blochThree_upper (hD : 2 ≤ D) (ha : 0 < a) (β : ℝ) (k : Fin D → ℝ) :
    ∃ y : ℝ, (y : ℂ) ∈ spectrum ℂ (blochThree a β fun μ ↦ k μ) ∧
      y - evenThreshold D a β ≤
        weightThree a β * (waveSlope D * laplaceWave k + wavePenalty k) := by
  obtain ⟨v, hv, h⟩ := exists_waveDeficit_le hD k
  have h1 := mul_le_mul_of_nonneg_left h (weightThree_nonneg ha β)
  obtain ⟨y, hy, hy'⟩ := exists_mem_spectrum_le_form
    (c := evenThreshold D a β + weightThree a β * (waveSlope D * laplaceWave k + wavePenalty k))
    (evenThree_hermitian a β k) hv (by linarith [evenThree_deficit hD a β k v])
  exact ⟨y, mem_spectrum_blochThree.mpr (.inl hy), by linarith⟩

theorem modelExcessThree_gap (hD : 2 ≤ D) (ha : 0 < a) (hβ : β ≤ 0)
    (hsm : |β| * D ≤ a) (k : Fin D → ℝ) (v : Directions D × Bool → ℂ)
    (hv : ∑ i, v i = 0) :
    2 * D * weightThree a β * normSqSum v ≤ modelExcessThree a β k v := by
  have hd : 2 ≤ (D : ℝ) := by exact_mod_cast hD
  have hn : (Fintype.card (Directions D × Bool) : ℝ) = D * (D - 1 : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm, Nat.cast_mul, Nat.cast_ofNat]
    exact two_mul_card_pairIndex_real (by omega)
  have h := modelExcessThree_spread hD ha hβ hsm k v
  rw [spreadSq_eq, hv, norm_zero, hn] at h
  exact le_of_mul_le_mul_left (by linarith) (by linarith : (0 : ℝ) < D - 1)

theorem exists_quadratic_band_three (hD : 2 ≤ D) (ha : 0 < a) (hβ : β < 0)
    (hsm : |β| * D ≤ a) {m δ η : ℝ} (hη : 0 ≤ η) (hη' : η < 1)
    {M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ}
    (h : ∀ k : Fin D → ℝ, MatchesRelative (M fun μ ↦ k μ) (blochThree a β fun μ ↦ k μ)
      m (evenThreshold D a β) δ η) :
    ∃ E : (Fin D → ℝ) → ℝ, E 0 = m ∧ IsQuadraticBand M E (weightThree a β) η :=
  exists_quadratic_band hD (weightThree_pos ha hβ.ne) hη hη'
    (S := fun k ↦ blochThree a β fun μ ↦ k μ) h
    (modelExcessThree_lower hD ha hβ.le hsm) (exists_blochThree_upper hD ha β)
    (modelExcessThree_gap hD ha hβ.le hsm)

end LGT.YangMills

end

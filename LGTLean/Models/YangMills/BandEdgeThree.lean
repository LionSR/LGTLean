/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.RelativeThree
import LGTLean.Reduction.QuadraticBand

/-!
# The lowest branch of the second-order `SU(3)` glueball matrix

*Setting.* For `SU(3)` on the lattice `ℤ^D` with the Hamiltonian
`a ∑_e E_e² + ∑_p (β tr U_p + h.c.)`, `β` real, the one-glueball states at the momentum `k` have a
matrix indexed by the plane and the orientation of a plaquette. Its expansion in `β` through the
second order, `blochThree a β k`, is the direct sum of the even and the odd part under reversal of
the orientation, `evenThree` and `oddThree`, indexed by the planes `μ < ν` (`FourierThree.lean`).
Each is a constant, `evenCenter` or `oddCenter`, plus a multiple of `B Bᴴ`, where `B` has one column
for every direction of a link.

Let `D ≥ 2`, `a > 0`, `β < 0`, `|β| D ≤ a` and `w = (11/612) β² / a`. Write
`Δ(k) = ∑_μ (2 - 2 cos k_μ)`. Above the least energy at rest, `evenThreshold`, the lowest eigenvalue
lies between `w (2 - 2/D) Δ(k)` and `w ((2 - 2/D) Δ(k) + wavePenalty k)`. The number `wavePenalty k`
is zero for `D = 2` and otherwise `2 v(k) / (4 D - Δ(k))`, where `v(k)` is the sum over `μ` of the
squared deviations of `2 - 2 cos k_μ` from their mean (`waveVariance`). Normalized vectors whose
components sum to zero have at least the energy `2 D w`. Hence the lowest branch is simple near
`k = 0`.

Let `M(k)` be a matrix whose eigenvalues match those of `blochThree a β k` up to an absolute error
`δ` and, relative to the rest energies `m` and `evenThreshold`, up to the relative error `η < 1`.
Then `M` has a lowest branch `E(k)` with `E(0) = m` and these properties, with the factors `1 ± η`
(`IsQuadraticBand`).

## Main results

* `LGT.YangMills.modelExcessThree_gap`: the bound on vectors of sum zero.
* `LGT.YangMills.exists_quadratic_band_three`: the lowest branch of a nearby matrix.
-/

open Matrix ManyBody Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ} {a β : ℝ}

/-- At every real momentum some eigenvalue `y` of `blochThree` satisfies
`y - evenThreshold ≤ weightThree · ((2 - 2/D) ∑_μ (2 - 2 cos k_μ) + wavePenalty k)`. -/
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

/-- A vector on the oriented planes whose components sum to zero has an energy at least
`2 D · weightThree · ‖v‖²` above the least energy at rest. -/
theorem modelExcessThree_gap (hD : 2 ≤ D) (ha : 0 < a) (hβ : β ≤ 0)
    (hsm : |β| * D ≤ a) (k : Fin D → ℝ) (v : Plane D × Bool → ℂ)
    (hv : ∑ i, v i = 0) :
    2 * D * weightThree a β * normSqSum v ≤ modelExcessThree a β k v := by
  have hd : 2 ≤ (D : ℝ) := by exact_mod_cast hD
  have hn : (Fintype.card (Plane D × Bool) : ℝ) = D * (D - 1 : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm, Nat.cast_mul, Nat.cast_ofNat]
    exact two_mul_card_pairIndex_real (by omega)
  have h := modelExcessThree_spread hD ha hβ hsm k v
  rw [spreadSq_eq, hv, norm_zero, hn] at h
  exact le_of_mul_le_mul_left (by linarith) (by linarith : (0 : ℝ) < D - 1)

/-- **The lowest branch of a matrix close to the second-order one.** If at all real momenta the
eigenvalues of `M(k)` match those of `blochThree a β k` with the absolute error `δ` and with the
relative error `0 ≤ η < 1` above the rest energies `m` and `evenThreshold`, then `M` has a lowest
branch `E` with `E(0) = m` that is a quadratic band in the sense of `IsQuadraticBand`, with the
constant `weightThree a β`. -/
theorem exists_quadratic_band_three (hD : 2 ≤ D) (ha : 0 < a) (hβ : β < 0)
    (hsm : |β| * D ≤ a) {m δ η : ℝ} (hη : 0 ≤ η) (hη' : η < 1)
    {M : (Fin D → ℂ) → Matrix (Plane D × Bool) (Plane D × Bool) ℂ}
    (h : ∀ k : Fin D → ℝ, MatchesRelative (M fun μ ↦ k μ) (blochThree a β fun μ ↦ k μ)
      m (evenThreshold D a β) δ η) :
    ∃ E : (Fin D → ℝ) → ℝ, E 0 = m ∧ IsQuadraticBand M E (weightThree a β) η :=
  exists_quadratic_band hD (weightThree_pos ha hβ.ne) hη hη'
    (S := fun k ↦ blochThree a β fun μ ↦ k μ) h
    (modelExcessThree_lower hD ha hβ.le hsm) (exists_blochThree_upper hD ha β)
    (modelExcessThree_gap hD ha hβ.le hsm)

end LGT.YangMills

end

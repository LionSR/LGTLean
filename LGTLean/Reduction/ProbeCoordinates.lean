/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.OneParticleBand

/-!
# Bounds of the change of basis at each momentum

Let `H t = e^{-ith}` be a unitary group on a Hilbert space `K`, and
`R : LGT.OneParticleBand H M s e δ γ c C F` an isolated spectral subspace `R.space` of `h` in the
sector `M ⊆ K` (`LGTLean/Reduction/OneParticleBand.lean`). The unitary `R.fourier` maps `R.space`
onto `L²(𝕋^D; ℂ^Q)`, where `h` is multiplication by a Hermitian matrix `R.matrix t`, similar to
`F t` for almost every `t`. A packet is a vector of `R.space`.

The vectors `s (n, q)`, `n ∈ ℤ^D`, are given vectors of `K`, and their orthogonal projections
`R.projection (n, q)` onto `R.space` are a Riesz basis with the constants `0 < c ≤ C`: `c ∑ |a_p|² ≤
‖∑ a_p R.projection p‖² ≤ C ∑ |a_p|²`. In general they are not orthogonal. At almost every `t` the
matrix `R.change t` takes the coefficients in this basis to the orthonormal coordinates `R.fourier`.
This file proves that the constants pass to each momentum: `‖R.change t‖ ≤ √C`,
`‖(R.change t)⁻¹‖ ≤ 1/√c`, and the same two-sided bound for the adjoint matrix.

## Main definitions

* `LGT.OneParticleBand.probePacket`: the projection of `s p` as a vector of the band.

## Main results

* `LGT.OneParticleBand.change_bounds`, `LGT.OneParticleBand.adjoint_change_bounds`.
-/

open Filter ManyBody Matrix MeasureTheory Set Topology UnitAddTorus
open scoped InnerProductSpace ENNReal lp

noncomputable section

namespace LGT.OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ}
  {F : UnitAddTorus (Fin D) → Matrix Q Q ℂ} (R : OneParticleBand H M s e δ γ c C F)

/-- The orthogonal projection of the vector `s p` onto the band, as an element of `R.space`. -/
def probePacket (p : (Fin D → ℤ) × Q) : R.space := ⟨R.projection p, R.frame.mem p⟩

@[simp] theorem coefficients_probePacket (p : (Fin D → ℤ) × Q) :
    R.coefficients (R.probePacket p) = BlochSpace.wave p :=
  R.coordinates.wave p

/-- The bounds `c ‖a‖² ≤ ‖x‖² ≤ C ‖a‖²` for the coefficients `a` of any vector `x` of the band in
the Riesz basis. -/
theorem norm_sq_of_coefficients (x : R.space) :
    c * ‖R.coefficients x‖ ^ 2 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ C * ‖R.coefficients x‖ ^ 2 := by
  let b := BlochSpace.basis (D := D) (Q := Q)
  let a := b.repr (R.coefficients x)
  let L := R.space.subtypeL.comp R.coefficients.symm.toContinuousLinearMap
  have ha : HasSum (fun j ↦ ‖a j‖ ^ 2) (‖R.coefficients x‖ ^ 2) := by
    simpa [a] using lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) a
  have hl (p) : L (b p) = R.projection p := by
    change (R.coefficients.symm (BlochSpace.basis p) : K) = _
    rw [BlochSpace.basis_apply, ← R.coefficients_probePacket, R.coefficients.symm_apply_apply]
    rfl
  have hx : HasSum (fun j ↦ a j • R.projection j) (x : K) := by
    have hu := (b.hasSum_repr (R.coefficients x)).mapL L
    simp only [map_smul, hl, show L (R.coefficients x) = (x : K) by simp [L]] at hu
    exact hu
  exact ⟨le_of_tendsto_of_tendsto' (ha.const_mul c) (hx.norm.pow 2)
      (fun t ↦ (R.frame.bounds t a).1),
    le_of_tendsto_of_tendsto' (hx.norm.pow 2) (ha.const_mul C)
      (fun t ↦ (R.frame.bounds t a).2)⟩

local notation "𝓜" => toEuclideanCLM (n := Q) (𝕜 := ℂ)

/-- At almost every momentum the change of basis has norm at most `√C` and its inverse at most
`1/√c`. -/
theorem change_bounds :
    ∀ᵐ t ∂momentumMeasure D, ‖𝓜 (R.change t)‖ ≤ √C ∧
      ‖𝓜 (R.change t)⁻¹‖ ≤ (√c)⁻¹ := by
  let T := R.coefficients.symm.trans R.fourier.toContinuousLinearEquiv
  let U := LinearIsometryEquiv.refl ℂ (BlochSpace D Q)
  have hc := R.frame.lower_pos
  have hC := R.frame.upper_nonneg
  have hT : IsMatrixMultiplier U T R.change := by
    intro x
    filter_upwards [R.coordinates.change (R.coefficients.symm x)] with t ht
    rw [R.coefficients.apply_symm_apply] at ht
    exact ht
  have hW : IsMatrixMultiplier U T.symm (fun t ↦ (R.change t)⁻¹) := by
    intro x
    filter_upwards [hT (T.symm x), R.similar] with t ht hs
    rw [T.apply_symm_apply] at ht
    rw [ht, mulVec_mulVec, nonsing_inv_mul _ hs.1, one_mulVec]
  have h₁ (x : BlochSpace D Q) : ‖T x‖ ≤ √C * ‖x‖ := by
    change ‖R.fourier (R.coefficients.symm x)‖ ≤ _
    rw [R.fourier.norm_map]
    have h := (R.norm_sq_of_coefficients (R.coefficients.symm x)).2
    rw [R.coefficients.apply_symm_apply] at h
    exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt hC]; exact h) (by positivity)
  have h₂ (x : BlochSpace D Q) : ‖T.symm x‖ ≤ (√c)⁻¹ * ‖x‖ := by
    change ‖R.coefficients (R.fourier.symm x)‖ ≤ _
    rw [le_inv_mul_iff₀ (by positivity)]
    have h := (R.norm_sq_of_coefficients (R.fourier.symm x)).1
    rw [R.fourier.symm.norm_map] at h
    exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt hc.le]; exact h) (norm_nonneg _)
  exact (hT.opNorm_le (by positivity) h₁).and (hW.opNorm_le (by positivity) h₂)

/-- At almost every momentum `c ‖v‖² ≤ ‖(R.change t)ᴴ v‖² ≤ C ‖v‖²` for all `v`. The components of
`(R.change t)ᴴ v` are the scalar products of `v` with the columns of the change of basis. -/
theorem adjoint_change_bounds :
    ∀ᵐ t ∂momentumMeasure D, ∀ v : EuclideanSpace ℂ Q,
      c * ‖v‖ ^ 2 ≤ ‖𝓜 ((R.change t)ᴴ) v‖ ^ 2 ∧
      ‖𝓜 ((R.change t)ᴴ) v‖ ^ 2 ≤ C * ‖v‖ ^ 2 := by
  have hc := R.frame.lower_pos
  have hC := R.frame.upper_nonneg
  have ha (P : Matrix Q Q ℂ) : ‖𝓜 Pᴴ‖ = ‖𝓜 P‖ := by
    rw [← star_eq_conjTranspose, map_star, norm_star]
  filter_upwards [R.change_bounds, R.similar] with t h hs
  let P := R.change t
  intro v
  constructor
  · have he : 𝓜 ((P⁻¹)ᴴ) (𝓜 Pᴴ v) = v := by
      apply WithLp.ofLp_injective
      rw [ofLp_toEuclideanCLM, ofLp_toEuclideanCLM, mulVec_mulVec, ← conjTranspose_mul,
        mul_nonsing_inv _ hs.1, conjTranspose_one, one_mulVec]
    have hu := (𝓜 ((P⁻¹)ᴴ)).le_opNorm (𝓜 Pᴴ v)
    rw [he, ha] at hu
    have hl := (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hc)).mp
      (hu.trans (mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)))
    simpa only [mul_pow, Real.sq_sqrt hc.le] using pow_le_pow_left₀ (by positivity) hl 2
  · have hu := (𝓜 Pᴴ).le_opNorm v
    rw [ha] at hu
    have hl := hu.trans (mul_le_mul_of_nonneg_right h.1 (norm_nonneg _))
    simpa only [mul_pow, Real.sq_sqrt hC] using pow_le_pow_left₀ (norm_nonneg _) hl 2

end LGT.OneParticleBand

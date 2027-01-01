/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.OneParticleBand

/-!
# Riesz bounds in each momentum fibre

The original local excitations give a basis of the band after projection.
This basis need not be orthogonal. Its two norm bounds pass unchanged to
the change of basis at almost every momentum, including the adjoint
change that gives the overlaps against the original probes.
-/

open Filter ManyBody Matrix MeasureTheory Set Topology UnitAddTorus
open scoped InnerProductSpace ENNReal lp

noncomputable section

namespace LGT.OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ}
  {F : UnitAddTorus (Fin D) → Matrix Q Q ℂ} (R : OneParticleBand H M s e δ γ c C F)

/-- The band component of a local excitation, as a vector in the band. -/
def probePacket (p : (Fin D → ℤ) × Q) : R.space := ⟨R.projection p, R.frame.mem p⟩

@[simp] theorem coefficients_probePacket (p : (Fin D → ℤ) × Q) :
    R.coefficients (R.probePacket p) = BlochSpace.wave p :=
  R.coordinates.wave p

/-- The constants in the finite linear combinations of the projected
local states also bound the full change of coordinates. -/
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

/-- The change of basis and its inverse are uniformly bounded in almost
every momentum fibre. -/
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

/-- The squared overlaps with the columns of the original probes at
fixed momentum lie between the same two frame bounds. -/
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

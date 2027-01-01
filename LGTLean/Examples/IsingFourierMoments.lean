/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingSpinMoments
import LGTLean.Gauge.Lattices.SquareTorusModes

/-!
# Momentum sum rules for the two-dimensional quantum Ising model

The spin and the signed flip have equal total spectral weight.
At each momentum the product of their structure factors dominates the
square of the full transverse magnetization. These facts apply to every
real state. For an eigenstate, `act_weightedSpin` identifies the result of
applying the shifted Hamiltonian to a spin excitation with `2b` times
the signed flip applied to that state.

The two components of a character are always summed. As a result the
first moment is independent of momentum without an assumption of translation
invariance. See `docs/conjectures/z2_phase_diagram.md`, Section 1.
-/

open Finset

noncomputable section

namespace LGT.Ising

open GroupElement Z2 SquareTorus

variable {L : ℕ} [NeZero L]

local notation "𝕂" => ZMod L × ZMod L
local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)

/-- The real Fourier modes in the spin coordinates of `vertexEquiv`. -/
def spinMode (k : 𝕂) (r : Bool) (x : 𝕍) : ℝ := mode k r ((Z2.vertexEquiv L).symm x)

theorem sum_spinMode_sq (k : 𝕂) : ∑ r, ∑ x, spinMode k r x ^ 2 = (L : ℝ) ^ 2 := by
  refine Eq.trans ?_ (sum_sum_mode_sq k)
  exact sum_congr rfl fun r _ ↦ Equiv.sum_comp (Z2.vertexEquiv L).symm fun x ↦ mode k r x ^ 2

/-- The equal-time structure factor in an unnormalized Fourier convention. -/
def spinIntensity (v : (𝕌) → ℝ) (k : 𝕂) : ℝ :=
  ∑ r, ∑ U, (weightedSpin (spinMode k r) U * v U) ^ 2

/-- For an eigenvector, `4b²` times this intensity is the second moment in energy. -/
def flipIntensity (v : (𝕌) → ℝ) (k : 𝕂) : ℝ :=
  ∑ r, ∑ U, signedFlip (spinMode k r) v U ^ 2

theorem spinIntensity_zero (v : (𝕌) → ℝ) :
    spinIntensity v 0 = ∑ U, (spinTotal U * v U) ^ 2 := by
  simp [spinIntensity, spinMode, weightedSpin, spinTotal]

theorem sum_mode_first_moment (v : (𝕌) → ℝ) (k : 𝕂) :
    ∑ r, ∑ p, spinMode k r p ^ 2 * transverseMean v p = ∑ p, transverseMean v p := by
  rw [sum_comm]
  exact sum_congr rfl fun p _ ↦ by
    rw [← sum_mul]
    unfold spinMode
    rw [sum_mode_sq, one_mul]

/-- At each momentum the two intensities have a common lower bound on
their product. -/
theorem transverseMean_sq_le (v : (𝕌) → ℝ) (k : 𝕂) :
    (∑ p, transverseMean v p) ^ 2 ≤ spinIntensity v k * flipIntensity v k := by
  have he := sum_mul_sq_le_sq_mul_sq (univ : Finset (Bool × (𝕌)))
    (fun p ↦ weightedSpin (spinMode k p.1) p.2 * v p.2)
    (fun p ↦ signedFlip (spinMode k p.1) v p.2)
  simp only [Fintype.sum_prod_type, sum_weightedSpin_mul_signedFlip, sum_mode_first_moment] at he
  exact he

private theorem sum_transform (f : (𝕍) → (𝕌) → ℝ)
    (h : ∀ p, ∑ U, f p U ^ 2 = 1) :
    ∑ k, ∑ r, ∑ U, (∑ p, spinMode k r p * f p U) ^ 2 = ((L : ℝ) ^ 2) ^ 2 := by
  have hp : ∀ U, ∑ k, ∑ r, (∑ p, spinMode k r p * f p U) ^ 2 =
      (L : ℝ) ^ 2 * ∑ p, f p U ^ 2 := by
    intro U
    have hh := sum_mode_transform_sq (fun x ↦ f (Z2.vertexEquiv L x) U)
    have h1 : ∀ k r, ∑ p, spinMode k r p * f p U =
        ∑ x, mode k r x * f (Z2.vertexEquiv L x) U := by
      intro k r
      rw [← Equiv.sum_comp (Z2.vertexEquiv L) (fun p ↦ spinMode k r p * f p U)]
      simp only [spinMode, Equiv.symm_apply_apply]
    have h2 := Equiv.sum_comp (Z2.vertexEquiv L) (fun p ↦ f p U ^ 2)
    simp_rw [h1]
    rwa [h2] at hh
  rw [← Fintype.sum_prod_type', sum_comm]
  simp only [Fintype.sum_prod_type, hp, ← mul_sum]
  rw [sum_comm]
  simp only [h, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

variable {v : ((Fin 2 → ZMod L) → Multiplicative (ZMod 2)) → ℝ}

/-- The sum rule for the spin. -/
theorem sum_spinIntensity (hv : ∑ U, v U ^ 2 = 1) :
    ∑ k, spinIntensity v k = ((L : ℝ) ^ 2) ^ 2 := by
  have h : ∀ p, ∑ U, (sgn (U p) * v U) ^ 2 = 1 := by
    intro p
    refine Eq.trans (sum_congr rfl fun U _ ↦ ?_) hv
    rcases GroupElement.sgn_eq (U p) with h | h <;> simp [h]
  simpa only [spinIntensity, weightedSpin, sum_mul, mul_assoc] using
    sum_transform (fun p U ↦ sgn (U p) * v U) h

/-- The sum rule for the signed flip. -/
theorem sum_flipIntensity (hv : ∑ U, v U ^ 2 = 1) :
    ∑ k, flipIntensity v k = ((L : ℝ) ^ 2) ^ 2 := by
  refine sum_transform (fun p U ↦ sgn (U p) * v (flipSpin p U)) ?_
  intro p
  refine Eq.trans (sum_congr rfl fun U _ ↦ ?_) ((sum_flipSpin p (fun U ↦ v U ^ 2)).trans hv)
  rcases GroupElement.sgn_eq (U p) with h | h <;> simp [h]

end LGT.Ising

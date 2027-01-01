/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochNearest
import LGTLean.Net.FourierForm

/-!
# The minimum of a band with several states for each momentum

Let `τ(z, q, q')` be the real elements of a hopping matrix that is invariant under translations, and
let all its rows and columns have the same sum `e`. Then the quadratic form of the matrix
`ε = ∑_z χ(z) τ(z)` at the momentum with the phases `χ(z)` is

`Re ⟨v, ε v⟩ = e |v|² - ½ ∑_{z, q, q'} τ(z, q, q') |v_q - χ(z) v_{q'}|²`

(`LGT.re_form_eq_sub`). So a negative hopping raises all energies above `e`, the energy of the state
with equal components at the momentum zero, and an error of the hopping matrix that decays
exponentially contributes at most a multiple of
`∑_μ (1 - cos k_μ) |v|² + ∑_{q, q'} |v_q - v_{q'}|²` (`LGT.sum_exp_mul_norm_sub_sq_le`), which
vanishes at this state.

This file mentions no gauge theory and belongs in QICLean.
-/

open Finset ManyBody

noncomputable section

namespace LGT

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] {Q : Type*} [Fintype Q]

/-- The phase of a real momentum of the torus. -/
theorem norm_one_sub_addChar_sq_le {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) (z : Fin D → ZMod L) :
    ‖1 - χ (-z)‖ ^ 2 ≤ 2 * (D * ((hypercubicNeighbours L D).dist 0 z : ℝ) ^ 2 *
      ∑ μ, (1 - Real.cos (k μ))) := by
  have h1 : blochPhase (fun μ ↦ (k μ : ℂ)) z = χ (-z) := by
    rw [blochPhase, ← addChar_eq_exp_momentumPairing hk, Complex.exp_neg,
      ← addChar_eq_exp_momentumPairing hk, ← AddChar.map_neg_eq_inv, add_self_div_two]
  have h2 := (one_sub_re_blochPhase_mem k z).2
  rw [h1] at h2
  have h3 : ‖1 - χ (-z)‖ ^ 2 = 2 * (1 - (χ (-z)).re) := by
    have h4 : ‖χ (-z)‖ ^ 2 = 1 := by rw [AddChar.norm_apply, one_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h4 ⊢
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    linarith
  rw [h3]
  linarith

/-- **The contribution of hopping elements that decay exponentially.** -/
theorem sum_exp_mul_norm_sub_sq_le {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) {c : ℝ} (hc : 0 < c)
    (v : Q → ℂ) :
    ∑ z, ∑ q, ∑ q', Real.exp (-(c * (hypercubicNeighbours L D).dist 0 z)) *
        ‖v q - χ (-z) * v q'‖ ^ 2 ≤
      (2 * distanceSum D c + 32 / c ^ 2 * D * Fintype.card Q * distanceSum D (c / 2)) *
        ((∑ μ, (1 - Real.cos (k μ))) * ∑ q, ‖v q‖ ^ 2 + ∑ q, ∑ q', ‖v q - v q'‖ ^ 2) := by
  set κ := ∑ μ, (1 - Real.cos (k μ)) with hκ
  have hκ0 : 0 ≤ κ := sum_nonneg fun μ _ ↦ sub_nonneg.2 (Real.cos_le_one _)
  set V := ∑ q, ‖v q‖ ^ 2 with hV
  set W := ∑ q, ∑ q', ‖v q - v q'‖ ^ 2 with hW
  have hV0 : 0 ≤ V := by positivity
  have hW0 : 0 ≤ W := by positivity
  set n : ℝ := (Fintype.card Q : ℝ) with hn
  have hD : ∀ {c : ℝ}, 0 ≤ distanceSum D c := fun {c} ↦ tsum_nonneg fun r ↦ by positivity
  let ρ : (Fin D → ZMod L) → ℝ := fun z ↦ (hypercubicNeighbours L D).dist 0 z
  have h1 : ∀ z, ∑ q, ∑ q', ‖v q - χ (-z) * v q'‖ ^ 2 ≤ 2 * W + 4 * D * ρ z ^ 2 * κ * (n * V) :=
    fun z ↦ by
      have h2 : ∀ q q', ‖v q - χ (-z) * v q'‖ ^ 2 ≤
          2 * ‖v q - v q'‖ ^ 2 + 4 * D * ρ z ^ 2 * κ * ‖v q'‖ ^ 2 := fun q q' ↦ by
        have h3 : v q - χ (-z) * v q' = (v q - v q') + (1 - χ (-z)) * v q' := by ring
        have h4 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_add_le (v q - v q') ((1 - χ (-z)) * v q')) 2
        have h5 := mul_le_mul_of_nonneg_right (norm_one_sub_addChar_sq_le hk z)
          (sq_nonneg ‖v q'‖)
        rw [h3]
        rw [norm_mul] at h4
        have h6 : (‖v q - v q'‖ + ‖1 - χ (-z)‖ * ‖v q'‖) ^ 2 ≤
            2 * ‖v q - v q'‖ ^ 2 + 2 * (‖1 - χ (-z)‖ ^ 2 * ‖v q'‖ ^ 2) := by
          nlinarith [sq_nonneg (‖v q - v q'‖ - ‖1 - χ (-z)‖ * ‖v q'‖)]
        refine h4.trans (h6.trans ?_)
        change _ ≤ 2 * (D * ρ z ^ 2 * κ) * ‖v q'‖ ^ 2 at h5
        linarith
      refine (sum_le_sum fun q _ ↦ sum_le_sum fun q' _ ↦ h2 q q').trans (le_of_eq ?_)
      simp_rw [sum_add_distrib, ← mul_sum]
      rw [sum_const, card_univ, nsmul_eq_mul]
  have h2 : ∀ z, ∑ q, ∑ q', Real.exp (-(c * ρ z)) * ‖v q - χ (-z) * v q'‖ ^ 2 ≤
      2 * W * Real.exp (-(c * ρ z)) +
        32 / c ^ 2 * D * n * (κ * V) * Real.exp (-(c / 2 * ρ z)) := fun z ↦ by
    simp_rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (h1 z) (Real.exp_pos _).le).trans ?_
    have h3 := sq_mul_exp_neg_le hc (ρ z) (Nat.cast_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * D * κ * (n * V))
    refine (le_of_eq ?_).trans ((add_le_add_right h4 (2 * W * Real.exp (-(c * ρ z)))).trans
      (le_of_eq ?_)) <;> ring
  refine (sum_le_sum fun z _ ↦ h2 z).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h3 := mul_le_mul_of_nonneg_left (sum_exp_neg_dist_le (L := L) (d := D) hc 0)
    (by positivity : 0 ≤ 2 * W)
  have h4 := mul_le_mul_of_nonneg_left (sum_exp_neg_dist_le (L := L) (d := D) (half_pos hc) 0)
    (by positivity : 0 ≤ 32 / c ^ 2 * D * n * (κ * V))
  refine (add_le_add h3 h4).trans ?_
  have h5 : 0 ≤ 2 * distanceSum D c * (κ * V) := by have := hD (c := c); positivity
  have h6 : 0 ≤ 32 / c ^ 2 * D * n * distanceSum D (c / 2) * W := by
    have := hD (c := c / 2)
    positivity
  linarith

end LGT

end

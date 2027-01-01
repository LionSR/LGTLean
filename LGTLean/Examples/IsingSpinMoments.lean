/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingOddLevel

/-!
# The first two moments of a spin excitation

Apply the weighted spin `S = ∑ μ_p Z_p` to an eigenvector `v` of the quantum
Ising Hamiltonian. Since only the single-site flips fail to commute with `S`,
`(H-E) S v = 2 b ∑ μ_p Z_p F_p v`. We work over the reals, so `Z_p F_p`
is skew symmetric. Its pairing with `Z_q v` vanishes for `q ≠ p`.

Thus the first moment involves the transverse magnetization, and the second
is the squared norm of a sum of signed flips. Neither identity requires
translation invariance of the eigenvector.

This argument for Section 1 of `docs/conjectures/z2_phase_diagram.md`
belongs with `IsingOddLevel` when the quantum Ising model moves to QICLean.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising

open GroupElement FieldResponse Z2

variable {L : ℕ} [NeZero L]

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)

/-- The spin observable with real coefficients `μ`. -/
def weightedSpin (μ : (𝕍) → ℝ) (U : 𝕌) : ℝ := ∑ p, μ p * sgn (U p)

/-- The signed flip with the same coefficients. -/
def signedFlip (μ : (𝕍) → ℝ) (v : (𝕌) → ℝ) (U : 𝕌) : ℝ :=
  ∑ p, μ p * (sgn (U p) * v (flipSpin p U))

/-- The expected transverse spin at `p` for a normalized real vector. -/
def transverseMean (v : (𝕌) → ℝ) (p : 𝕍) : ℝ := ∑ U, v U * v (flipSpin p U)

theorem weightedSpin_sub (μ : (𝕍) → ℝ) (p : 𝕍) (U : 𝕌) :
    weightedSpin μ U - weightedSpin μ (flipSpin p U) = 2 * μ p * sgn (U p) := by
  rw [weightedSpin, weightedSpin, ← sum_sub_distrib, sum_eq_single p]
  · rw [flipSpin, Function.update_self, signR_ofAdd_mul]
    ring
  · intro q _ hq
    rw [flipSpin, Function.update_of_ne hq, sub_self]
  · exact fun h ↦ (h (mem_univ _)).elim

/-- A normalized state has transverse spin at most one. -/
theorem transverseMean_le_one {v : (𝕌) → ℝ} (hv : ∑ U, v U ^ 2 = 1) (p : 𝕍) :
    transverseMean v p ≤ 1 := by
  have hh : ∀ U, v U * v (flipSpin p U) ≤ (v U ^ 2 + v (flipSpin p U) ^ 2) / 2 :=
    fun U ↦ by linarith [sq_nonneg (v U - v (flipSpin p U))]
  refine (sum_le_sum (s := univ) (fun U _ ↦ hh U)).trans_eq ?_
  rw [← sum_div, sum_add_distrib, sum_flipSpin p (fun U ↦ v U ^ 2), hv]
  norm_num

/-- Pairing the spin with the signed flip gives a diagonal form in the
coefficients. The same identity is valid without the eigenvector condition. -/
theorem sum_weightedSpin_mul_signedFlip (μ : (𝕍) → ℝ) (v : (𝕌) → ℝ) :
    ∑ U, weightedSpin μ U * v U * signedFlip μ v U =
      ∑ p, μ p ^ 2 * transverseMean v p := by
  simp only [signedFlip, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  let f (U : 𝕌) := weightedSpin μ U * v U * (μ p * (sgn (U p) * v (flipSpin p U)))
  have h : (∑ U, f U) + (∑ U, f U) = 2 * (μ p ^ 2 * transverseMean v p) := by
    conv_lhs => rhs; rw [← sum_flipSpin p f]
    rw [← sum_add_distrib, transverseMean, mul_sum, mul_sum]
    refine sum_congr rfl fun U _ ↦ ?_
    have he : sgn (flipSpin p U p) = -sgn (U p) := by
      rw [flipSpin, Function.update_self, signR_ofAdd_mul]
    have hs := weightedSpin_sub μ p U
    unfold f
    rw [flipSpin_flipSpin, he, show weightedSpin μ (flipSpin p U) =
      weightedSpin μ U - 2 * μ p * sgn (U p) by linarith]
    rcases GroupElement.sgn_eq (U p) with h | h <;> rw [h] <;> ring
  change ∑ U, f U = _
  linarith

variable {v : ((Fin 2 → ZMod L) → Multiplicative (ZMod 2)) → ℝ} {a b Λ : ℝ}

/-- The shifted Hamiltonian on a spin excitation, in the convention that
`periodicMatrix` is the negative of the Hamiltonian. -/
theorem act_weightedSpin (hv : periodicMatrix L a b *ᵥ v = Λ • v)
    (μ : (𝕍) → ℝ) (U : 𝕌) :
    Λ * (weightedSpin μ U * v U) -
      (periodicMatrix L a b *ᵥ fun W ↦ weightedSpin μ W * v W) U =
        2 * b * signedFlip μ v U := by
  have he := congrFun hv U
  rw [twistedMatrix_mulVec_real, Pi.smul_apply, smul_eq_mul] at he
  rw [mul_left_comm Λ, ← he, twistedMatrix_mulVec_real]
  have hdiff : (∑ p, (weightedSpin μ U * v U - weightedSpin μ (flipSpin p U) *
      v (flipSpin p U))) - weightedSpin μ U * (∑ p, (v U - v (flipSpin p U))) =
        2 * signedFlip μ v U := by
    rw [mul_sum, ← sum_sub_distrib, signedFlip, mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    linear_combination v (flipSpin p U) * weightedSpin_sub μ p U
  linear_combination b * hdiff

/-- The exact first moment for an arbitrary real spin probe. -/
theorem energy_weightedSpin (hv : periodicMatrix L a b *ᵥ v = Λ • v)
    (μ : (𝕍) → ℝ) :
    Λ * ∑ U, (weightedSpin μ U * v U) ^ 2 -
      form (periodicMatrix L a b) (fun U ↦ weightedSpin μ U * v U) =
        2 * b * ∑ p, μ p ^ 2 * transverseMean v p := by
  rw [← sum_weightedSpin_mul_signedFlip, form, mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun U _ ↦ ?_
  linear_combination (weightedSpin μ U * v U) * act_weightedSpin hv μ U

end LGT.Ising

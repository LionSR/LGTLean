/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Vec
import QICLean.Analysis.Exponential.KroneckerExponential

/-!
# The thermal operator as an evolution of the vectorized identity

An operator `X` on a space with a finite basis is written as a vector of the doubled space by
`|i⟩⟨j| ↦ |i⟩ ⊗ |j⟩`, so that its coefficient at `(i, j)` is `X i j`; in terms of `Matrix.vec` it is
`vec Xᵀ`. With `H̃ = H ⊗ 1 + 1 ⊗ Hᵀ`

`e^{-tH̃} |X⟩ = |e^{-tH} X e^{-tH}⟩`,

so the vectorized identity evolves for the time `t` into the vector of `e^{-2tH}`. The thermal
operator `e^{-βH}` is reached at `t = β/2`
(`ManyBody.exp_doubled_mulVec_one`, `ManyBody.exp_doubled_mulVec_one_half`). At `t = β` the vector
is proportional to that of `e^{-βH}` only when `e^{-βH}` is a multiple of the identity
(`ManyBody.exp_doubled_mulVec_one_eq_smul_iff`).

Source: Bañuls, Cichy, Cirac, Jansen and Saito, arXiv:1505.00279, lines 706–721:
`e^{-βH} = e^{-βH/2} 1 e^{-βH/2}` and the evolution with `H̃` of the vectorized identity. The source
does not name the time of the evolution, and writes the product formula for `e^{-βH̃}`. See
`docs/paper-gaps/bccjs15_purification_beta.tex`.

This file mentions no gauge theory and belongs in QICLean.
-/

open Matrix NormedSpace
open scoped Kronecker

noncomputable section

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The evolution with `H ⊗ 1 + 1 ⊗ Hᵀ` multiplies the operator by `e^{-tH}` from both sides.** -/
theorem exp_doubled_mulVec (H X : Matrix n n ℂ) (t : ℂ) :
    exp ((-t) • (H ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix n n ℂ) ⊗ₖ Hᵀ)) *ᵥ vec Xᵀ =
      vec (exp ((-t) • H) * X * exp ((-t) • H))ᵀ := by
  rw [smul_add, ← smul_kronecker, ← kronecker_smul, exp_kronecker_sum, kronecker_mulVec_vec,
    transpose_mul, transpose_mul, ← transpose_smul, Matrix.exp_transpose, Matrix.mul_assoc]

/-- **The vectorized identity evolves for the time `t` into `e^{-2tH}`.** -/
theorem exp_doubled_mulVec_one (H : Matrix n n ℂ) (t : ℂ) :
    exp ((-t) • (H ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix n n ℂ) ⊗ₖ Hᵀ)) *ᵥ
        vec (1 : Matrix n n ℂ)ᵀ = vec (exp ((-(2 * t)) • H))ᵀ := by
  rw [exp_doubled_mulVec, Matrix.mul_one, ← Matrix.exp_add_of_commute _ _ (Commute.refl _),
    ← add_smul]
  congr 4
  ring

/-- **The thermal operator `e^{-βH}` is the vectorized identity evolved for the time `β/2`.**
Source: arXiv:1505.00279, lines 706–712. -/
theorem exp_doubled_mulVec_one_half (H : Matrix n n ℂ) (β : ℂ) :
    exp ((-(β / 2)) • (H ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix n n ℂ) ⊗ₖ Hᵀ)) *ᵥ
        vec (1 : Matrix n n ℂ)ᵀ = vec (exp ((-β) • H))ᵀ := by
  rw [exp_doubled_mulVec_one, mul_div_cancel₀ _ two_ne_zero]

/-- **Evolved for the time `β` the vectorized identity is not the thermal operator `e^{-βH}`**, not
even up to normalization, unless `e^{-βH}` is a multiple of the identity. -/
theorem exp_doubled_mulVec_one_eq_smul_iff (H : Matrix n n ℂ) (β : ℂ) :
    (∃ c : ℂ, exp ((-β) • (H ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix n n ℂ) ⊗ₖ Hᵀ)) *ᵥ
        vec (1 : Matrix n n ℂ)ᵀ = c • vec (exp ((-β) • H))ᵀ) ↔
      ∃ c : ℂ, exp ((-β) • H) = c • (1 : Matrix n n ℂ) := by
  have h1 : exp ((-(2 * β)) • H) = exp ((-β) • H) * exp ((-β) • H) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    congr 2
    ring
  refine exists_congr fun c ↦ ?_
  rw [exp_doubled_mulVec_one, ← vec_smul, vec_inj, ← transpose_smul, transpose_inj, h1]
  refine ⟨fun h ↦ (Matrix.isUnit_exp ((-β) • H)).mul_left_cancel ?_, fun h ↦ ?_⟩
  · rw [h, mul_smul_comm, Matrix.mul_one]
  · conv_lhs => rw [h, smul_mul_assoc, Matrix.one_mul, ← h]

end ManyBody

end

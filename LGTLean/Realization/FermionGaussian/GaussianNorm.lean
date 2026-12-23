/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockProduct
import LGTLean.Realization.FermionGaussian.PairingOverlap

/-!
# The norm and the overlap of exponential Gaussian states

For an antisymmetric matrix `A` let `ψ_A = exp((1/2) Σ_{ij} A_{ij} c†_i c†_j) |Ω⟩`. This file proves

`⟨ψ_A, ψ_B⟩² = det(1 + A† B)` and `‖ψ_A‖² = det(1 + A† A)^{1/2}`.

The square root in the overlap has no sign rule in terms of the determinant alone, so the overlap is
stated as a square; for the norm the square root is the nonnegative one.

The proof doubles the modes. On `n ⊕ n` modes `c_i`, `d_i` the product `ψ_A ⊠ ψ_A` is the state with
exponent `(1/2) Σ A_{ij} (c†_i c†_j + d†_i d†_j)`, and in the modes `a = (c - i d)/√2`,
`b = (c + i d)/√2` this exponent is `Σ A_{ij} a†_i b†_j`. So `⟨ψ_A, ψ_B⟩² = ⟨ψ_A ⊠ ψ_A, ψ_B ⊠ ψ_B⟩`
is the overlap of two pairing states, `LGT.FermionFock.fockInner_pairingState`.

The states are written with the exponent `Σ_{ij} T_{ij} c†_i c†_j` of
`LGT.FermionFock.gaussianState`, for which `A = T - Tᵀ`.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, `fst` (lines 129–137);
the square root of a determinant is that of the overlap formula of Zohar and Cirac,
arXiv:1710.11013, `MC.tex`, label `overlap` (lines 518–522).

## Main results

* `LGT.FermionFock.fockInner_gaussianState_sq` — `⟨ψ_S, ψ_T⟩² = det(1 + (S - Sᵀ)† (T - Tᵀ))`.
* `LGT.FermionFock.fockInner_gaussianState_self` — `‖ψ_T‖² = det(1 + (T - Tᵀ)† (T - Tᵀ))^{1/2}`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace LGT

namespace FermionFock

variable {m k n : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Fintype n]
  [DecidableEq n]

/-- **The product of two exponential Gaussian states** is the exponential Gaussian state of the
direct sum of their matrices. -/
theorem prodVec_gaussianState (S : Matrix m m ℂ) (T : Matrix k k ℂ) :
    prodVec (gaussianState S) (gaussianState T) = gaussianState (fromBlocks S 0 0 T) := by
  refine eq_gaussianState ?_ fun i ↦ ?_
  · rw [← prodVec_one_one, fockInner_prodVec, fockInner_one_gaussianState,
      fockInner_one_gaussianState, one_mul]
  · have hS : parity (gaussianState S) = gaussianState S := by
      refine (isGaussian_gaussianState S).parity_eq_or.resolve_right fun h ↦ ?_
      have h1 := fockInner_parity_left (1 : Fock m) (gaussianState S)
      rw [h, parity_one, map_neg, fockInner_one_gaussianState] at h1
      norm_num at h1
    rcases i with i | i
    · rw [c_inl_prodVec, c_gaussianState, map_sum, LinearMap.sum_apply, Fintype.sum_sum_type]
      simp [fromBlocks_transpose, cdag_inl_prodVec]
    · rw [c_inr_prodVec, hS, c_gaussianState, map_sum, Fintype.sum_sum_type]
      simp [fromBlocks_transpose, cdag_inr_prodVec, hS]

variable (n) in
omit [Fintype n] in
/-- The change of modes `a = (c - i d)/√2`, `b = (c + i d)/√2` of the doubled system. -/
private def doubling : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ • fromBlocks 1 (Complex.I • 1) 1 (-Complex.I • 1)

private theorem doubling_unitary : (doubling n)ᴴ * doubling n = 1 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [doubling, conjTranspose_smul, smul_mul_smul_comm, fromBlocks_conjTranspose,
    fromBlocks_multiply, star_inv₀, Complex.star_def, Complex.conj_ofReal, h2, fromBlocks_smul,
    ← fromBlocks_one]
  simp only [conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, mul_one,
    star_neg, Complex.star_def, Complex.conj_I, neg_neg]
  congr 1 <;> simp [← two_smul ℂ]

/-- **The overlap of two exponential Gaussian states**: for
`ψ_T = exp(Σ_{ij} T_{ij} c†_i c†_j) |Ω⟩`, `⟨ψ_S, ψ_T⟩² = det(1 + (S - Sᵀ)† (T - Tᵀ))`. -/
theorem fockInner_gaussianState_sq (S T : Matrix n n ℂ) :
    fockInner n (gaussianState S) (gaussianState T) ^ 2 =
      (1 + (S - Sᵀ)ᴴ * (T - Tᵀ)).det := by
  have key : ∀ T : Matrix n n ℂ,
      secondQ (doubling n) (prodVec (gaussianState T) (gaussianState T)) =
        pairingState (T - Tᵀ) := fun T ↦ by
    rw [prodVec_gaussianState, secondQ_gaussianState, pairingState_eq_gaussianState]
    refine gaussianState_congr ?_
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have h : doubling n * fromBlocks T 0 0 T * (doubling n)ᵀ = fromBlocks 0 T T 0 := by
      rw [doubling, transpose_smul, smul_mul_assoc, smul_mul_smul_comm, fromBlocks_transpose,
        fromBlocks_multiply, fromBlocks_multiply, h2, fromBlocks_smul]
      simp only [transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        mul_zero, add_zero, zero_add, smul_smul, neg_mul, mul_neg, Complex.I_mul_I, neg_neg]
      congr 1 <;> module
    rw [h, fromBlocks_transpose, fromBlocks_transpose, sub_eq_add_neg, sub_eq_add_neg,
      fromBlocks_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_add]
    simp [sub_eq_add_neg, add_comm]
  rw [← fockInner_pairingState, ← key, ← key, fockInner_secondQ_secondQ doubling_unitary,
    fockInner_prodVec, sq]

/-- A nonnegative number is the nonnegative square root of its square. -/
theorem eq_ofReal_sqrt_re_sq {z : ℂ} (hz : 0 ≤ z) : z = (Real.sqrt (z ^ 2).re : ℂ) := by
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ z = r :=
    ⟨_, (Complex.nonneg_iff.mp hz).1, Complex.ext rfl (Complex.nonneg_iff.mp hz).2.symm⟩
  rw [← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq hr]

/-- **The norm of an exponential Gaussian state**: `‖ψ_T‖² = det(1 + (T - Tᵀ)† (T - Tᵀ))^{1/2}` for
`ψ_T = exp(Σ_{ij} T_{ij} c†_i c†_j) |Ω⟩`. -/
theorem fockInner_gaussianState_self (T : Matrix n n ℂ) :
    fockInner n (gaussianState T) (gaussianState T) =
      (Real.sqrt (1 + (T - Tᵀ)ᴴ * (T - Tᵀ)).det.re : ℂ) := by
  rw [← fockInner_gaussianState_sq]
  exact eq_ofReal_sqrt_re_sq (fockInner_self_nonneg _)

/-- The norm of `exp((1/2) Σ_{ij} A_{ij} c†_i c†_j) |Ω⟩` for an antisymmetric matrix `A` is
`‖ψ_A‖² = det(1 + A† A)^{1/2}`. -/
theorem fockInner_gaussianState_half_smul_self {A : Matrix n n ℂ} (hA : Aᵀ = -A) :
    fockInner n (gaussianState ((1 / 2 : ℂ) • A)) (gaussianState ((1 / 2 : ℂ) • A)) =
      (Real.sqrt (1 + Aᴴ * A).det.re : ℂ) := by
  rw [fockInner_gaussianState_self, half_smul_sub_transpose hA]

end FermionFock

end LGT

/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Rep.SpecialUnitaryInvariants

/-!
# Contracting an odd determinant with a matrix

A vector of `SO(2m+1)` can be formed from one loop based at the source. Contract `m` copies
of the matrix of the loop with the volume tensor, leaving one index free. This is a polynomial
of degree `m`, the vector of signed Pfaffians of the even principal submatrices of the skew
part, up to a common factor. Only the determinant tensor is needed here.

This is the algebraic part of the screening question in arXiv:1701.06941, §4.2,
lines 1757–1768. That discussion asks for a mechanism for larger odd groups and does
not state the identity below.

The argument uses `Matrix.detTensor`. It belongs with the determinant tensor when
`Rep.SpecialUnitaryInvariants` moves to QICLean.
-/

open Matrix Equiv

noncomputable section

namespace Matrix.OddDeterminant

/-- The free position and the ordered pairs in the determinant. -/
abbrev Positions (m : ℕ) := Unit ⊕ Fin m × Bool

variable {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n] (e : Positions m ≃ n)

/-- Contraction of the determinant with a vector and `m` matrices, all equal. -/
def pairing (A : Matrix n n ℂ) (v : n → ℂ) : ℂ :=
  ∑ f : n → n, detTensor f * (v (f (e (.inl ()))) *
    ∏ j : Fin m, A (f (e (.inr (j, false)))) (f (e (.inr (j, true)))))

/-- The remaining index of the determinant after contracting the pairs. -/
def vector (A : Matrix n n ℂ) (i : n) : ℂ :=
  pairing e A (Pi.single i 1)

theorem pairing_eq_dotProduct (A : Matrix n n ℂ) (v : n → ℂ) :
    pairing e A v = v ⬝ᵥ vector e A := by
  classical
  simp only [dotProduct, vector, pairing, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := n))]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp [Pi.single_apply, mul_left_comm]

private theorem sum_positions (F : (n → n) → ℂ) :
    ∑ f, F f = ∑ a : n, ∑ b : Fin m × Bool → n, F (Sum.elim (fun _ ↦ a) b ∘ e.symm) := by
  rw [← (Equiv.arrowCongr e (Equiv.refl n)).sum_comp,
    ← (Equiv.sumArrowEquivProdArrow Unit (Fin m × Bool) n).symm.sum_comp, Fintype.sum_prod_type,
    ← (Equiv.funUnique Unit n).symm.sum_comp]
  rfl

omit [DecidableEq n] in
private theorem sum_pair (U A : Matrix n n ℂ) (i k : n) :
    ∑ f : Bool → n, (U i (f false) * U k (f true)) * A (f false) (f true) =
      (U * A * Uᵀ) i k := by
  rw [← (Equiv.boolArrowEquivProd n).symm.sum_comp, Fintype.sum_prod_type,
    Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul, transpose_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change U i a * U k b * A a b = _
  ring

private theorem sum_weight (U A : Matrix n n ℂ) (v : n → ℂ) (f : n → n) :
    ∑ g : n → n, (∏ i, U (f i) (g i)) * (v (g (e (.inl ()))) *
      ∏ j : Fin m, A (g (e (.inr (j, false)))) (g (e (.inr (j, true))))) =
    (U *ᵥ v) (f (e (.inl ()))) *
      ∏ j : Fin m, (U * A * Uᵀ) (f (e (.inr (j, false)))) (f (e (.inr (j, true)))) := by
  classical
  have hp (g : n → n) : ∏ i, U (f i) (g i) =
      U (f (e (.inl ()))) (g (e (.inl ()))) * ∏ j : Fin m,
      U (f (e (.inr (j, false)))) (g (e (.inr (j, false)))) *
      U (f (e (.inr (j, true)))) (g (e (.inr (j, true)))) := by
    rw [← e.prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp [mul_comm]
  simp only [hp]
  rw [sum_positions e, mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  simp_rw [← sum_pair U A]
  rw [Fintype.prod_sum, ← (Equiv.curry (Fin m) Bool n).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [Finset.prod_mul_distrib, Equiv.curry_apply, Function.curry]
  ring

theorem pairing_mul (U A : Matrix n n ℂ) (v : n → ℂ) :
    pairing e (U * A * Uᵀ) (U *ᵥ v) = U.det * pairing e A v := by
  unfold pairing
  simp_rw [← sum_weight e U A v, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_prod_mul_detTensor' U g]

/-- Conjugating by a rotation rotates the remaining free index. -/
theorem vector_mul (U A : Matrix n n ℂ) (hU : U * Uᵀ = 1) (hd : U.det = 1) :
    vector e (U * A * Uᵀ) = U *ᵥ vector e A := by
  funext i
  have h := pairing_mul e U A (Uᵀ *ᵥ Pi.single i 1)
  rw [mulVec_mulVec, hU, one_mulVec, hd, one_mul, pairing_eq_dotProduct, pairing_eq_dotProduct,
    mulVec_transpose, ← dotProduct_mulVec] at h
  simpa using h

end Matrix.OddDeterminant

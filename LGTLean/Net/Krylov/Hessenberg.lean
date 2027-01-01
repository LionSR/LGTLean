/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.Krylov.PolynomialFamily
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# A cyclic leading term and a test for simplicity

A matrix with no entries below the first subdiagonal and no zeros on that
subdiagonal has a cyclic first vector. Applied to a transposed matrix,
cyclicity means that an eigenvector is determined by one coordinate. These
two tests can move to QICLean with the polynomial family interface once it
has settled.
-/

open Matrix Finset
noncomputable section

namespace ManyBody.Krylov

variable {K : Type*} [Field K] {n : ℕ} {N : Matrix (Fin n) (Fin n) K}

/-- An unreduced upper Hessenberg matrix has a cyclic first vector. -/
theorem det_powerTable_ne_zero [NeZero n]
    (hz : ∀ i j : Fin n, j.val + 1 < i.val → N i j = 0)
    (hp : ∀ i j : Fin n, j.val + 1 = i.val → N i j ≠ 0) :
    (powerTable N 0).det ≠ 0 := by
  have he (k : ℕ) (i : Fin n) : (k < i.val → (N ^ k) i 0 = 0) ∧
      (k = i.val → (N ^ k) i 0 ≠ 0) := by
    induction k generalizing i with
    | zero =>
      simp only [pow_zero, Matrix.one_apply]
      constructor
      · intro hi
        exact ite_eq_right fun he ↦ hi.ne' ((congrArg Fin.val he).trans (Fin.val_zero n))
      · intro hi
        rw [ite_eq_left (show i = 0 from Fin.ext (hi.symm.trans (Fin.val_zero n).symm))]
        exact one_ne_zero
    | succ k ih =>
      rw [pow_succ', Matrix.mul_apply]
      constructor
      · intro hi
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rcases le_or_gt j.val k with hj | hj
        · rw [hz _ _ (by omega), zero_mul]
        · rw [(ih j).1 hj, mul_zero]
      · intro hi
        let l : Fin n := ⟨k, by omega⟩
        rw [sum_eq_single_of_mem l (mem_univ _)]
        · exact mul_ne_zero (hp _ _ hi) ((ih l).2 rfl)
        · intro j _ hj
          have hne : j.val ≠ k := fun h ↦ hj (Fin.ext h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [hz _ _ (by omega), zero_mul]
          · rw [(ih j).1 hgt, mul_zero]
  have ht : (powerTable N 0).IsUpperTriangular := fun i j hij ↦ (he j.val i).1 hij
  rw [Matrix.det_of_isUpperTriangular ht]
  exact prod_ne_zero_iff.mpr fun i _ ↦ (he i.val i).2 rfl

/-- One seed in the transpose detects every nonzero eigenvector. -/
theorem eq_zero_of_powerTable {r : Fin n} (h : (powerTable Nᵀ r).det ≠ 0)
    {v : Fin n → K} {μ : K} (he : N *ᵥ v = μ • v) (hv : v r = 0) : v = 0 := by
  have hp (k : ℕ) : N ^ k *ᵥ v = μ ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, he, smul_smul, pow_succ]
  have hm : (powerTable Nᵀ r)ᵀ *ᵥ v = 0 := by
    funext i
    have hi := congrFun (hp i.val) r
    rw [Pi.smul_apply, hv, smul_zero] at hi
    simpa only [Matrix.mulVec, dotProduct, powerTable, Matrix.transpose_apply,
      Matrix.of_apply, ← Matrix.transpose_pow, Pi.zero_apply] using hi
  by_contra hn
  exact h ((Matrix.det_transpose _).symm.trans (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hn, hm⟩))

end ManyBody.Krylov

end

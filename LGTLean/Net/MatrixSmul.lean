/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Matrix.Mul

/-!
# Matrices acting on families of vectors

A matrix `A` sends a family `F` of vectors of a module to the family `i ↦ Σ_j A_{ij} • F_j`: a
change of basis of the multiplet of operators, or of the physical index of a tensor. Composition is
the product of matrices (`Matrix.sum_smul_sum_smul`).

This file mentions no gauge theory and belongs in QICLean. It moves there together with
`ManyBody.LocalNet`.
-/

namespace Matrix

variable {l m n R M : Type*} [Fintype m] [Fintype n] [Semiring R] [AddCommMonoid M] [Module R M]

/-- Acting on a family of vectors with `B` and then with `A` is acting with `A B`. -/
theorem sum_smul_sum_smul (A : Matrix l m R) (B : Matrix m n R) (F : n → M) (i : l) :
    ∑ j, A i j • ∑ k, B j k • F k = ∑ k, (A * B) i k • F k := by
  simp only [Finset.smul_sum, smul_smul, mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

end Matrix

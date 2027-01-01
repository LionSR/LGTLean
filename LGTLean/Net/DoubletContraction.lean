/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Module

/-!
# Contractions of multiplets that commute with a generator

Let `G` move past the operators `X_k` as `G X_k = X_k G + Σ_i M_{ik} X_i` (a multiplet of the
matrix `M`) or as `G X_k = X_k G - Σ_i M_{ki} X_i` (a dual multiplet). Then `G` commutes with
the contraction `Σ_k X_k Y_k` of a multiplet with a dual one, and, for two components and a
traceless matrix, with the antisymmetric contraction `X_0 Y_1 - X_1 Y_0` of two multiplets or of
two dual ones.
These are the infinitesimal invariants of `GL(n)` and `SL(2)` in products of two multiplets.

The algebra is a semiring, and the minus sign is written `(-1) •`, so that the statements apply
to endomorphisms of modules whose additive structure is given only as a monoid.
The statements mention no gauge theory; they belong in QICLean.

## Main results

* `LGT.commute_sum_mul_dual`, `LGT.commute_sum_dual_mul` — the contraction of a multiplet and
  a dual one.
* `LGT.commute_antisymm`, `LGT.commute_antisymm_dual` — the antisymmetric contraction.
-/

namespace LGT

variable {𝕜 A n : Type*} [CommRing 𝕜] [Semiring A] [Algebra 𝕜 A] {G : A}

section Contraction

variable [Fintype n] {X Y : n → A} {M : Matrix n n 𝕜}

/-- The contraction of a dual multiplet with a multiplet commutes with the generator. -/
theorem commute_sum_dual_mul (hX : ∀ k, G * X k = X k * G + ∑ i, (-M k i) • X i)
    (hY : ∀ k, G * Y k = Y k * G + ∑ i, M i k • Y i) : Commute G (∑ k, X k * Y k) := by
  have h (k : n) : G * (X k * Y k) =
      X k * Y k * G + (∑ i, M i k • (X k * Y i) + ∑ i, (-M k i) • (X i * Y k)) := by
    rw [← mul_assoc, hX, add_mul, mul_assoc, hY, mul_add, add_assoc, ← mul_assoc, Finset.mul_sum,
      Finset.sum_mul]
    simp only [mul_smul_comm, smul_mul_assoc]
  rw [commute_iff_eq, Finset.mul_sum, Finset.sum_mul]
  simp only [h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k i ↦ (-M k i) • (X i * Y k)), ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← add_smul, add_neg_cancel, zero_smul,
    Finset.sum_const_zero, add_zero]

/-- The contraction of a multiplet with a dual multiplet commutes with the generator. -/
theorem commute_sum_mul_dual (hX : ∀ k, G * X k = X k * G + ∑ i, M i k • X i)
    (hY : ∀ k, G * Y k = Y k * G + ∑ i, (-M k i) • Y i) : Commute G (∑ k, X k * Y k) :=
  commute_sum_dual_mul (M := -M.transpose) (by simpa using hX) (by simpa using hY)

end Contraction

section Antisymmetric

variable {X Y : Fin 2 → A} {M : Matrix (Fin 2) (Fin 2) 𝕜}

/-- The antisymmetric contraction of two doublets commutes with a traceless generator. -/
theorem commute_antisymm (hM : M 1 1 = -M 0 0)
    (hX : ∀ k, G * X k = X k * G + ∑ i, M i k • X i)
    (hY : ∀ k, G * Y k = Y k * G + ∑ i, M i k • Y i) :
    Commute G (X 0 * Y 1 + (-1 : 𝕜) • (X 1 * Y 0)) := by
  have h (k l : Fin 2) : G * (X k * Y l) =
      X k * Y l * G + (X k * ∑ i, M i l • Y i + (∑ i, M i k • X i) * Y l) := by
    rw [← mul_assoc, hX, add_mul, mul_assoc, hY]
    simp only [mul_add, mul_assoc, add_assoc]
  rw [commute_iff_eq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  simp only [h, Fin.sum_univ_two, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hM]
  module

/-- The antisymmetric contraction of two dual doublets commutes with a traceless generator. -/
theorem commute_antisymm_dual (hM : M 1 1 = -M 0 0)
    (hX : ∀ k, G * X k = X k * G + ∑ i, (-M k i) • X i)
    (hY : ∀ k, G * Y k = Y k * G + ∑ i, (-M k i) • Y i) :
    Commute G (X 0 * Y 1 + (-1 : 𝕜) • (X 1 * Y 0)) :=
  commute_antisymm (M := -M.transpose) (by simp [hM]) (by simpa using hX) (by simpa using hY)

end Antisymmetric

end LGT

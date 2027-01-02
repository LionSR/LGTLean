/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.Maximum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Positivity of the inverse of an irreducible Z-matrix with positive real eigenvalues

Let `A` be a nonempty real square matrix with nonpositive off-diagonal entries, irreducible
(`ConnectedZ A`), and suppose that all its real eigenvalues are positive (`PositiveRoots A`). Then
`A` is invertible and all entries of `A⁻¹` are strictly positive. The matrix need not be symmetric,
and nothing is assumed about its complex eigenvalues.

For a large number `s` the matrix `s - A` is nonnegative. By the Perron–Frobenius theorem its
spectral radius is an eigenvalue with a nonnegative eigenvector `v`. This `v` is an eigenvector of
`A` with positive eigenvalue and is strictly positive, so that the maximum principle applies. The
Perron–Frobenius theorem enters as the hypothesis `PerronFor ι`, in order to keep this file
independent of its proof.

## Main definitions

* `ManyBody.InversePositive.PositiveRoots`, `ManyBody.InversePositive.PerronFor`.

## Main results

* `ManyBody.InversePositive.ConnectedZ.inv_pos`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

/-- The statement of the Perron–Frobenius theorem used here, for the index set `ι`: every
nonnegative real matrix `M` has an eigenvalue `ρ` with a nonzero nonnegative eigenvector `v`, all
real eigenvalues of `M` have absolute value at most `ρ`, and if `M` and `v` are strictly positive
then the eigenspace at `ρ` is spanned by `v`. -/
def PerronFor (ι : Type*) [Fintype ι] :=
  ∀ M : Matrix ι ι ℝ, (∀ i j, 0 ≤ M i j) →
    ∃ (ρ : ℝ) (v : ι → ℝ), v ≠ 0 ∧ 0 ≤ v ∧ M *ᵥ v = ρ • v ∧
      (∀ (r : ℝ) (w : ι → ℝ), w ≠ 0 → M *ᵥ w = r • w → |r| ≤ ρ) ∧
      ((∀ i j, 0 < M i j) → (∀ i, 0 < v i) →
        ∀ w : ι → ℝ, M *ᵥ w = ρ • w → ∃ t : ℝ, w = t • v)

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {x y : ι → ℝ}

/-- All real eigenvalues of `A` are positive. -/
def PositiveRoots (A : Matrix ι ι ℝ) :=
  ∀ (r : ℝ) (v : ι → ℝ), v ≠ 0 → A *ᵥ v = r • v → 0 < r

variable [DecidableEq ι]

/-- A matrix whose real eigenvalues are all positive is invertible. -/
theorem PositiveRoots.unit (ha : PositiveRoots A) : IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro he
  obtain ⟨v, hv, hv'⟩ := exists_mulVec_eq_zero_iff.mpr he
  exact (lt_irrefl _ (ha 0 v hv (by rw [zero_smul, hv'])))

variable [Nonempty ι]

omit [DecidableEq ι] in
/-- An irreducible Z-matrix with positive real eigenvalues maps some strictly positive vector to a
strictly positive one. -/
theorem ConnectedZ.positive_vector (h : ConnectedZ A) (hp : PositiveRoots A)
    (pf : PerronFor ι) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ ∀ i, 0 < (A *ᵥ v) i := by
  classical
  obtain ⟨k, hk⟩ := Finite.exists_max fun i ↦ A i i
  let N := A k k • (1 : Matrix ι ι ℝ) - A
  have hn : ∀ i j, 0 ≤ N i j := by
    intro i j
    rw [show N = _ - A from rfl, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, sub_nonneg]
    split
    next hij => subst j; rw [mul_one]; exact hk i
    next hij => rw [mul_zero]; exact h.off i j hij
  obtain ⟨r, v, hv, hv₀, hv', -⟩ := pf N hn
  have he : A *ᵥ v = (A k k - r) • v := by
    rw [show N = _ - A from rfl, sub_mulVec, smul_mulVec, one_mulVec] at hv'
    rw [sub_smul, ← hv', sub_sub_cancel]
  have hvp : ∀ i, 0 < v i :=
    h.strong hv₀ hv fun i hi ↦ by rw [he, Pi.smul_apply, hi, smul_zero]
  refine ⟨v, hvp, fun i ↦ ?_⟩
  rw [he, Pi.smul_apply, smul_eq_mul]
  exact mul_pos (hp _ v hv he) (hvp i)

/-- The inverse of an irreducible Z-matrix with positive real eigenvalues has strictly positive
entries, given the Perron–Frobenius theorem `PerronFor ι`. -/
theorem ConnectedZ.inv_pos (h : ConnectedZ A) (hp : PositiveRoots A)
    (pf : PerronFor ι) : ∀ i j, 0 < A⁻¹ i j := by
  obtain ⟨v, hv, hv'⟩ := h.positive_vector hp pf
  intro i j
  let w : ι → ℝ := Pi.single j 1
  have hw : 0 ≤ w := Pi.single_nonneg.mpr zero_le_one
  have he : A *ᵥ A⁻¹ *ᵥ w = w := by rw [mulVec_mulVec, mul_nonsing_inv _ hp.unit, one_mulVec]
  have hn : A⁻¹ *ᵥ w ≠ 0 := by
    intro hz
    rw [hz, mulVec_zero] at he
    have := congrFun he j
    simp [w] at this
  have hu := he.symm ▸ hw
  have hi := h.strong (h.maximum hv hv' hu) hn (fun k _ ↦ hu k) i
  rw [show w = Pi.single j 1 from rfl, mulVec_single_one] at hi
  exact hi

end ManyBody.InversePositive

end

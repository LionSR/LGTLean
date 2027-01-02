/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.Maximum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Strict positivity of the inverse

The only spectral input for the sign test is that every *real*
eigenvalue is positive. Eigenvalues are taken in the given basis.
The Perron input is supplied by QICLean, separately from this algebraic
part so that the latter stays independent of the fixed point library.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

/-- The part of Perron–Frobenius we use, isolated for import control. -/
def PerronFor (ι : Type*) [Fintype ι] :=
  ∀ M : Matrix ι ι ℝ, (∀ i j, 0 ≤ M i j) →
    ∃ (ρ : ℝ) (v : ι → ℝ), v ≠ 0 ∧ 0 ≤ v ∧ M *ᵥ v = ρ • v ∧
      (∀ (r : ℝ) (w : ι → ℝ), w ≠ 0 → M *ᵥ w = r • w → |r| ≤ ρ) ∧
      ((∀ i j, 0 < M i j) → (∀ i, 0 < v i) →
        ∀ w : ι → ℝ, M *ᵥ w = ρ • w → ∃ t : ℝ, w = t • v)

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {x y : ι → ℝ}

/-- Positivity only on real eigenpairs, allowing nonsymmetric matrices. -/
def PositiveRoots (A : Matrix ι ι ℝ) :=
  ∀ (r : ℝ) (v : ι → ℝ), v ≠ 0 → A *ᵥ v = r • v → 0 < r

variable [DecidableEq ι]

theorem PositiveRoots.unit (ha : PositiveRoots A) : IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro he
  obtain ⟨v, hv, hv'⟩ := exists_mulVec_eq_zero_iff.mpr he
  exact (lt_irrefl _ (ha 0 v hv (by rw [zero_smul, hv'])))

variable [Nonempty ι]

omit [DecidableEq ι] in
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

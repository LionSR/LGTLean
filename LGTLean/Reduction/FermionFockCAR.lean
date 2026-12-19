/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FermionOneParticle
import LGTLean.Realization.FermionFockBasis
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The Fock space of fermions as a Hilbert space

The Fock space `Λ(ℂⁿ)` of `LGT.FermionFock` carries no inner product. In its occupation basis
`|s⟩`, `s ⊆ n` (`LGT.FermionFock.basis`), the matrix of `c†_a` is the conjugate transpose of the
matrix of `c_a` (`LGT.FermionFock.basisConj_cdag_single_apply`). Declaring the occupation basis
orthonormal therefore makes `c†_a` the adjoint of `c_a`: on `ℓ²(2ⁿ) = EuclideanSpace ℂ (Finset n)`
the matrices of the modes satisfy the canonical anticommutation relations together with the
adjointness, and form a family of fermionic modes `LGT.CARFamily` in the sense of
`LGTLean.Reduction.FermionOneParticle`.

The modes are stated on `ℓ²(2ⁿ × κ)`, the Fock space tensored with a finite-dimensional space
`ℂ^κ` of other degrees of freedom (the gauge field on the links), acting there as `M ⊗ 1`. An
operator `1 ⊗ W` of the other factor commutes with every mode.

This file states no gauge theory: it is the second quantization of `n` modes as a Hilbert space.
It belongs with the many-body layers of QICLean, beside the fermionic modes of
`LGT.CARFamily`, and is stated here while that interface is settled.

Sources: the fermions of the loop method, Zohar, Cirac and Reznik, arXiv:1303.5040v3
(`Gauge.tex`), lines 1042–1056 (two species of fermions with the canonical anticommutation
relations); the occupation basis of fermions with colours, arXiv:1607.08121, lines 180–205 and
410–418.

## Main definitions

* `LGT.FermionFock.kronOne`, `LGT.FermionFock.oneKron` — the operators `A ⊗ 1` and `1 ⊗ W` on
  `ℓ²(m × κ)` of matrices.
* `LGT.FermionFock.occMatrix` — an operator of `Λ(ℂⁿ)` as a matrix in the occupation basis.
* `LGT.FermionFock.hilbertCAR` — the modes `c_a ⊗ 1` on `ℓ²(2ⁿ × κ)`.

## Main results

* `LGT.FermionFock.occMatrix_cdag` — the matrix of `c†_a` is the conjugate transpose of that of
  `c_a`.
* `LGT.FermionFock.occMatrix_number`, `LGT.FermionFock.hilbertCAR_number_apply` — the
  occupations are diagonal, `n_a u (S, k) = [a ∈ S] u (S, k)`.
* `LGT.FermionFock.commute_oneKron_hilbertCAR_c`,
  `LGT.FermionFock.commute_oneKron_hilbertCAR_cdag` — the operators `1 ⊗ W` commute with the
  modes.
-/

open Matrix
open scoped InnerProductSpace Kronecker

noncomputable section

namespace LGT

namespace FermionFock

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The operator of a matrix on `ℓ²(m)` and the operator of its conjugate transpose are
adjoint. -/
theorem inner_toLpLin (A : Matrix m m ℂ) (u w : EuclideanSpace ℂ m) :
    ⟪toLpLinAlgEquiv 2 A u, w⟫_ℂ = ⟪u, toLpLinAlgEquiv 2 Aᴴ w⟫_ℂ := by
  change ⟪toEuclideanLin A u, w⟫_ℂ = ⟪u, toEuclideanLin Aᴴ w⟫_ℂ
  rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

variable {n : Type*} [Fintype n] [LinearOrder n]

variable (n) in
/-- **An operator of the Fock space as a matrix** in the occupation basis
`LGT.FermionFock.basis`. Source: arXiv:1607.08121, lines 180–205. -/
def occMatrix : Module.End ℂ (Fock n) ≃ₐ[ℂ] Matrix (Finset n) (Finset n) ℂ :=
  LinearMap.toMatrixAlgEquiv (basis n)

/-- **The matrix of `c†_a` is the conjugate transpose of the matrix of `c_a`**: the occupation
basis is orthonormal for an inner product making `c†_a` the adjoint of `c_a`. Source:
arXiv:1607.08121, lines 410–418. -/
theorem occMatrix_cdag (a : n) : occMatrix n (cdag a) = (occMatrix n (c a))ᴴ := by
  ext o o'
  have h := basisConj_cdag_single_apply a o o'
  rw [basisConj_single, basisConj_single, one_smul, one_smul] at h
  rw [occMatrix, conjTranspose_apply, LinearMap.toMatrixAlgEquiv_apply,
    LinearMap.toMatrixAlgEquiv_apply, h]

variable (m) (κ : Type*) [Fintype κ] [DecidableEq κ]

/-- The operator `A ⊗ 1` on `ℓ²(m × κ)` of a matrix `A` on `ℓ²(m)`. -/
def kronOne : Matrix m m ℂ →ₐ[ℂ] Module.End ℂ (EuclideanSpace ℂ (m × κ)) :=
  (toLpLinAlgEquiv 2).toAlgHom.comp
    { toFun := fun A ↦ A ⊗ₖ (1 : Matrix κ κ ℂ)
      map_one' := one_kronecker_one
      map_mul' := fun A B ↦ by rw [← mul_kronecker_mul, mul_one]
      map_zero' := zero_kronecker _
      map_add' := fun A B ↦ add_kronecker _ _ _
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_kronecker,
          one_kronecker_one] }

/-- The operator `1 ⊗ W` on `ℓ²(m × κ)` of a matrix `W` on `ℓ²(κ)`. -/
def oneKron : Matrix κ κ ℂ →ₐ[ℂ] Module.End ℂ (EuclideanSpace ℂ (m × κ)) :=
  (toLpLinAlgEquiv 2).toAlgHom.comp
    { toFun := fun W ↦ (1 : Matrix m m ℂ) ⊗ₖ W
      map_one' := one_kronecker_one
      map_mul' := fun A B ↦ by rw [← mul_kronecker_mul, mul_one]
      map_zero' := kronecker_zero _
      map_add' := fun A B ↦ kronecker_add _ _ _
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, kronecker_smul,
          one_kronecker_one] }

variable {m κ}

theorem kronOne_apply (A : Matrix m m ℂ) : kronOne m κ A = toLpLinAlgEquiv 2 (A ⊗ₖ 1) :=
  rfl

theorem oneKron_apply (W : Matrix κ κ ℂ) : oneKron m κ W = toLpLinAlgEquiv 2 (1 ⊗ₖ W) :=
  rfl

/-- `A ⊗ 1` and `Aᴴ ⊗ 1` are adjoint. -/
theorem inner_kronOne (A : Matrix m m ℂ) (u w : EuclideanSpace ℂ (m × κ)) :
    ⟪kronOne m κ A u, w⟫_ℂ = ⟪u, kronOne m κ Aᴴ w⟫_ℂ := by
  rw [kronOne_apply, kronOne_apply, inner_toLpLin, conjTranspose_kronecker, conjTranspose_one]

/-- `1 ⊗ W` and `1 ⊗ Wᴴ` are adjoint. -/
theorem inner_oneKron (W : Matrix κ κ ℂ) (u w : EuclideanSpace ℂ (m × κ)) :
    ⟪oneKron m κ W u, w⟫_ℂ = ⟪u, oneKron m κ Wᴴ w⟫_ℂ := by
  rw [oneKron_apply, oneKron_apply, inner_toLpLin, conjTranspose_kronecker, conjTranspose_one]

/-- **The two tensor factors commute**: `A ⊗ 1` commutes with `1 ⊗ W`. -/
theorem commute_kronOne_oneKron (A : Matrix m m ℂ) (W : Matrix κ κ ℂ) :
    Commute (kronOne m κ A) (oneKron m κ W) := by
  rw [kronOne_apply, oneKron_apply, Commute, SemiconjBy, ← map_mul, ← map_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul]

/-- The coordinates of `diag(d) ⊗ 1`: `(diag(d) ⊗ 1) u (i, k) = d i u (i, k)`. -/
theorem kronOne_diagonal_apply (d : m → ℂ) (u : EuclideanSpace ℂ (m × κ)) (p : m × κ) :
    kronOne m κ (diagonal d) u p = d p.1 * u p := by
  rw [kronOne_apply, ← diagonal_one, diagonal_kronecker_diagonal]
  change (toLpLin 2 2 (diagonal _) u) p = _
  rw [toLpLin_apply, PiLp.toLp_apply, mulVec_diagonal, mul_one]

/-- The coordinates of `1 ⊗ W`: `(1 ⊗ W) u (i, k) = Σ_l W_{kl} u (i, l)`. -/
theorem oneKron_apply_apply (W : Matrix κ κ ℂ) (u : EuclideanSpace ℂ (m × κ)) (p : m × κ) :
    oneKron m κ W u p = ∑ l, W p.2 l * u (p.1, l) := by
  rw [oneKron_apply]
  change (toLpLin 2 2 _ u) p = _
  rw [toLpLin_apply, PiLp.toLp_apply, mulVec, dotProduct, Fintype.sum_prod_type,
    Finset.sum_eq_single p.1]
  · simp
  · intro i _ hi
    simp [one_apply, Ne.symm hi]
  · simp

/-- **The occupation `n_a` is diagonal in the occupation basis**: `1` on the sets containing
`a`. -/
theorem occMatrix_number (a : n) :
    occMatrix n (number a) = diagonal fun S ↦ if a ∈ S then 1 else 0 := by
  ext S S'
  rw [occMatrix, LinearMap.toMatrixAlgEquiv_apply, number_basis, diagonal_apply]
  by_cases h : S = S'
  · subst h
    by_cases ha : a ∈ S <;> simp [ha]
  · by_cases ha : a ∈ S' <;> simp [ha, h]

variable (n κ)

/-- **The fermionic modes on a Hilbert space**: `c_a ⊗ 1` and `c†_a ⊗ 1` on `ℓ²(2ⁿ × κ)`, the
Fock space `Λ(ℂⁿ)` with its occupation basis declared orthonormal, tensored with `ℂ^κ`. Source:
arXiv:1303.5040v3, lines 1042–1056; arXiv:1607.08121, lines 180–205 and 410–418. -/
def hilbertCAR : CARFamily n (EuclideanSpace ℂ (Finset n × κ)) where
  c a := kronOne (Finset n) κ (occMatrix n (c a))
  cdag a := kronOne (Finset n) κ (occMatrix n (cdag a))
  inner_c a u w := by rw [inner_kronOne, ← occMatrix_cdag]
  c_c a b := by simp only [← map_mul, ← map_add, FermionFock.c_c, map_zero]
  c_cdag a b := by
    simp only [← map_mul, ← map_add, FermionFock.c_cdag]
    split_ifs <;> simp

variable {n κ}

theorem hilbertCAR_c (a : n) : (hilbertCAR n κ).c a = kronOne (Finset n) κ (occMatrix n (c a)) :=
  rfl

theorem hilbertCAR_cdag (a : n) :
    (hilbertCAR n κ).cdag a = kronOne (Finset n) κ (occMatrix n (cdag a)) :=
  rfl

/-- **The occupations on the Hilbert space are diagonal**:
`n_a u (S, k) = [a ∈ S] u (S, k)`. -/
theorem hilbertCAR_number_apply (a : n) (u : EuclideanSpace ℂ (Finset n × κ))
    (p : Finset n × κ) :
    (hilbertCAR n κ).number a u p = (if a ∈ p.1 then 1 else 0) * u p := by
  rw [CARFamily.number, hilbertCAR_c, hilbertCAR_cdag, ← map_mul, ← map_mul,
    show cdag a * c a = number a from rfl, occMatrix_number, kronOne_diagonal_apply]

/-- An operator `1 ⊗ W` commutes with the modes `c_a ⊗ 1`. -/
theorem commute_oneKron_hilbertCAR_c (W : Matrix κ κ ℂ) (a : n) :
    Commute (oneKron (Finset n) κ W) ((hilbertCAR n κ).c a) :=
  (commute_kronOne_oneKron _ W).symm

/-- An operator `1 ⊗ W` commutes with the modes `c†_a ⊗ 1`. -/
theorem commute_oneKron_hilbertCAR_cdag (W : Matrix κ κ ℂ) (a : n) :
    Commute (oneKron (Finset n) κ W) ((hilbertCAR n κ).cdag a) :=
  (commute_kronOne_oneKron _ W).symm

end FermionFock

end LGT

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxTruncation
import LGTLean.Realization.FermionCharge
import LGTLean.Realization.SU2ClebschGordan
import LGTLean.Realization.SU2Fermion
import LGTLean.Realization.SU2Generators

/-!
# The generators of `SU(2)` as Gauss-law generators, and the third component in the spin basis

The left and right generators `L_a`, `R_a` of the untruncated `SU(2)` link in the representation
basis (`LGT.SU2Irreps.leftGen`, `LGT.SU2Irreps.rightGen`) satisfy the infinitesimal form of the
transformation law also with the reverse link variable: they are electric fields of `T_a = σ_a / 2`
in the sense of the Gauss law (`LGT.SU2Irreps.isGenerator_normCoupling`). So the operators
`Σ_{e out of v} L_a(e) + Σ_{e into v} R_a(e) + ψ†_v T_a ψ_v` commute with all Wilson loops and
gauge-invariant hopping terms, by the theorems of `LGTLean.Gauge.GaussGenerator`.

The generators with `a = 2`, that is of `T_z = σ_z / 2`, are diagonal in the states `|j m n⟩` of the
link and in the occupation basis of the fermions. On the state with the label `(k, a, b)`,
`k = 2 j`, `0 ≤ a, b ≤ k`, their values are `L_z = a - k / 2` and `R_z = k / 2 - b`, and the charge
`ψ† T_z ψ` is `1 / 2` and `-1 / 2` on the two one-particle states and zero otherwise.

Source: Zohar and Burrello, arXiv:1409.3085v2, `generators` (lines 122–128) for the relations with
the link variable and `NAcharge` (lines 322–324) for the charge.

## Main definitions

* `LGT.SU2Irreps.leftWeight`, `LGT.SU2Irreps.rightWeight`, `LGT.SU2Irreps.colourWeight` — twice the
  values of the third components, integers.

## Main results

* `LGT.SU2Irreps.isGenerator_normCoupling`.
* `LGT.SU2Irreps.leftGen_two_linkBasis`, `LGT.SU2Irreps.rightGen_two_linkBasis`,
  `LGT.SU2Irreps.oneBody_two_siteBasis`.
-/

open Matrix MvPolynomial

noncomputable section

namespace LGT

namespace SU2Irreps

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1)

/-- **The left and right generators of the `SU(2)` link are the electric fields of `T_a`**, also for
the reverse link variable. Source: arXiv:1409.3085v2, `generators`, lines 122–128. -/
theorem isGenerator_normCoupling (a : Fin 3) :
    (normCoupling D hD).gaugeLink.IsGenerator (spinGen 1 a) (leftGen ⊤ a) (rightGen ⊤ a) := by
  have h11 : spinGen 1 a 1 1 = -spinGen 1 a 0 0 := by
    have := trace_half_pauli a
    rw [← spinGen_one, Matrix.trace_fin_two] at this
    linear_combination this
  have hL : ∀ i j, leftGen ⊤ a * (normCoupling D hD).U i j =
      (normCoupling D hD).U i j * leftGen ⊤ a -
        ∑ k, spinGen 1 a i k • (normCoupling D hD).U k j := fun i j ↦ by
    rw [sub_eq_add_neg, ← leftGen_comm_U hD a i j]
    abel
  have hR : ∀ i j, rightGen ⊤ a * (normCoupling D hD).U i j =
      (normCoupling D hD).U i j * rightGen ⊤ a +
        ∑ k, spinGen 1 a k j • (normCoupling D hD).U i k := fun i j ↦ by
    rw [← rightGen_comm_U hD a i j]
    abel
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext1 i j
    rw [adMatrix_apply, Matrix.neg_apply, Matrix.mul_apply]
    simp only [liftMatrix_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact leftGen_comm_U hD a i j
  · ext1 i j
    rw [adMatrix_apply, Matrix.mul_apply]
    simp only [liftMatrix_apply, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    exact rightGen_comm_U hD a i j
  · ext1 i j
    change leftGen ⊤ a * (normCoupling D hD).Urev i j - (normCoupling D hD).Urev i j *
      leftGen ⊤ a = _
    rw [Matrix.mul_apply]
    change _ = ∑ k, (normCoupling D hD).Urev i k * _
    simp only [liftMatrix_apply, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
      normCoupling_Urev, Finset.mul_sum, Finset.sum_mul, hL, smul_mul_assoc]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, h11, eps_apply_zero_zero, eps_apply_one_one,
        eps_apply_zero_one, eps_apply_one_zero] <;> module
  · ext1 i j
    change rightGen ⊤ a * (normCoupling D hD).Urev i j - (normCoupling D hD).Urev i j *
      rightGen ⊤ a = -(_ : Matrix (Fin 2) (Fin 2) _) i j
    rw [Matrix.mul_apply]
    change _ = -∑ k, _ * (normCoupling D hD).Urev k j
    simp only [liftMatrix_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      normCoupling_Urev, Finset.mul_sum, Finset.sum_mul, hR, mul_smul_comm]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, h11, eps_apply_zero_zero, eps_apply_one_one,
        eps_apply_zero_one, eps_apply_one_zero]

/-! ### The third component -/

/-- Twice the left third component `L_z` of the state `|j m n⟩`. -/
def leftWeight (k : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) : ℤ := 2 * (k.2.1 : ℕ) - k.1

/-- Twice the right third component `R_z` of the state `|j m n⟩`. -/
def rightWeight (k : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) : ℤ := k.1 - 2 * (k.2.2 : ℕ)

/-- Twice the third component of the colour charge of an occupation state. -/
def colourWeight : Unit ⊕ Fin 2 ⊕ Unit → ℤ :=
  Sum.elim 0 (Sum.elim (fun a ↦ if a = 0 then 1 else -1) 0)

/-- The third generator is diagonal on the monomials of degree `k`. -/
theorem spinGen_two (k : ℕ) :
    spinGen k 2 = Matrix.diagonal fun a : Fin (k + 1) ↦ ((k : ℂ) / 2 - (a : ℕ)) := by
  ext i j
  have h1 : dsubst ((1 / 2 : ℂ) • SpinCover.pauli 2)ᵀ (mono k j) =
      ((k : ℂ) / 2 - (j : ℕ)) • mono k j := by
    have h2 : (((k - (j : ℕ) : ℕ)) : ℂ) = k - (j : ℕ) := Nat.cast_sub (Nat.lt_succ_iff.1 j.isLt)
    have h3 : ∀ i : Fin 2, (X i : Poly) * pderiv i (mono k j) = ((expo k j i : ℕ) : ℂ) • mono k j :=
      fun i ↦ by
        rw [mono, X_mul_pderiv_monomial, ← Nat.cast_smul_eq_nsmul ℂ]
    have h4 : ∀ i : Fin 2, linX ((1 / 2 : ℂ) • SpinCover.pauli 2)ᵀ i =
        (if i = 0 then (1 / 2 : ℂ) else -(1 / 2)) • X i := fun i ↦ by
      fin_cases i <;> simp [linX, Fin.sum_univ_two, SpinCover.pauli_two]
    rw [dsubst_apply, Fin.sum_univ_two, h4, h4, smul_mul_assoc, smul_mul_assoc, h3, h3,
      expo_apply_zero, expo_apply_one, h2]
    simp only [ite_true, one_ne_zero, ite_false]
    module
  rw [spinGen, drep, mat_apply, Derivation.coeFn_coe, h1, AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, smul_eq_mul, mono, coeff_monomial, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    simp
  · have h2 : expo k j ≠ expo k i := fun h2 ↦ h (Fin.ext (by
      rw [← expo_apply_one k i, ← h2, expo_apply_one]))
    rw [ite_eq_right (Ne.symm h2), ite_eq_right h, mul_zero]

/-- **`L_z` on the state `|j m n⟩`.** -/
theorem leftGen_two_linkBasis (k : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :
    leftGen ⊤ 2 (linkBasis k) = ((leftWeight k : ℂ) / 2) • linkBasis k := by
  rw [linkBasis_apply, leftGen, cutGen_top, RepBasis.leftGen_single, ← DFinsupp.single_smul]
  congr 1
  rw [spinGen_two, Matrix.diagonal_transpose, Matrix.neg_mul, Matrix.smul_single]
  ext i j
  rw [Matrix.neg_apply, Matrix.diagonal_mul, Matrix.single_apply, Matrix.single_apply]
  split_ifs with h
  · rw [← h.1, leftWeight, smul_eq_mul]
    push_cast
    ring
  · rw [mul_zero, neg_zero]

/-- **`R_z` on the state `|j m n⟩`.** -/
theorem rightGen_two_linkBasis (k : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :
    rightGen ⊤ 2 (linkBasis k) = ((rightWeight k : ℂ) / 2) • linkBasis k := by
  rw [linkBasis_apply, rightGen, cutGen_top, RepBasis.rightGen_single, ← DFinsupp.single_smul]
  congr 1
  rw [spinGen_two, Matrix.diagonal_transpose, Matrix.smul_single]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.single_apply, Matrix.single_apply]
  split_ifs with h
  · rw [← h.2, rightWeight, smul_eq_mul]
    push_cast
    ring
  · rw [zero_mul]

/-- **`ψ† T_z ψ` on the occupation states.** -/
theorem oneBody_two_siteBasis (x : Unit ⊕ Fin 2 ⊕ Unit) :
    FermionFock.oneBody (spinGen 1 2) (SU2Fermion.siteBasis x) =
      ((colourWeight x : ℂ) / 2) • SU2Fermion.siteBasis x := by
  have h : spinGen 1 2 = !![(1 / 2 : ℂ), 0; 0, -(1 / 2)] := by
    rw [spinGen_one, SpinCover.pauli_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h1 : ∀ q : Matrix (Fin 2) (Fin 2) ℂ, q = !![(1 / 2 : ℂ), 0; 0, -(1 / 2)] →
      ∀ y, FermionFock.oneBody q y = (1 / 2 : ℂ) • FermionFock.cdag 0 (FermionFock.c 0 y) -
        (1 / 2 : ℂ) • FermionFock.cdag 1 (FermionFock.c 1 y) := by
    rintro q rfl y
    simp [FermionFock.oneBody_apply, Fin.sum_univ_two, sub_eq_add_neg]
  rw [h1 _ h]
  rcases x with x | a | x
  · simp [colourWeight]
  · fin_cases a <;> simp [colourWeight]
    module
  · simp [colourWeight, Fin.sum_univ_two, SU2Half.ε]

end SU2Irreps

end LGT

end

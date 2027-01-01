/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SectorInvariance

/-!
# The cubic missing-label operator of a trivalent `SU(3)` vertex

The electric field of the leg `I` of the vertex is the matrix of operators
`E(I)_{ij} = A†_i(I) A_j(I) - B†_j(I) B_i(I)`. The cubic operator

  `X = tr E(1)E(1)E(2) + tr E(2)E(1)E(1) - tr E(1)E(2)E(2) - tr E(2)E(2)E(1)`

is the classical missing-label operator of the tensor product of two irreducible representations of
`SU(3)`: Pluhař, Smirnov and Tolstoy, *Clebsch–Gordan coefficients of SU(3) with simple symmetry
properties*, J. Phys. A 19 (1986) 21, as cited by Crampé, Poulain d'Andecy and Vinet,
arXiv:2110.03521v1, lines 292–350, where tridiagonal matrices for it are given and its
eigenvalues are shown to be distinct. This file defines it at the vertex and proves that it is
symmetric and preserves the harmonic polynomials and the ideal of the traces.

## Main definitions

* `LGT.SU3Vertex.electric` — the electric field `E(I)_{ij}`.
* `LGT.SU3Vertex.cubicOperator` — the operator `X`.

## Main results

* `LGT.SU3Vertex.electric_eq` — on harmonic polynomials the electric field is a derivation.
* `LGT.SU3Vertex.cubicOperator_eq` — `X` in terms of these derivations.
* `LGT.SU3Vertex.inner_cubicOperator` — `X` is symmetric.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT

namespace SU3Vertex

/-- **The electric field** `E(I)_{ij} = A†_i(I) A_j(I) - B†_j(I) B_i(I)`. -/
def electric (I i j : Fin 3) : Module.End ℂ Fock :=
  create false I i ∘ₗ annihilate false I j - create true I j ∘ₗ annihilate true I i

/-- The trace `tr E(I)E(J)E(K)`. -/
def electricTrace (I J K : Fin 3) : Module.End ℂ Fock :=
  ∑ k, ∑ i, ∑ j, electric I i j * (electric J j k * electric K k i)

/-- **The cubic operator**
`X = tr E(1)E(1)E(2) + tr E(2)E(1)E(1) - tr E(1)E(2)E(2) - tr E(2)E(2)E(1)`. -/
def cubicOperator : Module.End ℂ Fock :=
  electricTrace 0 0 1 + electricTrace 1 0 0 - electricTrace 0 1 1 - electricTrace 1 1 0

/-- The derivation `a†_i a_j - b†_j b_i` of the leg `I`. -/
def fieldDeriv (I i j : Fin 3) : Derivation ℂ Fock Fock :=
  (X (false, I, i) : Fock) • pderiv (false, I, j) - (X (true, I, j) : Fock) • pderiv (true, I, i)

theorem fieldDeriv_apply (I i j : Fin 3) (p : Fock) : fieldDeriv I i j p =
    X (false, I, i) * pderiv (false, I, j) p - X (true, I, j) * pderiv (true, I, i) p := rfl

/-- On harmonic polynomials the electric field is a derivation. -/
theorem electric_eq (I i j : Fin 3) {p : Fock} (hp : p ∈ harmonic) :
    electric I i j p = fieldDeriv I i j p := by
  simp only [electric, LinearMap.sub_apply, LinearMap.comp_apply]
  rw [annihilate_eq _ _ _ hp, annihilate_eq _ _ _ hp, create_apply, create_apply, Bool.not_false,
    Bool.not_true, pderiv_comm (true, I, i), fieldDeriv_apply]
  ring

theorem trace_fieldDeriv (J I i j : Fin 3) (p : Fock) :
    trace J (fieldDeriv I i j p) = fieldDeriv I i j (trace J p) := by
  have hd : ∀ m, trace J (pderiv m p) = pderiv m (trace J p) := fun m ↦ by
    rw [trace_apply, trace_apply]
    simp only [pderiv_comm _ m]
    rw [map_sum]
  rw [fieldDeriv_apply, fieldDeriv_apply, map_sub, trace_X_mul, trace_X_mul, hd, hd, Bool.not_false,
    Bool.not_true, pderiv_comm (true, I, i)]
  ring

theorem fieldDeriv_mem_harmonic (I i j : Fin 3) {p : Fock} (hp : p ∈ harmonic) :
    fieldDeriv I i j p ∈ harmonic :=
  mem_harmonic.mpr fun J ↦ by rw [trace_fieldDeriv, mem_harmonic.mp hp, map_zero]

theorem fieldDeriv_pair (I i j J : Fin 3) : fieldDeriv I i j (pair false J J) = 0 := by
  rw [fieldDeriv_apply, pderiv_pair, pair_comm, Bool.not_false]
  have h := pderiv_pair true J J I i
  rw [h]
  split_ifs with hJ
  · subst hJ
    rw [Bool.not_true]
    ring
  · ring

theorem fieldDeriv_mem_traceIdeal (I i j : Fin 3) {p : Fock} (hp : p ∈ traceIdeal) :
    fieldDeriv I i j p ∈ traceIdeal := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨J, rfl⟩ := hx
    rw [fieldDeriv_pair]
    exact zero_mem _
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul r x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz]
    exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx')

/-- The trace `tr E(I)E(J)E(K)` of the derivations. -/
def fieldTrace (I J K : Fin 3) (p : Fock) : Fock :=
  ∑ k, ∑ i, ∑ j, fieldDeriv I i j (fieldDeriv J j k (fieldDeriv K k i p))

/-- The cubic operator in terms of derivations. -/
def cubicField (p : Fock) : Fock :=
  fieldTrace 0 0 1 p + fieldTrace 1 0 0 p - fieldTrace 0 1 1 p - fieldTrace 1 1 0 p

theorem electricTrace_eq (I J K : Fin 3) {p : Fock} (hp : p ∈ harmonic) :
    electricTrace I J K p = fieldTrace I J K p := by
  simp only [electricTrace, fieldTrace, LinearMap.sum_apply, mul_apply_eq_comp]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 := fieldDeriv_mem_harmonic K k i hp
  rw [electric_eq _ _ _ hp, electric_eq _ _ _ h1,
    electric_eq _ _ _ (fieldDeriv_mem_harmonic J j k h1)]

/-- **The cubic operator on harmonic polynomials** in terms of derivations. -/
theorem cubicOperator_eq {p : Fock} (hp : p ∈ harmonic) : cubicOperator p = cubicField p := by
  simp only [cubicOperator, LinearMap.sub_apply, LinearMap.add_apply, electricTrace_eq _ _ _ hp,
    cubicField]

theorem fieldTrace_sub (I J K : Fin 3) (p q : Fock) :
    fieldTrace I J K (p - q) = fieldTrace I J K p - fieldTrace I J K q := by
  simp only [fieldTrace, map_sub, Finset.sum_sub_distrib]

theorem cubicField_sub (p q : Fock) : cubicField (p - q) = cubicField p - cubicField q := by
  simp only [cubicField, fieldTrace_sub]
  ring

theorem cubicField_mem_harmonic {p : Fock} (hp : p ∈ harmonic) : cubicField p ∈ harmonic := by
  have h : ∀ I J K, fieldTrace I J K p ∈ harmonic := fun I J K ↦
    sum_mem fun _ _ ↦ sum_mem fun _ _ ↦ sum_mem fun _ _ ↦ fieldDeriv_mem_harmonic _ _ _
      (fieldDeriv_mem_harmonic _ _ _ (fieldDeriv_mem_harmonic _ _ _ hp))
  exact sub_mem (sub_mem (add_mem (h _ _ _) (h _ _ _)) (h _ _ _)) (h _ _ _)

theorem cubicField_mem_traceIdeal {p : Fock} (hp : p ∈ traceIdeal) :
    cubicField p ∈ traceIdeal := by
  have h : ∀ I J K, fieldTrace I J K p ∈ traceIdeal := fun I J K ↦
    sum_mem fun _ _ ↦ sum_mem fun _ _ ↦ sum_mem fun _ _ ↦ fieldDeriv_mem_traceIdeal _ _ _
      (fieldDeriv_mem_traceIdeal _ _ _ (fieldDeriv_mem_traceIdeal _ _ _ hp))
  exact sub_mem (sub_mem (add_mem (h _ _ _) (h _ _ _)) (h _ _ _)) (h _ _ _)

/-! ### Symmetry -/

theorem inner_fieldDeriv (I i j : Fin 3) (p q : Fock) :
    ⟪fieldDeriv I i j p, q⟫_ℂ = ⟪p, fieldDeriv I j i q⟫_ℂ := by
  rw [fieldDeriv_apply, fieldDeriv_apply, inner_sub_left, inner_sub_right, inner_X_mul_left,
    inner_X_mul_left, inner_pderiv_left, inner_pderiv_left]

theorem inner_fieldTrace (I J K : Fin 3) (p q : Fock) :
    ⟪fieldTrace I J K p, q⟫_ℂ = ⟪p, fieldTrace K J I q⟫_ℂ := by
  simp only [fieldTrace, sum_inner, inner_sum, inner_fieldDeriv]
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

/-- **The cubic operator is symmetric** on harmonic polynomials. -/
theorem inner_cubicOperator {p q : Fock} (hp : p ∈ harmonic) (hq : q ∈ harmonic) :
    ⟪cubicOperator p, q⟫_ℂ = ⟪p, cubicOperator q⟫_ℂ := by
  rw [cubicOperator_eq hp, cubicOperator_eq hq, cubicField, cubicField]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_fieldTrace]
  ring

end SU3Vertex

end LGT

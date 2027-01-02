/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# A symmetry quotient retaining the full spectrum

An equitable partition usually captures only the spectrum on functions
constant on its cells. Suppose each orbit of the *original* symmetry
group has a representative forming a singleton cell of the partition.
A polynomial in the full matrix then vanishes exactly when it vanishes
on cell functions. In particular the minimal polynomial is unchanged.
A weighted diagonal formula also recovers every polynomial trace.

The argument works over any field. It belongs in QICLean.
-/

open Matrix Finset Polynomial

noncomputable section

namespace ManyBody

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] {K : Type*} [Field K]

/-- A partition with a marked point in every orbit. The point `r i` has a
singleton cell and is related to `i` by an actual matrix symmetry. -/
structure IsOrbitCompression (A : Matrix I I K) (B : Matrix J J K)
    (c : I → J) (r : I → I) : Prop where
  onto : Function.Surjective c
  sum : ∀ i k, ∑ j ∈ univ.filter (fun j ↦ c j = k), A i j = B (c i) k
  singleton : ∀ i j, c j = c (r i) → j = r i
  orbit : ∀ i, ∃ σ : Equiv.Perm I, σ i = r i ∧ ∀ j k, A (σ j) (σ k) = A j k

/-- Incidence matrix of a partition. -/
def cellMatrix (K : Type*) [Field K] (c : I → J) : Matrix I J K :=
  .of fun i j ↦ if c i = j then 1 else 0

/-- Number of original indices represented at a particular cell. -/
def cellWeight (c : I → J) (r : I → I) (j : J) : ℕ :=
  #{i | c (r i) = j}

namespace IsOrbitCompression

variable {A : Matrix I I K} {B : Matrix J J K} {c : I → J} {r : I → I}
    (h : IsOrbitCompression A B c r)

include h

theorem intertwine : A * cellMatrix K c = cellMatrix K c * B := by
  ext i k
  simp [Matrix.mul_apply, cellMatrix, ← sum_filter, h.sum]

theorem intertwine_pow [DecidableEq I] (n : ℕ) :
    A ^ n * cellMatrix K c = cellMatrix K c * B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Matrix.mul_assoc, h.intertwine, ← Matrix.mul_assoc, ih,
      Matrix.mul_assoc]

variable [DecidableEq I]

theorem intertwine_aeval (p : K[X]) :
    aeval A p * cellMatrix K c = cellMatrix K c * aeval B p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  | monomial n a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul,
      Matrix.mul_smul, h.intertwine_pow]

/-- Exact recovery of one entire column for each orbit. -/
theorem column (p : K[X]) (i j : I) :
    aeval A p j (r i) = aeval B p (c j) (c (r i)) := by
  have he := congrArg (fun M ↦ M j (c (r i))) (h.intertwine_aeval p)
  have hs (k) : c k = c (r i) ↔ k = r i := ⟨h.singleton i k, fun e ↦ congrArg c e⟩
  simpa [Matrix.mul_apply, cellMatrix, hs] using he

omit h in
theorem permute (p : K[X]) (σ : Equiv.Perm I)
    (hs : ∀ i j, A (σ i) (σ j) = A i j) (i j : I) :
    aeval A p (σ i) (σ j) = aeval A p i j := by
  let R := (Matrix.reindexAlgEquiv K K σ.symm).toAlgHom
  have he : R A = A := Matrix.ext hs
  have he' : R (aeval A p) = aeval A p := by rw [← aeval_algHom_apply, he]
  exact congrArg (fun M ↦ M i j) he'

/-- **Every annihilating polynomial is detected by the quotient**. -/
theorem aeval_eq_zero_iff (p : K[X]) : aeval A p = 0 ↔ aeval B p = 0 := by
  constructor
  · intro ha
    ext i j
    obtain ⟨k, rfl⟩ := h.onto i
    have he := h.intertwine_aeval p
    rw [ha, Matrix.zero_mul] at he
    simpa [Matrix.mul_apply, cellMatrix] using congrArg (fun M ↦ M k j) he.symm
  · intro hb
    ext i j
    obtain ⟨σ, he, hs⟩ := h.orbit j
    rw [← permute p σ hs i j, he, h.column, hb]
    rfl

theorem minpoly_eq [Nonempty I] [Nonempty J] : minpoly K A = minpoly K B := by
  refine Polynomial.eq_of_monic_of_associated (minpoly.monic (Matrix.isIntegral A))
    (minpoly.monic (Matrix.isIntegral B)) (associated_of_dvd_dvd ?_ ?_)
  · exact minpoly.dvd _ _ ((h.aeval_eq_zero_iff _).mpr (minpoly.aeval K B))
  · exact minpoly.dvd _ _ ((h.aeval_eq_zero_iff _).mp (minpoly.aeval K A))

theorem spectrum_eq [Nonempty I] [Nonempty J] : spectrum K A = spectrum K B := by
  ext z
  constructor
  · intro hz
    have he := spectrum.subset_polynomial_aeval A B.charpoly ⟨z, hz, rfl⟩
    rw [(h.aeval_eq_zero_iff _).mpr (Matrix.aeval_self_charpoly B), spectrum.zero_eq] at he
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.mpr he
  · intro hz
    have he := spectrum.subset_polynomial_aeval B A.charpoly ⟨z, hz, rfl⟩
    rw [(h.aeval_eq_zero_iff _).mp (Matrix.aeval_self_charpoly A), spectrum.zero_eq] at he
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.mpr he

/-- **Trace recovery** uses weights on singleton cells only. -/
theorem trace (p : K[X]) :
    (aeval A p).trace = ∑ k, (cellWeight c r k : K) * aeval B p k k := by
  rw [Matrix.trace, ← sum_fiberwise univ (fun i ↦ c (r i))]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [cellWeight, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun i hi ↦ ?_
  obtain ⟨σ, he, hs⟩ := h.orbit i
  rw [Matrix.diag_apply, ← permute p σ hs i i, he, h.column, (mem_filter.mp hi).2]

end IsOrbitCompression

end ManyBody

end

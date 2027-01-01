/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrbitCompression
import Mathlib.LinearAlgebra.Lagrange
import QICLean.Algebra.Hermitian.EigenvalueTracePower
import QICLean.Analysis.FunctionalCalculus.TraceCFC

/-!
# Recovering all spectral multiplicities from the smaller matrix

Evaluate a Lagrange polynomial at the quotient and take its weighted
diagonal. The result is the multiplicity in the full Hermitian space.
Only the roots of the smaller characteristic polynomial are needed.
The quotient itself need not be Hermitian. This file belongs in QICLean.
-/

open Matrix Polynomial Finset

noncomputable section

namespace ManyBody

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A : Matrix I I ℂ} {B : Matrix J J ℂ} {c : I → J} {r : I → I}

theorem trace_aeval_hermitian (hA : A.IsHermitian) (p : ℂ[X]) :
    (aeval A p).trace = ∑ i, p.eval (hA.eigenvalues i : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Matrix.trace_add, hp, hq, eval_add, sum_add_distrib]
  | monomial n a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul,
      Matrix.trace_smul, hA.trace_pow_eq_sum_eigenvalues_pow, smul_eq_mul, mul_sum, eval_monomial]
    simp [Complex.real_smul]

/-- A polynomial equal to one at the requested eigenvalue and zero
at all other eigenvalues. This definition can be applied to the quotient. -/
def spectralIndicator (B : Matrix J J ℂ) (z : ℂ) :=
  Lagrange.basis B.charpoly.roots.toFinset id z

theorem eval_spectralIndicator {x : ℂ} (hx : x ∈ spectrum ℂ B) (z : ℂ) :
    (spectralIndicator B z).eval x = if z = x then 1 else 0 := by
  have hx' := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots B.charpoly_monic.ne_zero).mpr
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hx))
  by_cases h : z = x
  · rw [ite_eq_left h, h]
    exact Lagrange.eval_basis_self (v := id) (Function.injective_id.injOn) hx'
  · rw [ite_eq_right h]
    exact Lagrange.eval_basis_of_ne (v := id) h hx'

theorem trace_indicator_of_spectrum (hA : A.IsHermitian) (hs : spectrum ℂ A ⊆ spectrum ℂ B)
    (z : ℂ) : (aeval A (spectralIndicator B z)).trace =
      (A.charpoly.rootMultiplicity z : ℂ) := by
  have he (i : I) : (hA.eigenvalues i : ℂ) ∈ spectrum ℂ B := by
    apply hs
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, ← mem_roots A.charpoly_monic.ne_zero,
      hA.roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map.mpr ⟨i, mem_univ_val _, rfl⟩
  rw [trace_aeval_hermitian hA, ← count_roots, hA.roots_charpoly_eq_eigenvalues,
    Multiset.count_map]
  simp only [fun i ↦ eval_spectralIndicator (he i) z, ← sum_filter, sum_const, nsmul_eq_mul,
    mul_one, Function.comp_apply]
  rfl

/-- **All algebraic multiplicities from quotient data only**. -/
theorem IsOrbitCompression.rootMultiplicity [Nonempty I] [Nonempty J]
    (h : IsOrbitCompression A B c r) (hA : A.IsHermitian) (z : ℂ) :
    (A.charpoly.rootMultiplicity z : ℂ) =
      ∑ j, (cellWeight c r j : ℂ) * aeval B (spectralIndicator B z) j j := by
  rw [← h.trace]
  exact (trace_indicator_of_spectrum hA h.spectrum_eq.subset z).symm

end ManyBody

end

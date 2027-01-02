/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrbitHermitian

/-!
# Read multiplicities from one Hermitian eigendecomposition

The column weight of an eigenvector is the sum of its squared moduli
against the orbit weights. Add all column weights in a repeated
eigenspace before interpreting the result as a multiplicity.
This file belongs in QICLean.
-/

open Matrix Polynomial Finset

noncomputable section

namespace ManyBody

variable {J : Type*} [Fintype J] [DecidableEq J] {H : Matrix J J ℂ}

/-- Diagonal of a polynomial of a Hermitian matrix in its spectral basis. -/
theorem diagonal_aeval_hermitian (hH : H.IsHermitian) (p : ℂ[X]) (j : J) :
    aeval H p j j = ∑ i, (‖hH.eigenvectorUnitary.val j i‖ ^ 2 : ℝ) *
      p.eval (hH.eigenvalues i : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Matrix.add_apply, hp, hq, eval_add, mul_add, sum_add_distrib]
  | monomial n a =>
    have he := congrArg (fun A ↦ A ^ n) hH.spectral_theorem
    rw [← map_pow, Matrix.diagonal_pow, Unitary.conjStarAlgAut_apply] at he
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul,
      he, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
    simp only [eval_monomial, Matrix.mul_diagonal, Matrix.star_apply, Pi.pow_apply,
      Function.comp_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    change a * (_ * (hH.eigenvalues i : ℂ) ^ n * star _) = star _ * _ * _
    ring

/-- Total weight of the eigenvalue `z` in the smaller problem. -/
def modeWeight (hH : H.IsHermitian) (w : J → ℕ) (z : ℂ) : ℝ :=
  ∑ i ∈ univ.filter (fun i ↦ z = (hH.eigenvalues i : ℂ)),
    ∑ j, (w j : ℝ) * ‖hH.eigenvectorUnitary.val j i‖ ^ 2

theorem indicator_diagonal (hH : H.IsHermitian) (j : J) (z : ℂ) :
    aeval H (spectralIndicator H z) j j =
      ∑ i ∈ univ.filter (fun i ↦ z = (hH.eigenvalues i : ℂ)),
        ((‖hH.eigenvectorUnitary.val j i‖ ^ 2 : ℝ) : ℂ) := by
  have he (i) : (hH.eigenvalues i : ℂ) ∈ spectrum ℂ H := by
    rw [hH.spectrum_eq_image_range]
    exact ⟨_, ⟨i, rfl⟩, rfl⟩
  rw [diagonal_aeval_hermitian hH]
  simp only [fun i ↦ eval_spectralIndicator (he i) z, mul_ite, mul_one, mul_zero, sum_filter]

/-- A spectral table for a target characteristic polynomial. -/
structure IsSpectralTable (P : ℂ[X]) (H : Matrix J J ℂ) (w : J → ℕ) : Prop where
  hermitian : H.IsHermitian
  spectrum : ∀ z, P.IsRoot z ↔ z ∈ spectrum ℂ H
  multiplicity : ∀ z, (P.rootMultiplicity z : ℝ) = modeWeight hermitian w z

theorem IsSpectralTable.ncard_le {P : ℂ[X]} {w : J → ℕ} (h : IsSpectralTable P H w) :
    {z | P.IsRoot z}.ncard ≤ Fintype.card J := by
  rw [show {z | P.IsRoot z} = _root_.spectrum ℂ H from Set.ext h.spectrum,
    h.hermitian.spectrum_eq_image_range, ← Set.image_univ]
  exact (Set.ncard_image_le (Set.finite_univ.image _)).trans
    ((Set.ncard_image_le (Set.finite_univ)).trans
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card]))

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Nonempty J]
  {A : Matrix I I ℂ} {B : Matrix J J ℂ} {c : I → J} {r : I → I}

/-- **One small Hermitian diagonalization for all roots and their multiplicities**. -/
theorem IsOrbitCompression.table (h : IsOrbitCompression A B c r) (hA : A.IsHermitian) :
    IsSpectralTable A.charpoly (normalizedQuotient c B) (cellWeight c r) where
  hermitian := h.hermitian hA
  spectrum z := by rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, h.spectrum_normalized]
  multiplicity z := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_natCast, ← trace_indicator_of_spectrum hA h.spectrum_normalized.subset,
      h.trace_normalized, modeWeight, Finset.sum_comm]
    simp only [indicator_diagonal (h.hermitian hA), Finset.mul_sum, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_natCast]

end ManyBody

end

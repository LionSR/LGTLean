/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrbitHermitian

/-!
# Multiplicities of the eigenvalues of a large matrix from a small one

Let a Hermitian matrix `A` on a finite set `I` have a quotient `B` on a smaller set `J`, in the
sense of `ManyBody.IsOrbitCompression A B c r`: `c : I → J` is a partition such that the sums of
`A i j` over `j` in a class only depend on the class of `i`, and every `i ∈ I` is mapped by a
symmetry of `A` to a point `r i` that is alone in its class. Let `w j` be the number of the `i`
whose representative `r i` lies in the class `j` (`ManyBody.cellWeight`). The quotient is conjugate
to a Hermitian matrix `H` (`ManyBody.normalizedQuotient`). Let `v₁, v₂, …` be an orthonormal basis
of eigenvectors of `H`. Then `A` and `H` have the same eigenvalues, and the multiplicity of `z` as
an eigenvalue of `A` is

`∑_{i : v_i has the eigenvalue z} ∑_j w j |v_i j|²` (`ManyBody.modeWeight`).

For a multiple eigenvalue of `H` only the sum over `i` is an integer, not the single terms.

## Main definitions

* `ManyBody.IsSpectralTable P H w`: the matrix `H` and the weights `w` give the roots of the
  polynomial `P` and their multiplicities in this way.

## Main results

* `ManyBody.IsOrbitCompression.table`: this holds for the characteristic polynomial of `A`.
* `ManyBody.IsSpectralTable.ncard_le`: `P` has at most `|J|` different roots.
-/

open Matrix Polynomial Finset

noncomputable section

namespace ManyBody

variable {J : Type*} [Fintype J] [DecidableEq J] {H : Matrix J J ℂ}

/-- The diagonal entries of a polynomial of a Hermitian matrix `H` in terms of an orthonormal basis
`v_i` of eigenvectors with the eigenvalues `e_i`: `(p(H))_{j j} = ∑_i |v_i j|² p(e_i)`. -/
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

/-- The sum of `∑_j w j |v_i j|²` over the vectors `v_i` of an orthonormal basis of eigenvectors of
`H` that have the eigenvalue `z`. -/
def modeWeight (hH : H.IsHermitian) (w : J → ℕ) (z : ℂ) : ℝ :=
  ∑ i ∈ univ.filter (fun i ↦ z = (hH.eigenvalues i : ℂ)),
    ∑ j, (w j : ℝ) * ‖hH.eigenvectorUnitary.val j i‖ ^ 2

/-- The diagonal entry at `j` of the projection onto the eigenspace of `H` with the eigenvalue `z`
is the sum of `|v_i j|²` over the eigenvectors `v_i` with this eigenvalue. -/
theorem indicator_diagonal (hH : H.IsHermitian) (j : J) (z : ℂ) :
    aeval H (spectralIndicator H z) j j =
      ∑ i ∈ univ.filter (fun i ↦ z = (hH.eigenvalues i : ℂ)),
        ((‖hH.eigenvectorUnitary.val j i‖ ^ 2 : ℝ) : ℂ) := by
  have he (i) : (hH.eigenvalues i : ℂ) ∈ spectrum ℂ H := by
    rw [hH.spectrum_eq_image_range]
    exact ⟨_, ⟨i, rfl⟩, rfl⟩
  rw [diagonal_aeval_hermitian hH]
  simp only [fun i ↦ eval_spectralIndicator (he i) z, mul_ite, mul_one, mul_zero, sum_filter]

/-- The Hermitian matrix `H` has the roots of the polynomial `P` as its eigenvalues, and the
multiplicity of every root is the weight `modeWeight` of its eigenspace for the weights `w`. -/
structure IsSpectralTable (P : ℂ[X]) (H : Matrix J J ℂ) (w : J → ℕ) : Prop where
  /-- `H` is Hermitian. -/
  hermitian : H.IsHermitian
  /-- The roots of `P` are the eigenvalues of `H`. -/
  spectrum : ∀ z, P.IsRoot z ↔ z ∈ spectrum ℂ H
  /-- The multiplicity of a number `z` as a root of `P` is its weight. -/
  multiplicity : ∀ z, (P.rootMultiplicity z : ℝ) = modeWeight hermitian w z

/-- The polynomial `P` has at most as many different roots as `H` has rows. -/
theorem IsSpectralTable.ncard_le {P : ℂ[X]} {w : J → ℕ} (h : IsSpectralTable P H w) :
    {z | P.IsRoot z}.ncard ≤ Fintype.card J := by
  rw [show {z | P.IsRoot z} = _root_.spectrum ℂ H from Set.ext h.spectrum,
    h.hermitian.spectrum_eq_image_range, ← Set.image_univ]
  exact (Set.ncard_image_le (Set.finite_univ.image _)).trans
    ((Set.ncard_image_le (Set.finite_univ)).trans
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card]))

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Nonempty J]
  {A : Matrix I I ℂ} {B : Matrix J J ℂ} {c : I → J} {r : I → I}

/-- **The eigenvalues of `A` and their multiplicities** are given by the normalized quotient and the
numbers of points represented by the classes, for a Hermitian matrix `A`. -/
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

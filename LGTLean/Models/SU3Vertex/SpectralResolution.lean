/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SpectralListing

/-!
# Diagonalisation of the seventh Casimir operator by two explicit matrices

A `LoopChain` `Q` consists of two triples `Q.x`, `Q.y` of natural numbers, each with a zero. Ket `j`
of its chain of `n + 1` naive kets has, on the edge opposite the leg `i` of a trivalent `SU(3)`
vertex, `Q.x i + j` links of one cyclic orientation and `Q.y i + n - j` of the other, and `t`
unpaired determinants, `T_A†` for `s = false` and `T_B†` for `s = true`. The chain spans
`sector (Q.weight n t s)`, and every nonzero sector is of this form.

Let `C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`) and `e_j = (-1)^j ket_j`, and consider the sector
with `n + 2` kets. In its basis `e_0 - e_1, …, e_n - e_{n+1}, e_{n+1}` (`Q.assemble s n t`), after a
diagonal change of coordinates (`Q.encode`), the operator `N • C_T`, `N = Q.totalScale n t > 0`, has
an integer matrix `M = Q.completeMat n t` of order `n + 2`, with at most four nonzero diagonals on
each side and the entries `1` on the outermost upper one. We call `z ∈ ℂ` a root if `z - M`
(`Q.fullPencil n t z`) is singular. This is the equation `Q.localDet n t (Int.castRingHom ℂ) z = 0`,
where `localDet` is, up to sign, `z` times a determinant of order at most four. The eigenvalues of
`C_T` in the sector are the numbers `z / N` for the roots `z`.

Let `k = 0` if `∑ Q.x ≤ ∑ Q.y` and `k = n` otherwise (`Q.sampleEnd n`). For a root `z` the vector
`ψ(z) ∈ ℂ^(n+2)` (`Q.stateVector n t z`) is the unique solution of `M ψ = z ψ` with `ψ_k = 1`, and
`Ψ(z)` (`Q.spectralState s n t z`) is the corresponding vector of the sector.

The map `Q.decode s n t` from `ℂ^(n+2)` to the sector sends coefficients in the integer
coordinates to vectors, so `Ψ(z)` is the image of `ψ(z)`. The row `δ(z)` (`Q.dualState n t z`)
satisfies `δ(z) · v = ⟨Ψ(z), decode v⟩ / ‖Ψ(z)‖²` for all `v`.

Let `r_0, …, r_{n+1}` be the distinct roots (`Q.IsListing n t r`). Let `S` be the matrix with
columns `ψ(r_j)` and `R` the matrix with rows `δ(r_i)`. The results are

* `R S = S R = 1` and `M S = S diag(r)`;
* the integer polynomial `Q.levelPolynomial n t`, the characteristic polynomial of `M`, is
  `∏ j, (X - r_j)` over `ℂ`, so it is separable and the `r_j` are all its roots;
* `v = ∑ i, (δ(r_i) · v) ψ(r_i)` for all `v ∈ ℂ^(n+2)`, and the corresponding expansion of a
  vector of the sector in the eigenvectors `Ψ(r_i)`.



## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.synthesis`, `LGT.SU3Vertex.LoopChart.LoopChain.analysis` —
  the matrices `S` and `R`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.IsListing.left`,
  `LGT.SU3Vertex.LoopChart.LoopChain.IsListing.right`,
  `LGT.SU3Vertex.LoopChart.LoopChain.IsListing.diagonalize`.
* `LGT.SU3Vertex.LoopChart.LoopChain.IsListing.factor`,
  `LGT.SU3Vertex.LoopChart.LoopChain.IsListing.exhaustive`,
  `LGT.SU3Vertex.LoopChart.LoopChain.IsListing.separable`.
* `LGT.SU3Vertex.LoopChart.LoopChain.IsListing.expansion`,
  `LGT.SU3Vertex.LoopChart.LoopChain.IsListing.physical`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- The matrix `S` whose column `j` is the eigenvector `ψ(r_j)` of the integer matrix `M`. -/
def synthesis (r : Fin (n + 2) → ℂ) := Matrix.of fun i j ↦ Q.stateVector n t (r j) i

/-- The matrix `R` whose row `i` is the dual row `δ(r_i)`. -/
def analysis (r : Fin (n + 2) → ℂ) := Matrix.of fun i j ↦ Q.dualState n t (r i) j

theorem analysis_apply (r : Fin (n + 2) → ℂ) (v : Fin (n + 2) → ℂ) (i : Fin (n + 2)) :
    (Q.analysis n t r *ᵥ v) i = Q.dualState n t (r i) ⬝ᵥ v := rfl

namespace IsListing

variable {Q n t} {r : Fin (n + 2) → ℂ} (h : Q.IsListing n t r)
include h

/-- The matrix `R` of dual rows is a left inverse of the matrix `S` of eigenvectors. -/
theorem left : Q.analysis n t r * Q.synthesis n t r = 1 := by
  ext i j
  change Q.dualState n t (r i) ⬝ᵥ Q.stateVector n t (r j) = _
  rw [Matrix.one_apply]
  split_ifs with he
  · subst j
    exact Q.dual_state n t (h.root i)
  · exact Q.dual_cross n t (h.root i) (h.root j) (h.injective.ne he)

/-- The matrix `R` of dual rows is a right inverse of the matrix `S` of eigenvectors. -/
theorem right : Q.synthesis n t r * Q.analysis n t r = 1 := mul_eq_one_comm.mp h.left

/-- The matrix of eigenvectors has nonzero determinant. -/
theorem det_ne_zero : (Q.synthesis n t r).det ≠ 0 := by
  have hi := congrArg Matrix.det h.right
  rw [Matrix.det_mul, Matrix.det_one] at hi
  exact (IsUnit.of_mul_eq_one _ hi).ne_zero

/-- The eigenvalue equation `M S = S diag(r)`. -/
theorem diagonalize :
    (Q.completeMat n t).map (Int.castRingHom ℂ) * Q.synthesis n t r =
      Q.synthesis n t r * Matrix.diagonal r := by
  ext i j
  rw [Matrix.mul_diagonal, mul_comm]
  exact congrFun (Q.state_eigen n t (h.root j)) i

/-- Over `ℂ` the integer polynomial `Q.levelPolynomial n t` is the product of the `X - r_j`, where
the `r_j` are the distinct roots of a listing. -/
theorem factor :
    (Q.levelPolynomial n t).map (Int.castRingHom ℂ) =
      ∏ j, (Polynomial.X - Polynomial.C (r j)) := by
  rw [← complete_charpoly, ← Matrix.charpoly_map,
    Matrix.charpoly_eq_of_mul_eq_mul h.det_ne_zero h.diagonalize, Matrix.charpoly_diagonal]

/-- A complex number is a root of `Q.localDet` if and only if it is one of the `r_i`. -/
theorem exhaustive (z : ℂ) :
    Q.localDet n t (Int.castRingHom ℂ) z = 0 ↔ ∃ i, z = r i := by
  simp only [← eval_localDet, ← Polynomial.eval_map, h.factor, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, sub_eq_zero]

/-- The polynomial `Q.levelPolynomial n t` is separable over `ℂ`. -/
theorem separable : ((Q.levelPolynomial n t).map (Int.castRingHom ℂ)).Separable := by
  rw [h.factor]
  refine Polynomial.separable_prod ?_ (fun _ ↦ Polynomial.separable_X_sub_C)
  intro i j hij
  exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (h.injective.ne hij)))

/-- Every coefficient vector is `v = ∑ i, (δ(r_i) · v) ψ(r_i)`. -/
theorem expansion (v : Fin (n + 2) → ℂ) :
    ∑ i, (Q.dualState n t (r i) ⬝ᵥ v) • Q.stateVector n t (r i) = v := by
  have he : Q.synthesis n t r *ᵥ Q.analysis n t r *ᵥ v = v := by
    rw [mulVec_mulVec, h.right, one_mulVec]
  refine Eq.trans ?_ he
  funext j
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Every vector of the sector is the sum of its components along the eigenvectors:
`decode v = ∑ i, (δ(r_i) · v) Ψ(r_i)`. -/
theorem physical (v : Fin (n + 2) → ℂ) :
    ∑ i, (Q.dualState n t (r i) ⬝ᵥ v) • Q.spectralState s n t (r i) = Q.decode s n t v := by
  simpa only [map_sum, map_smul, decode_state] using congrArg (Q.decode s n t) (h.expansion v)

end IsListing

end LGT.SU3Vertex.LoopChart.LoopChain

end

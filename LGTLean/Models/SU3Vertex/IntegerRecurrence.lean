/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.IntegerGauge
import LGTLean.Models.SU3Vertex.FactorSpectrum

/-!
# The characteristic polynomial of the seventh Casimir operator by an integer recurrence

Let `C_T` be the seventh Casimir operator of arXiv:2407.19181v2, Eq. (67), on a sector of dimension
`n + 2` (`sectorCasimir`). The label of the sector is `Q.weight (n + 1) t s`, where the `LoopChain`
`Q` records the numbers of links that remain after removing all complete circuits, `n + 1` is the
number of complete circuits and `t` the number of unpaired determinants of species `s`.

There are an explicit positive integer `k` (`Q.totalScale n t`) and an integer matrix `U` of order
`n + 1` (`Q.unitProduct n t`), with entries zero beyond the fourth off-diagonals and equal to `1` on
the fourth superdiagonal, such that `charpoly (k C_T) = X * charpoly U` (`levelPolynomial`). Because
of the constant superdiagonal the first `n + 1 - 4` rows of the equation `(z - U) u = 0` determine
the entries of `u` from its first four entries without division. Inserting the solutions into the
remaining rows gives a matrix `R(z)` of order `min (n + 1) 4` (`residual`), and

  `charpoly (k C_T)(z) = z * (-1) ^ (n + 1 - 4) * det R(z)`

with truncated subtraction (`localDet`). The identity holds in every commutative ring to which the
integers are mapped, and for the variable `z = X`.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.levelPolynomial`, `LGT.SU3Vertex.LoopChart.LoopChain.localDet`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.eval_seventh`: the value of the characteristic polynomial.
* `LGT.SU3Vertex.LoopChart.LoopChain.linear_cost`: the number of products in the recurrence is at
  most linear in the dimension.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.Band

/-- The integer polynomial `X * charpoly U`, with `U` the integer matrix `Q.unitProduct n t` of
order `n + 1`. -/
def levelPolynomial : Polynomial ℤ :=
  Polynomial.X * (Q.unitProduct n t).charpoly

/-- The characteristic polynomial of `totalScale • C_T` on a sector of dimension `n + 2` is the
integer polynomial `levelPolynomial`. -/
theorem levelPolynomial_spec :
    ((Q.totalScale n t : ℂ) • sectorCasimir (Q.weight (n + 1) t s)).charpoly =
      (Q.levelPolynomial n t).map (Int.castRingHom ℂ) := by
  rw [Q.charpoly_factors, levelPolynomial, unit_charpoly, Polynomial.map_mul, Polynomial.map_X]

/-- The value `z * (-1) ^ (n + 1 - 4) * det R(z)`, where `R(z)` is the matrix of order
`min (n + 1) 4` obtained from the recurrence, in a commutative ring `R` with the integer matrix
mapped by `f`. -/
def localDet {R : Type*} [CommRing R] (f : ℤ →+* R) (z : R) :=
  z * ((-1) ^ (n + 1 - 4) *
    (residual (splitLength (n + 1) 4) ((Q.unitProduct n t).map f) z).det)

/-- The polynomial `levelPolynomial` by the recurrence over the ring of integer polynomials, with
`z = X`. -/
theorem symbolic_det :
    Q.levelPolynomial n t = Q.localDet n t Polynomial.C Polynomial.X := by
  rw [levelPolynomial, localDet, (Q.product_band n t).clip.charpoly (splitLength _ 4)
    (by omega) (clipped_even _ (by decide))]

/-- The value of the polynomial `levelPolynomial` at an element `z` of any commutative ring, by the
recurrence. -/
theorem eval_localDet {R : Type*} [CommRing R] (f : ℤ →+* R) (z : R) :
    (Q.levelPolynomial n t).eval₂ f z = Q.localDet n t f z := by
  have hm := (Q.product_band n t).map f
  rw [map_one] at hm
  rw [levelPolynomial, Polynomial.eval₂_mul, Polynomial.eval₂_X, ← Polynomial.eval_map,
    ← Matrix.charpoly_map, localDet, hm.clip.eval (splitLength _ 4) (by omega)
      (clipped_even _ (by decide))]

/-- **The value of the characteristic polynomial of `totalScale • C_T`** on a sector of dimension
`n + 2` at a complex number `z`, by the recurrence. -/
theorem eval_seventh (z : ℂ) :
    Polynomial.eval z
        ((Q.totalScale n t : ℂ) • sectorCasimir (Q.weight (n + 1) t s)).charpoly =
      Q.localDet n t (Int.castRingHom ℂ) z := by
  rw [levelPolynomial_spec, Polynomial.eval_map, eval_localDet]

/-- For a matrix of order `d` the recurrence uses at most `32 d` products with entries computed
before. At most `32` of them occur in each row of the recurrence, and at most `32` distinct entries,
up to eight for each of the at most four initial vectors, are used in the boundary rows. The
computation of the matrix, the determinant of order at most four and the multiplication by the sign
and by `z` are not counted. -/
theorem linear_cost (d : ℕ) :
    dependencyCount (d - 4) (min d 4) ≤ 32 * d ∧
    (∀ i : Fin (d - 4), (previous (2 * min d 4) i).card * min d 4 ≤ 32) ∧
    (suffix (d - 4) (2 * min d 4)).card * min d 4 ≤ 32 := by
  have hw : min d 4 ≤ 4 := min_le_right _ _
  have h := dependencyCount_le (d - 4) (min d 4)
  rw [← splitLength] at h
  refine ⟨h.trans (Nat.mul_le_mul_right d ?_), fun i ↦ ?_, ?_⟩
  · exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hw 2)
  · exact Nat.mul_le_mul ((card_previous_le _ i).trans (Nat.mul_le_mul_left _ hw)) hw
  · exact Nat.mul_le_mul ((card_suffix_le _ _).trans (Nat.mul_le_mul_left _ hw)) hw

end LGT.SU3Vertex.LoopChart.LoopChain

end

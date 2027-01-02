/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.IntegerGauge
import LGTLean.Models.SU3Vertex.FactorSpectrum

/-!
# Division-free calculation of the seventh Casimir spectrum

In dimension `n + 2` remove the zero level and use a boundary
system of size `min (n + 1) 4`. The input is the product of
two explicit integer five-diagonal matrices with outer entries
minus one. There is no calibration data and no pivot product.
All statements refer to the operator of arXiv:2407.19181v2, Eq. (67).
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.Band

/-- The integer polynomial includes the zero level exactly once. -/
def levelPolynomial : Polynomial ℤ :=
  Polynomial.X * (Q.unitProduct n t).charpoly

theorem levelPolynomial_spec :
    ((Q.totalScale n t : ℂ) • sectorCasimir (Q.weight (n + 1) t s)).charpoly =
      (Q.levelPolynomial n t).map (Int.castRingHom ℂ) := by
  rw [Q.charpoly_factors, levelPolynomial, unit_charpoly, Polynomial.map_mul, Polynomial.map_X]

/-- Evaluate in any commutative ring, or work symbolically. -/
def localDet {R : Type*} [CommRing R] (f : ℤ →+* R) (z : R) :=
  z * ((-1) ^ (n + 1 - 4) *
    (residual (splitLength (n + 1) 4) ((Q.unitProduct n t).map f) z).det)

theorem symbolic_det :
    Q.levelPolynomial n t = Q.localDet n t Polynomial.C Polynomial.X := by
  rw [levelPolynomial, localDet, (Q.product_band n t).clip.charpoly (splitLength _ 4)
    (by omega) (clipped_even _ (by decide))]

theorem eval_localDet {R : Type*} [CommRing R] (f : ℤ →+* R) (z : R) :
    (Q.levelPolynomial n t).eval₂ f z = Q.localDet n t f z := by
  have hm := (Q.product_band n t).map f
  rw [map_one] at hm
  rw [levelPolynomial, Polynomial.eval₂_mul, Polynomial.eval₂_X, ← Polynomial.eval_map,
    ← Matrix.charpoly_map, localDet, hm.clip.eval (splitLength _ 4) (by omega)
      (clipped_even _ (by decide))]

theorem eval_seventh (z : ℂ) :
    Polynomial.eval z
        ((Q.totalScale n t : ℂ) • sectorCasimir (Q.weight (n + 1) t s)).charpoly =
      Q.localDet n t (Int.castRingHom ℂ) z := by
  rw [levelPolynomial_spec, Polynomial.eval_map, eval_localDet]

/-- Number of products with prior table values. The input bands,
fixed-size determinant and final scalar multiplications are separate. -/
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

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.IntegerRecurrence
import LGTLean.Net.Krylov.BandKernel

/-!
# Eigenvectors before and after the diagonal conjugation

Let `M = Q.product n t` be the product of the two five-diagonal integer matrices of order `n + 1`
that determines the nonzero spectrum of the seventh Casimir operator of a trivalent `SU(3)` vertex
on a sector of dimension `n + 2`; the `LoopChain` `Q` and the number `t` describe the sector. Let
`G` be the diagonal matrix with the positive entries `stretch j = V(x + 1) ⋯ V(x + j)`, where
`V(x) = x 0 * x 1 * x 2` and `x = Q.x`. The matrix `U = G M G⁻¹` (`Q.unitProduct n t`) is integral
with entries `1` on the fourth superdiagonal.

This file relates the eigenvectors of `M` and `U` over the complex numbers. Multiplication by `G`
(`encode`) and by its inverse (`restore`) give

  `(z - U) (G v) = 0 ↔ M v = z v`.

It also states that for `z ≠ 0` the matrix `z - U` (`pencil`) is singular exactly if the value
`localDet` of the characteristic polynomial, computed by a recurrence, vanishes.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.pencil`, `LGT.SU3Vertex.LoopChart.LoopChain.encode`,
  `LGT.SU3Vertex.LoopChart.LoopChain.restore`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.pencil_encode`,
  `LGT.SU3Vertex.LoopChart.LoopChain.pencil_restore`: the eigenvectors.
* `LGT.SU3Vertex.LoopChart.LoopChain.pencil_singular`: the eigenvalues.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.Band

/-- The complex matrix `z - U`, with `U` the integer matrix `Q.unitProduct n t`. -/
def pencil (z : ℂ) :=
  Matrix.scalar (Fin (n + 1)) z - (Q.unitProduct n t).map (Int.castRingHom ℂ)

/-- The matrix `z - U` has no entries beyond the superdiagonal `w = min (n + 1) 4` and the
corresponding subdiagonal, and its entries on the superdiagonal `w` are `-1`. -/
theorem pencil_band (z : ℂ) :
    IsBand (min (n + 1) 4) (Q.pencil n t z) (fun _ _ ↦ -1) := by
  have h := (Q.product_band n t).map (Int.castRingHom ℂ)
  rw [map_one] at h
  exact (h.clip.shift (by omega) z).band (by simp)

/-- Multiplication by the diagonal matrix with entries `stretch j`, from the coordinates in the
signed kets to those of the conjugated matrices. -/
def encode : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) :=
  ((Q.gauge n).map (Int.castRingHom ℂ)).mulVecLin

theorem encode_apply (v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    Q.encode n v i = (Q.stretch i.val : ℂ) * v i := by
  rw [encode, mulVecLin_apply, gauge, Matrix.diagonal_map (map_zero _), mulVec_diagonal]
  rfl

/-- Division by the entries `stretch j` of the diagonal matrix, the inverse of `encode`. -/
def restore (v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) := v i / (Q.stretch i.val : ℂ)

theorem encode_restore (v : Fin (n + 1) → ℂ) : Q.encode n (Q.restore n v) = v := by
  funext i
  rw [encode_apply, restore, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr (Q.stretch_pos i.val).ne')]

theorem restore_encode (v : Fin (n + 1) → ℂ) : Q.restore n (Q.encode n v) = v := by
  funext i
  rw [restore, encode_apply,
    mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr (Q.stretch_pos i.val).ne')]

theorem encode_injective : Function.Injective (Q.encode n) :=
  Function.LeftInverse.injective (Q.restore_encode n)

/-- The conjugation identity `U (G v) = G (M v)` on complex vectors. -/
theorem encoded_action (v : Fin (n + 1) → ℂ) :
    (Q.unitProduct n t).map (Int.castRingHom ℂ) *ᵥ Q.encode n v =
      Q.encode n (Q.product n t *ᵥ v) := by
  have h := congrArg (fun A ↦ Matrix.map A (Int.castRingHom ℂ)) (Q.gauge_product n t)
  rw [Matrix.map_mul, Matrix.map_mul, Q.map_product] at h
  rw [encode, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, h, mulVec_mulVec]

/-- `(z - U) (G v) = 0` if and only if `M v = z v`. -/
theorem pencil_encode (z : ℂ) (v : Fin (n + 1) → ℂ) :
    Q.pencil n t z *ᵥ Q.encode n v = 0 ↔ Q.product n t *ᵥ v = z • v := by
  have h : Matrix.scalar (Fin (n + 1)) z *ᵥ Q.encode n v = Q.encode n (z • v) := by
    rw [map_smul, Matrix.scalar_apply]
    exact funext (mulVec_diagonal _ _)
  rw [pencil, sub_mulVec, h, encoded_action, sub_eq_zero, (Q.encode_injective n).eq_iff, eq_comm]

/-- `(z - U) v = 0` if and only if `M (G⁻¹ v) = z (G⁻¹ v)`. -/
theorem pencil_restore (z : ℂ) (v : Fin (n + 1) → ℂ) :
    Q.pencil n t z *ᵥ v = 0 ↔ Q.product n t *ᵥ Q.restore n v = z • Q.restore n v := by
  rw [← pencil_encode, encode_restore]

/-- For `z ≠ 0` the matrix `z - U` has a nonzero kernel vector if and only if the value `localDet`
of the characteristic polynomial at `z` vanishes. -/
theorem pencil_singular {z : ℂ} (hz : z ≠ 0) :
    Q.localDet n t (Int.castRingHom ℂ) z = 0 ↔ ∃ v, v ≠ 0 ∧ Q.pencil n t z *ᵥ v = 0 := by
  rw [← eval_localDet, levelPolynomial, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    mul_eq_zero, or_iff_right hz, ← Polynomial.eval_map, ← Matrix.charpoly_map,
    Matrix.eval_charpoly, Matrix.exists_mulVec_eq_zero_iff]
  rfl

end LGT.SU3Vertex.LoopChart.LoopChain

end

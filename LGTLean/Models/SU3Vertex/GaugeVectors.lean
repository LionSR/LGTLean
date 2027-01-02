/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.IntegerRecurrence
import LGTLean.Net.Krylov.BandKernel

/-!
# Changing coordinates in the spectral equation

The matrix used for the integer recurrence is conjugate to the
operator on signed loop coefficients. Undoing the change of
coordinates needs one scalar division per position.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.Band

/-- Spectral matrix over the complex numbers. -/
def pencil (z : ℂ) :=
  Matrix.scalar (Fin (n + 1)) z - (Q.unitProduct n t).map (Int.castRingHom ℂ)

theorem pencil_band (z : ℂ) :
    IsBand (min (n + 1) 4) (Q.pencil n t z) (fun _ _ ↦ -1) := by
  have h := (Q.product_band n t).map (Int.castRingHom ℂ)
  rw [map_one] at h
  exact (h.clip.shift (by omega) z).band (by simp)

/-- The forward change of coordinates. -/
def encode : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) :=
  ((Q.gauge n).map (Int.castRingHom ℂ)).mulVecLin

theorem encode_apply (v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    Q.encode n v i = (Q.stretch i.val : ℂ) * v i := by
  rw [encode, mulVecLin_apply, gauge, Matrix.diagonal_map (map_zero _), mulVec_diagonal]
  rfl

/-- Back to signed loop coefficients. -/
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

theorem encoded_action (v : Fin (n + 1) → ℂ) :
    (Q.unitProduct n t).map (Int.castRingHom ℂ) *ᵥ Q.encode n v =
      Q.encode n (Q.product n t *ᵥ v) := by
  have h := congrArg (fun A ↦ Matrix.map A (Int.castRingHom ℂ)) (Q.gauge_product n t)
  rw [Matrix.map_mul, Matrix.map_mul, Q.map_product] at h
  rw [encode, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, h, mulVec_mulVec]

theorem pencil_encode (z : ℂ) (v : Fin (n + 1) → ℂ) :
    Q.pencil n t z *ᵥ Q.encode n v = 0 ↔ Q.product n t *ᵥ v = z • v := by
  have h : Matrix.scalar (Fin (n + 1)) z *ᵥ Q.encode n v = Q.encode n (z • v) := by
    rw [map_smul, Matrix.scalar_apply]
    exact funext (mulVec_diagonal _ _)
  rw [pencil, sub_mulVec, h, encoded_action, sub_eq_zero, (Q.encode_injective n).eq_iff, eq_comm]

theorem pencil_restore (z : ℂ) (v : Fin (n + 1) → ℂ) :
    Q.pencil n t z *ᵥ v = 0 ↔ Q.product n t *ᵥ Q.restore n v = z • Q.restore n v := by
  rw [← pencil_encode, encode_restore]

theorem pencil_singular {z : ℂ} (hz : z ≠ 0) :
    Q.localDet n t (Int.castRingHom ℂ) z = 0 ↔ ∃ v, v ≠ 0 ∧ Q.pencil n t z *ᵥ v = 0 := by
  rw [← eval_localDet, levelPolynomial, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    mul_eq_zero, or_iff_right hz, ← Polynomial.eval_map, ← Matrix.charpoly_map,
    Matrix.eval_charpoly, Matrix.exists_mulVec_eq_zero_iff]
  rfl

end LGT.SU3Vertex.LoopChart.LoopChain

end

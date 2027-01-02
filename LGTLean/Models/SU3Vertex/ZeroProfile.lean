/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CompleteMatrix
import LGTLean.Net.InversePositive.Perron

/-!
# Strictly positive coordinates for the zero level

In the basis of signed differences and the final signed ket,
the first coordinates of a zero mode, at final coordinate one,
are the inverse of the passive factor applied to a nonzero
nonnegative vector. In particular any one of those coordinates
distinguishes the zero mode.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

theorem negative_edge : 0 ≤ -(Q.edgeColumn n t : Fin (n + 1) → ℝ) ∧
    -(Q.edgeColumn n t : Fin (n + 1) → ℝ) ≠ 0 := by
  have hp := volume_pos (rise Q.x n + 1) (fun _ ↦ Nat.succ_pos _)
  have h := mul_pos hp (edgeNear_pos (rise Q.x n) Q.y t)
  constructor
  · intro i
    simp only [edgeColumn, terminal, Pi.zero_apply, Pi.neg_apply]
    split_ifs <;> simp only [neg_neg, neg_zero]
    · exact h.le
    · exact mul_nonneg hp.le (volume_nonneg _)
    · exact le_rfl
  · intro he
    have ht := congrFun he (Fin.last n)
    simp only [edgeColumn, terminal, Fin.val_last, ite_true, Pi.zero_apply, Pi.neg_apply,
      neg_neg] at ht
    exact h.ne' ht

/-- Cumulative signed coefficients of the zero mode. -/
def zeroProfile := (Q.mat true n t)⁻¹ *ᵥ -(Q.edgeColumn n t : Fin (n + 1) → ℝ)

theorem zeroProfile_pos (i : Fin (n + 1)) : 0 < Q.zeroProfile n t i :=
  ManyBody.InversePositive.mulVec_pos
    ((Q.connected true n t).inv_pos (Q.positiveRoots true n t) (perronFor _))
    (Q.negative_edge n t).1 (Q.negative_edge n t).2 i

theorem zeroProfile_eq :
    Q.mat true n t *ᵥ (Complex.ofRealHom ∘ Q.zeroProfile n t) = -Q.edgeColumn n t := by
  have he : Q.mat true n t *ᵥ Q.zeroProfile n t = -Q.edgeColumn n t := by
    rw [zeroProfile, mulVec_mulVec, Matrix.mul_nonsing_inv _ (Q.positiveRoots true n t).unit,
      one_mulVec]
  rw [← Q.map_mat true n t Complex.ofRealHom, ← Q.map_edgeColumn n t Complex.ofRealHom]
  funext i
  rw [← RingHom.map_mulVec, he, Pi.neg_apply, map_neg, Pi.neg_apply, Function.comp_apply]

theorem complex_mat_injective : Function.Injective (Q.mat s n t (R := ℂ)).mulVec := by
  rw [← Q.map_mat s n t Complex.ofRealHom]
  apply Matrix.mulVec_injective_of_isUnit
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (Q.positiveRoots s n t).unit
  exact hu.map Complex.ofRealHom.mapMatrix

theorem zeroProfile_unique (v : Fin (n + 2) → ℂ) (h : Q.longMat n t *ᵥ v = 0) :
    v ∘ Fin.castSucc = v (Fin.last (n + 1)) • (Complex.ofRealHom ∘ Q.zeroProfile n t) := by
  have hh := Q.longMat_init n t v
  rw [h] at hh
  have hz := Q.complex_mat_injective false n t (hh.symm.trans (Matrix.mulVec_zero _).symm)
  apply Q.complex_mat_injective true n t
  rw [mulVec_smul, zeroProfile_eq, smul_neg]
  exact eq_neg_of_add_eq_zero_left hz

theorem zeroProfile_detect (v : Fin (n + 2) → ℂ) (h : Q.longMat n t *ᵥ v = 0)
    (j : Fin (n + 1)) (hj : v j.castSucc = 0) : v = 0 := by
  have he := Q.zeroProfile_unique n t v h
  have hz := congrFun he j
  rw [Function.comp_apply, hj, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hz
  have hl := (mul_eq_zero.mp hz.symm).resolve_right
    (Complex.ofReal_ne_zero.mpr (Q.zeroProfile_pos n t j).ne')
  rw [hl, zero_smul] at he
  funext i
  cases i using Fin.lastCases with
  | last => exact hl
  | cast i => exact congrFun he i

end LGT.SU3Vertex.LoopChart.LoopChain

end

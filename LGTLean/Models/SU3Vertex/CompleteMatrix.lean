/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CompleteLift

/-!
# One intertwining identity for every spectral level

The underlying split is a one-dimensional quotient and a
nonzero-level subspace. The extra column expresses the coupling
from the chosen representative of that quotient.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.Band

/-- Full matrix in the lifted basis before integer rescaling. -/
def longMat {R : Type*} [CommRing R] : Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
  border (Q.product n t) (Q.mat false n t *ᵥ Q.edgeColumn n t)

theorem longMat_init {R : Type*} [CommRing R] (v : Fin (n + 2) → R) :
    (Q.longMat n t *ᵥ v) ∘ Fin.castSucc =
      Q.mat false n t *ᵥ (Q.mat true n t *ᵥ (v ∘ Fin.castSucc) +
        v (Fin.last (n + 1)) • Q.edgeColumn n t) := by
  rw [longMat, border_mulVec_init, product, Matrix.mulVec_add, mulVec_mulVec, mulVec_smul]

theorem longMat_last {R : Type*} [CommRing R] (v : Fin (n + 2) → R) :
    (Q.longMat n t *ᵥ v) (Fin.last (n + 1)) = 0 :=
  border_mulVec_last _ _ _

theorem assemble_action (v : Fin (n + 2) → ℂ) :
    Q.assemble s n t (Q.longMat n t *ᵥ v) =
      (Q.totalScale n t : ℂ) • seventhCasimir (Q.assemble s n t v) := by
  rw [assemble_apply, longMat_last, zero_smul, add_zero, longMat, border_mulVec_init, map_add,
    lift_product, map_smul, tip_action, assemble_apply, map_add, map_smul, smul_add,
    smul_comm (v (Fin.last (n + 1)))]

theorem encode_init (v : Fin (n + 2) → ℂ) :
    Q.encode (n + 1) v ∘ Fin.castSucc = Q.encode n (v ∘ Fin.castSucc) := by
  funext i
  rw [Function.comp_apply, encode_apply, encode_apply]
  rfl

theorem unit_tail :
    Q.encode n (Q.mat false n t *ᵥ Q.edgeColumn n t) =
      (Q.stretch (n + 1) : ℂ) •
        (Int.castRingHom ℂ ∘ (Q.unitMat false n t *ᵥ Q.tailColumn n t)) := by
  rw [← unit_action, encode_edge, mulVec_smul]
  congr 1
  funext i
  rw [Function.comp_apply, RingHom.map_mulVec, map_tailColumn]

theorem complete_action (v : Fin (n + 2) → ℂ) :
    (Q.completeMat n t).map (Int.castRingHom ℂ) *ᵥ Q.encode (n + 1) v =
      Q.encode (n + 1) (Q.longMat n t *ᵥ v) := by
  rw [completeMat_eq, border_map]
  funext i
  cases i using Fin.lastCases with
  | last => rw [border_mulVec_last, encode_apply, longMat_last, mul_zero]
  | cast i =>
    suffices h : (border ((Q.unitProduct n t).map (Int.castRingHom ℂ))
        (Int.castRingHom ℂ ∘ (Q.unitMat false n t *ᵥ Q.tailColumn n t)) *ᵥ
        Q.encode (n + 1) v) ∘ Fin.castSucc =
          Q.encode (n + 1) (Q.longMat n t *ᵥ v) ∘ Fin.castSucc from congrFun h i
    rw [border_mulVec_init, encode_init, encode_init, encoded_action, encode_apply, Fin.val_last,
      longMat, border_mulVec_init, map_add, map_smul, unit_tail, mul_comm (Q.stretch (n + 1) : ℂ),
      mul_smul]

/-- Shifted matrix used by the recurrence, now with the zero mode included. -/
def fullPencil (z : ℂ) := Matrix.scalar (Fin (n + 2)) z -
  (Q.completeMat n t).map (Int.castRingHom ℂ)

theorem fullPencil_band (z : ℂ) :
    IsBand (min (n + 2) 4) (Q.fullPencil n t z) (fun _ _ ↦ -1) := by
  have h := (Q.complete_band n t).map (Int.castRingHom ℂ)
  rw [map_one] at h
  exact (h.clip.shift (by omega) z).band (by simp)

theorem fullPencil_encode (z : ℂ) (v : Fin (n + 2) → ℂ) :
    Q.fullPencil n t z *ᵥ Q.encode (n + 1) v = 0 ↔ Q.longMat n t *ᵥ v = z • v := by
  have h : Matrix.scalar (Fin (n + 2)) z *ᵥ Q.encode (n + 1) v =
      Q.encode (n + 1) (z • v) := by
    rw [map_smul, Matrix.scalar_apply]
    exact funext (mulVec_diagonal _ _)
  rw [fullPencil, sub_mulVec, h, complete_action, sub_eq_zero, (Q.encode_injective _).eq_iff,
    eq_comm]

theorem fullPencil_singular (z : ℂ) :
    Q.localDet n t (Int.castRingHom ℂ) z = 0 ↔ ∃ v, v ≠ 0 ∧ Q.fullPencil n t z *ᵥ v = 0 := by
  rw [← eval_localDet, ← complete_charpoly, ← Polynomial.eval_map, ← Matrix.charpoly_map,
    Matrix.eval_charpoly, Matrix.exists_mulVec_eq_zero_iff]
  rfl

end LGT.SU3Vertex.LoopChart.LoopChain

end

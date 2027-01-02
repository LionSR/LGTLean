/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.EdgeDescent
import LGTLean.Models.SU3Vertex.GaugeVectors
import LGTLean.Net.Krylov.Border

/-!
# A pair of integer factors including the zero mode

Add the rightmost signed ket to the lift. It contributes one extra
column, shared here by both factors since it is multiplied by the
zero row of the passive factor. The old product occupies the leading
principal submatrix.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.Band

/-- A terminal column with only two possibly nonzero entries. -/
def terminal {R : Type*} [Zero R] (p q : R) (i : Fin (n + 1)) :=
  if i.val = n then p else if i.val + 1 = n then q else 0

/-- Last column after rescaling. -/
def tailColumn {R : Type*} [CommRing R] : Fin (n + 1) → R :=
  terminal n (-edgeNear (rise Q.x n) Q.y t) (-1)

/-- Two full-size integer factors, each with constant outer coefficient. -/
def bordered := border (Q.unitMat s n t) (Q.tailColumn n t)

theorem bordered_band : ConstantBand 2 (-1) (Q.bordered s n t) := by
  refine (Q.unit_band s n t).border _ (by decide) ?_ ?_ <;> intro i hi <;>
    simp only [tailColumn, terminal] <;> split_ifs <;> first | rfl | omega

/-- Integer representation of the full sector, including zero. -/
def completeMat := Q.bordered false n t * Q.bordered true n t

theorem completeMat_eq :
    Q.completeMat n t =
      border (Q.unitProduct n t) (Q.unitMat false n t *ᵥ Q.tailColumn n t) :=
  border_mul _ _ _ _

theorem complete_band : ConstantBand 4 1 (Q.completeMat n t) := by
  simpa only [completeMat, neg_mul_neg, one_mul] using
    (Q.bordered_band false n t).mul (Q.bordered_band true n t)

theorem complete_charpoly : (Q.completeMat n t).charpoly = Q.levelPolynomial n t := by
  rw [completeMat_eq, border_charpoly, levelPolynomial]

theorem map_tailColumn {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f ∘ Q.tailColumn n t = Q.tailColumn n t := by
  funext i
  simp only [tailColumn, terminal, Function.comp_apply, apply_ite f, map_neg, map_edgeNear,
    map_one, map_zero]

theorem map_bordered {R : Type*} [CommRing R] (f : ℤ →+* R) :
    (Q.bordered s n t).map f = border ((Q.unitMat s n t).map f) (Q.tailColumn n t) := by
  rw [bordered, border_map, map_tailColumn]

/-- Last column before rescaling. -/
def edgeColumn {R : Type*} [CommRing R] :=
  let x := rise Q.x n
  let u : R := volume (counts (x + 1))
  terminal n (-(u * edgeNear x Q.y t)) (-(u * volume (counts x)))

theorem map_edgeColumn {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f ∘ Q.edgeColumn n t = Q.edgeColumn n t := by
  funext i
  simp only [edgeColumn, terminal, Function.comp_apply, apply_ite f, map_neg, map_edgeNear,
    map_mul, map_volume, map_counts, map_zero]

theorem stretch_next (j : ℕ) : (Q.stretch (j + 1) : ℂ) =
    Q.stretch j * volume (counts (rise Q.x (j + 1))) := by
  rw [stretch_succ, Int.cast_mul, growth]
  exact congrArg ((Q.stretch j : ℂ) * ·) ((map_volume (Int.castRingHom ℂ) _).trans
    (congrArg volume (map_counts _ _)))

theorem encode_edge :
    Q.encode n (Q.edgeColumn n t) = (Q.stretch (n + 1) : ℂ) • Q.tailColumn n t := by
  funext i
  rw [encode_apply, Pi.smul_apply, smul_eq_mul, stretch_next, rise_succ]
  simp only [tailColumn, edgeColumn, terminal]
  split_ifs with h h
  · rw [h]
    ring
  · have hp : (Q.stretch n : ℂ) = Q.stretch i.val * volume (counts (rise Q.x n)) := by
      simpa only [h] using Q.stretch_next i.val
    rw [hp]
    ring
  · simp

theorem unit_action (v : Fin (n + 1) → ℂ) :
    (Q.unitMat s n t).map (Int.castRingHom ℂ) *ᵥ Q.encode n v =
      Q.encode n (Q.mat s n t *ᵥ v) := by
  have h := congrArg (fun A ↦ Matrix.map A (Int.castRingHom ℂ)) (Q.gauge_mat s n t)
  rw [Matrix.map_mul, Matrix.map_mul, Q.map_mat] at h
  rw [encode, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, h, mulVec_mulVec]

end LGT.SU3Vertex.LoopChart.LoopChain

end

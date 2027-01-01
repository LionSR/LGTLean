/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.PositiveBlocks
import LGTLean.Net.Krylov.ConstantBand

/-!
# An integer gauge with a unit outer diagonal

Both factors have the same products of consecutive volumes on the
outer diagonal. Scaling coordinate `j` by the first `j` volumes
removes these products from both factors while keeping all entries
integral. The scaling need never be formed for spectral evaluation.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.Band

/-- Volume of the increasing triple at position `j`. -/
def growth (j : ℕ) : ℤ := volume (counts (rise Q.x j))

/-- Cumulative product used to change coordinates. -/
def stretch (j : ℕ) : ℤ := ∏ i ∈ Finset.range j, Q.growth (i + 1)

theorem stretch_succ (i : ℕ) :
    Q.stretch (i + 1) = Q.stretch i * Q.growth (i + 1) := Finset.prod_range_succ _ i

theorem stretch_pos (i : ℕ) : 0 < Q.stretch i := by
  refine Finset.prod_pos fun j _ ↦ ?_
  have hj := rise_pos Q.x (Nat.succ_pos j)
  have hp (l : Fin 3) : (0 : ℤ) < counts (rise Q.x (j + 1)) l := Int.natCast_pos.mpr (hj l)
  exact mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)

theorem stretch_five (i j : ℕ) (d p a e : ℤ) :
    fiveBand d p 1 (a * Q.growth (j + 1)) (e * Q.growth (j + 1) * Q.growth (j + 2)) i j *
      Q.stretch j =
    Q.stretch i * fiveBand d (p * Q.growth j) (Q.growth j * Q.growth (j - 1)) a e i j := by
  simp only [fiveBand]
  split_ifs <;> first | omega | subst i | subst j
  all_goals
    try simp only [show ∀ k : ℕ, k + 2 = k + 1 + 1 from fun _ ↦ rfl,
      Nat.add_sub_cancel, stretch_succ]
    ring

/-- Direct local formula. No large cumulative products or exact divisions. -/
def unitMat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j ↦
    let x := rise Q.x j.val
    let y := rise Q.y (n - j.val)
    fiveBand (center s x y t) (adjacent s x y t) 1
      (firstEntry s y x t * Q.growth (j.val + 1))
      (secondSize y * Q.growth (j.val + 1) * Q.growth (j.val + 2)) i j

def gauge : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.diagonal fun i ↦ Q.stretch i.val

theorem gauge_det : (Q.gauge n).det ≠ 0 := by
  rw [gauge, Matrix.det_diagonal]
  exact (Finset.prod_pos fun i _ ↦ Q.stretch_pos i.val).ne'

theorem gauge_mat : Q.unitMat s n t * Q.gauge n = Q.gauge n * Q.mat s n t := by
  ext i j
  rw [gauge, Matrix.diagonal_mul, Matrix.mul_diagonal, unitMat, Matrix.of_apply]
  have hh := Q.stretch_five i.val j.val (center s (rise Q.x j.val) (rise Q.y (n - j.val)) t)
    (adjacent s (rise Q.x j.val) (rise Q.y (n - j.val)) t)
    (firstEntry s (rise Q.y (n - j.val)) (rise Q.x j.val) t)
    (secondSize (rise Q.y (n - j.val)))
  rw [hh]
  simp only [mat, Matrix.of_apply, firstEntry, secondSize, growth]
  by_cases hj : 0 < j.val
  · rw [rise_pred _ hj]
  simp [fiveBand, show j.val = 0 by omega]

theorem unit_band : ConstantBand 2 (-1) (Q.unitMat s n t) := by
  constructor <;> intro i j h <;> simp only [unitMat, Matrix.of_apply, fiveBand] <;>
    split_ifs <;> omega

/-- Integer spectral matrix in the new coordinates. -/
def unitProduct := Q.unitMat false n t * Q.unitMat true n t

theorem gauge_product : Q.unitProduct n t * Q.gauge n = Q.gauge n * Q.product n t := by
  rw [unitProduct, product, Matrix.mul_assoc, gauge_mat, ← Matrix.mul_assoc, gauge_mat,
    Matrix.mul_assoc]

theorem unit_charpoly :
    (Q.unitProduct n t).charpoly = (Q.product n t (R := ℤ)).charpoly :=
  Matrix.charpoly_eq_of_mul_eq_mul (Q.gauge_det n) (Q.gauge_product n t)

theorem product_band : ConstantBand 4 1 (Q.unitProduct n t) := by
  simpa only [unitProduct, neg_mul_neg, one_mul] using
    (Q.unit_band false n t).mul (Q.unit_band true n t)

end LGT.SU3Vertex.LoopChart.LoopChain

end

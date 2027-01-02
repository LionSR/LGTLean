/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.PositiveBlocks
import LGTLean.Net.Krylov.ConstantBand

/-!
# A diagonal conjugation that makes the outermost diagonal constant

The naive kets of a trivalent `SU(3)` vertex are the harmonic polynomials representing the products
`∏_{I ≠ J} N_IJ ^ n_IJ * T_s ^ t`, where `N_IJ` pairs a boson of species `a` on the leg `I` with one
of species `b` on the leg `J` (a directed link `I → J`), and `T_s` is a determinant of three bosons
of species `s`, one on each leg (an unpaired determinant). For `x y : Fin 3 → ℕ` let `|x, y; t⟩` be
the ket `ket (triangle x y) false t` with `t` unpaired determinants of species `a` and, on the edge
opposite the leg `i`, `x i` links of the forward circuit `0 → 1 → 2 → 0` and `y i` links of the
reverse circuit. A `LoopChain` `Q` consists of two triples `x`, `y` of natural numbers, each with a
vanishing entry. The kets `|x + j, y + n - j; t⟩`, `0 ≤ j ≤ n` (`Q.state n t j`), which have `j`
forward and `n - j` reverse circuits more than the residual counts `x`, `y`, form a basis of a
sector of dimension `n + 1`.

Let `T_A`, `T_B` be the determinants of the irreducible annihilation operators of the two species.
Let `A = Q.mat false n t` be the matrix of `T_A T_A†` in the signed kets with `t` unpaired
determinants, and `B = Q.mat true n t` that of `T_B T_B†` in those with `t + 1`, multiplied by the
positive integers `Q.scale false n t` and `Q.scale true n t` that clear the denominators. They are
five-diagonal integer matrices of order `n + 1`; `Q.product n t = A * B`, and `Q.totalScale n t` is
the product of the two integers. In both matrices the entry in row `j - 2`, column `j` is
`-V(x + j) V(x + j - 1)`, where `V(x) = x 0 * x 1 * x 2` (`volume`). Conjugation by the diagonal
matrix with entries

  `stretch j = V(x + 1) V(x + 2) ⋯ V(x + j)`

turns it into `-1`. The conjugated matrices `Q.unitMat s n t` are again integral, and are defined
here by their entries, which do not contain the products `stretch j`. Hence the product
`Q.unitProduct n t` of the two conjugated matrices has the characteristic polynomial of `A * B`, and
its fourth superdiagonal is constant `1`. The latter allows one to solve its eigenvalue equation by
a recurrence without division.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.stretch`, `LGT.SU3Vertex.LoopChart.LoopChain.gauge`: the
  diagonal matrix.
* `LGT.SU3Vertex.LoopChart.LoopChain.unitMat`, `LGT.SU3Vertex.LoopChart.LoopChain.unitProduct`: the
  conjugated matrices and their product.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.unit_band`, `LGT.SU3Vertex.LoopChart.LoopChain.product_band`:
  the constant outermost superdiagonals.
* `LGT.SU3Vertex.LoopChart.LoopChain.unit_charpoly`: the characteristic polynomial is unchanged.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.Band

/-- The number `V(x + j)`: the product of the three link numbers `x i + j` of the `j`-th ket of the
chain. -/
def growth (j : ℕ) : ℤ := volume (counts (rise Q.x j))

/-- The product `V(x + 1) V(x + 2) ⋯ V(x + j)`, the `j`-th entry of the diagonal matrix used for the
conjugation. -/
def stretch (j : ℕ) : ℤ := ∏ i ∈ Finset.range j, Q.growth (i + 1)

theorem stretch_succ (i : ℕ) :
    Q.stretch (i + 1) = Q.stretch i * Q.growth (i + 1) := Finset.prod_range_succ _ i

/-- The entries of the diagonal matrix are positive. -/
theorem stretch_pos (i : ℕ) : 0 < Q.stretch i := by
  refine Finset.prod_pos fun j _ ↦ ?_
  have hj := rise_pos Q.x (Nat.succ_pos j)
  have hp (l : Fin 3) : (0 : ℤ) < counts (rise Q.x (j + 1)) l := Int.natCast_pos.mpr (hj l)
  exact mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)

/-- Conjugation of a five-diagonal matrix by the diagonal matrix with entries `stretch j`, entry by
entry. Each side is multiplied by one of the entries, so that no division occurs. -/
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

/-- The integer matrix of `T_s T_s†` after the conjugation, given by its entries. Its second
superdiagonal is `-1`. -/
def unitMat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j ↦
    let x := rise Q.x j.val
    let y := rise Q.y (n - j.val)
    fiveBand (center s x y t) (adjacent s x y t) 1
      (firstEntry s y x t * Q.growth (j.val + 1))
      (secondSize y * Q.growth (j.val + 1) * Q.growth (j.val + 2)) i j

/-- The diagonal matrix with entries `stretch j = V(x + 1) ⋯ V(x + j)`. -/
def gauge : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.diagonal fun i ↦ Q.stretch i.val

/-- The diagonal matrix is nonsingular over the rational numbers: its determinant is not zero. -/
theorem gauge_det : (Q.gauge n).det ≠ 0 := by
  rw [gauge, Matrix.det_diagonal]
  exact (Finset.prod_pos fun i _ ↦ Q.stretch_pos i.val).ne'

/-- The conjugation identity `U G = G M`, with `G` the diagonal matrix, `M = Q.mat s n t` and
`U = Q.unitMat s n t`. -/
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

/-- The conjugated matrix has band width two, with all entries `-1` on the second superdiagonal. -/
theorem unit_band : ConstantBand 2 (-1) (Q.unitMat s n t) := by
  constructor <;> intro i j h <;> simp only [unitMat, Matrix.of_apply, fiveBand] <;>
    split_ifs <;> omega

/-- The product of the two conjugated integer matrices. -/
def unitProduct := Q.unitMat false n t * Q.unitMat true n t

/-- The conjugation identity for the product of the two matrices. -/
theorem gauge_product : Q.unitProduct n t * Q.gauge n = Q.gauge n * Q.product n t := by
  rw [unitProduct, product, Matrix.mul_assoc, gauge_mat, ← Matrix.mul_assoc, gauge_mat,
    Matrix.mul_assoc]

/-- The product of the conjugated matrices has the same characteristic polynomial as `A * B`. -/
theorem unit_charpoly :
    (Q.unitProduct n t).charpoly = (Q.product n t (R := ℤ)).charpoly :=
  Matrix.charpoly_eq_of_mul_eq_mul (Q.gauge_det n) (Q.gauge_product n t)

/-- The product of the two conjugated matrices has band width four, with all entries `1` on the
fourth superdiagonal. -/
theorem product_band : ConstantBand 4 1 (Q.unitProduct n t) := by
  simpa only [unitProduct, neg_mul_neg, one_mul] using
    (Q.unit_band false n t).mul (Q.unit_band true n t)

end LGT.SU3Vertex.LoopChart.LoopChain

end

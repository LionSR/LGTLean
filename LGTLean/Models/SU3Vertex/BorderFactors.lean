/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.EdgeDescent
import LGTLean.Models.SU3Vertex.GaugeVectors
import LGTLean.Net.Krylov.Border

/-!
# Integer factors for the seventh Casimir operator on a whole sector

The naive kets of a trivalent `SU(3)` vertex are the harmonic polynomials representing the products
`∏_{I ≠ J} N_IJ ^ n_IJ * T_s ^ t`, where `N_IJ` pairs a boson of species `a` on the leg `I` with one
of species `b` on the leg `J` (a directed link `I → J`), and `T_s` is a determinant of three bosons
of species `s`, one on each leg (an unpaired determinant). For `x y : Fin 3 → ℕ` let `|x, y; t⟩` be
the ket `ket (triangle x y) false t` with `t` unpaired determinants of species `a` and, on the edge
opposite the leg `i`, `x i` links of the forward circuit `0 → 1 → 2 → 0` and `y i` links of the
reverse circuit. A `LoopChain` `Q` consists of two triples `x`, `y` of natural numbers, each with a
vanishing entry. The kets `|x + j, y + n - j; t⟩`, `0 ≤ j ≤ n` (`Q.state n t j`), which have `j`
forward and `n - j` reverse circuits more than the residual counts `x`, `y`, form a basis of a
sector of dimension `n + 1`. The signed kets are `e_j = (-1) ^ j |x + j, y + n - j; t⟩`.

Let `T_A`, `T_B` be the determinants of the irreducible annihilation operators of the two species.
Let `A = Q.mat false n t` be the matrix of `T_A T_A†` in the signed kets with `t` unpaired
determinants, and `B = Q.mat true n t` that of `T_B T_B†` in those with `t + 1`, multiplied by the
positive integers `Q.scale false n t` and `Q.scale true n t` that clear the denominators. They are
five-diagonal integer matrices of order `n + 1`; `Q.product n t = A * B`, and `Q.totalScale n t` is
the product of the two integers. Conjugating `A` and `B` by the diagonal matrix with entries
`stretch j = V(x + 1) ⋯ V(x + j)`, where `V(x) = x 0 * x 1 * x 2`, gives integer matrices
`Q.unitMat s n t` whose second superdiagonal is constant `-1`; their product is `Q.unitProduct n t`.
The eigenvalues of `Q.product n t` are `Q.totalScale n t` times the nonzero eigenvalues of the
seventh Casimir operator `C_T` on the sector with `n + 1` circuits, which has dimension `n + 2`. The
matrix acts on coordinates with respect to the differences `e_j - e_{j+1}` of the signed kets of
this sector.

To include the kernel of `C_T`, the last signed ket `e_{n+1}` is added to these differences. Both
integer matrices are enlarged by the same column and a zero row (`border`), which gives matrices
`Q.bordered s n t` of order `n + 2`. The column has at most two nonzero entries, given by the action
of `T_B` on the last ket. The enlarged matrices again have the constant second superdiagonal `-1`,
and the characteristic polynomial of their product `Q.completeMat n t` is `X` times that of
`Q.unitProduct n t`. The polynomial so obtained is the characteristic polynomial of
`Q.totalScale n t • C_T` on the sector.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.tailColumn`, `LGT.SU3Vertex.LoopChart.LoopChain.edgeColumn`:
  the additional column after and before the conjugation by `stretch`.
* `LGT.SU3Vertex.LoopChart.LoopChain.bordered`, `LGT.SU3Vertex.LoopChart.LoopChain.completeMat`: the
  enlarged factors and their product.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.complete_band`,
  `LGT.SU3Vertex.LoopChart.LoopChain.complete_charpoly`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.Band

/-- The column of length `n + 1` with the entry `p` in the last row, `q` in the row before it, and
zero elsewhere. -/
def terminal {R : Type*} [Zero R] (p q : R) (i : Fin (n + 1)) :=
  if i.val = n then p else if i.val + 1 = n then q else 0

/-- The additional column after the conjugation by `stretch`: the entries `-edgeNear (x + n) y t` in
the last row and `-1` in the row before it. -/
def tailColumn {R : Type*} [CommRing R] : Fin (n + 1) → R :=
  terminal n (-edgeNear (rise Q.x n) Q.y t) (-1)

/-- The matrix `Q.unitMat s n t` enlarged by the column `tailColumn` and a zero row, of order
`n + 2`. -/
def bordered := border (Q.unitMat s n t) (Q.tailColumn n t)

/-- The enlarged factors have band width two, with all entries `-1` on the second superdiagonal. -/
theorem bordered_band : ConstantBand 2 (-1) (Q.bordered s n t) := by
  refine (Q.unit_band s n t).border _ (by decide) ?_ ?_ <;> intro i hi <;>
    simp only [tailColumn, terminal] <;> split_ifs <;> first | rfl | omega

/-- The product of the two enlarged factors. It is an integer matrix of order `n + 2`, the dimension
of the sector. -/
def completeMat := Q.bordered false n t * Q.bordered true n t

/-- The product of the enlarged factors is the product `Q.unitProduct n t`, enlarged by the image of
the additional column under the first factor and a zero row. -/
theorem completeMat_eq :
    Q.completeMat n t =
      border (Q.unitProduct n t) (Q.unitMat false n t *ᵥ Q.tailColumn n t) :=
  border_mul _ _ _ _

/-- The product of the enlarged factors has band width four, with all entries `1` on the fourth
superdiagonal. -/
theorem complete_band : ConstantBand 4 1 (Q.completeMat n t) := by
  simpa only [completeMat, neg_mul_neg, one_mul] using
    (Q.bordered_band false n t).mul (Q.bordered_band true n t)

/-- The characteristic polynomial of the product of the enlarged factors is `levelPolynomial`, the
characteristic polynomial of `totalScale • C_T` on the sector. -/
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

/-- The additional column before the conjugation by `stretch`: with `X = x + n` and `V` the product
of three numbers, the entries `-V(X + 1) edgeNear X y t` in the last row and `-V(X + 1) V(X)` in the
row before it. -/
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

/-- The conjugation maps the column `edgeColumn` to `stretch (n + 1)` times the column `tailColumn`.
-/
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

/-- The conjugation identity `U (G v) = G (M v)` for each of the two factors, with `G` the diagonal
matrix with entries `stretch j`, `M = Q.mat s n t` and `U = Q.unitMat s n t`. -/
theorem unit_action (v : Fin (n + 1) → ℂ) :
    (Q.unitMat s n t).map (Int.castRingHom ℂ) *ᵥ Q.encode n v =
      Q.encode n (Q.mat s n t *ᵥ v) := by
  have h := congrArg (fun A ↦ Matrix.map A (Int.castRingHom ℂ)) (Q.gauge_mat s n t)
  rw [Matrix.map_mul, Matrix.map_mul, Q.map_mat] at h
  rw [encode, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, h, mulVec_mulVec]

end LGT.SU3Vertex.LoopChart.LoopChain

end

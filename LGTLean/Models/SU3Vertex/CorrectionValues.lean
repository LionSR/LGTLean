/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.MinorValues
import LGTLean.Models.SU3Vertex.PassiveValues

/-!
# The terms of `T_A` proportional to the number of unpaired determinants

Let `N_IJ = ∑_c a_c(I) b_c(J)` be the pairings of the bosons of the two species `a`, `b` on the legs
`I`, `J` of a trivalent `SU(3)` vertex, and `T_a` the determinant of the nine bosons of species `a`.
Harmonic polynomials are those annihilated by the three operators `∑_c ∂_{a_c(I)} ∂_{b_c(I)}`. The
pairings are represented by nine variables `X_IJ`. For a polynomial `F` in the nine variables,
`IsVertexPolynomial t w F` says that `T_a ^ t * F(N)` is harmonic and has `w (false, i)` bosons `a`
and `w (true, i)` bosons `b` on each leg `i`. The leg factors are
`r_i = w (false, i) + w (true, i) + 1` (`legFactor w i`). Let `H w = r_0 r_1 r_2`. The annihilation
operator `T_A` of the vertex acts on `T_a ^ t * F(N)` as a term that does not depend on `t` and `t`
times an operator `correction t` of second order, the sum of the three two-by-two minors of the
rows, `(t + 1)` times the total degree, and `(t + 1) (t + 2)`.

The predicate `Powers s i j k x y F` says that `F` is an eigenvector, or zero, of the number
operators `X_m ∂_m` of the six directed links, with the eigenvalue `x l` on the link of orientation
`s` opposite the vertex `l` and `y l` on the reversed link. The orientation `false` is the circuit
`i → j → k → i`. For an orientation `s`, `loop s i j k` is the product of the three link variables
of the circuit and `cut s i j k` the product of the three corresponding derivatives. Let
`shift s = loop (!s) * cut s`, which replaces a circuit of orientation `s` by the reverse one, and
let `off` be the restriction to zero diagonal variables.

If `off F` is an eigenvector with the eigenvalues `x` on the circuit `0 → 1 → 2 → 0` and `y` on the
reverse one, then

  `H w * off (correction t F)`
  `  = stay r x y t * off F + drift r x * shift false (off F) + drift r y * shift true (off F)`

with explicit polynomials `stay` and `drift`. In both nearest-neighbour terms the coefficient
depends only on the leg factors and on the links of the removed circuit.

## Main definitions

* `LGT.SU3Vertex.LoopChart.volume`, `LGT.SU3Vertex.LoopChart.perimeter`: the product and the sum of
  three numbers.
* `LGT.SU3Vertex.LoopChart.drift`, `LGT.SU3Vertex.LoopChart.stay`: the coefficients.
* `LGT.SU3Vertex.LoopChart.shift`: the replacement of a circuit by the reverse one.

## Main results

* `LGT.SU3Vertex.LoopChart.IsVertexPolynomial.correction_value`: the formula above.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

section Scalars

variable {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
  (r x y : Fin 3 → R)

/-- The product `r 0 * r 1 * r 2` of three numbers, such as the numbers of links on the three edges
of a circuit or the three leg factors. -/
def volume := r 0 * r 1 * r 2

/-- The sum `x 0 + x 1 + x 2` of three numbers. -/
def perimeter := x 0 + x 1 + x 2

/-- The coefficient `r_0 r_1 + r_1 r_2 + r_2 r_0 - ∑_i r_i (x_i - 1)` of the replacement of one
circuit by the reverse one in `H w` times `correction t`. Here `r` are the leg factors and `x` the
numbers of links on the removed circuit. -/
def drift :=
  r 0 * r 1 + r 1 * r 2 + r 2 * r 0 -
    (r 0 * (x 0 - 1) + r 1 * (x 1 - 1) + r 2 * (x 2 - 1))

/-- The diagonal coefficient in `H w` times `correction t`, with leg factors `r` and link numbers
`x`, `y` on the two circuits: the contributions of the three minors, of the total degree and of the
constant `(t + 1) (t + 2)`. -/
def stay (t : R) :=
  r 2 * minorStay r x y 0 1 2 + r 0 * minorStay r x y 1 2 0 + r 1 * minorStay r x y 2 0 1 +
    volume r * (t + 1) * (perimeter x + perimeter y + (t + 2))

end Scalars

variable {i j k : Fin 3} {w : Bool × Fin 3 → ℕ} {t : ℕ} {F : PairPoly}
variable {x y : Fin 3 → ℂ}

/-- The operator `loop (!s) * cut s`, which replaces a circuit of orientation `s` by the reverse
one. -/
def shift (s : Bool) (F : PairPoly) := loop (!s) 0 1 2 * cut s 0 1 2 F

/-- The number of links that start at `i` is `x k + y j`, on a polynomial whose restriction to zero
diagonal variables is an eigenvector of the link numbers. -/
theorem Powers.off_row_eq (h : Powers false i j k x y (off F)) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    off (rowOp 0 i i F) = C (x k + y j) * off F := by
  have h₁ : X (i, j) * pderiv (i, j) (off F) = C (x k) * off F := h.c
  have h₂ : X (i, k) * pderiv (i, k) (off F) = C (y j) * off F := h.v
  rw [off_row hij hik hjk, h₁, h₂, map_add, add_mul]

/-- The restriction of one two-by-two minor to zero diagonal variables, multiplied by `H w`, on a
harmonic polynomial whose restriction is an eigenvector of the link numbers. -/
theorem IsVertexPolynomial.minor_value (h : IsVertexPolynomial t w F)
    (g : Powers false i j k x y (off F)) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    C (H w) * off (minor i j F) =
      C (legFactor w k) * (C (minorStay (legFactor w) x y i j k) * off F +
      C (legFactor w j - (x k - 1)) * (loop true i j k * cut false i j k (off F)) +
      C (legFactor w i - (y k - 1)) * (loop false i j k * cut true i j k (off F))) := by
  have he : H w = legFactor w k * (legFactor w i * legFactor w j) := by
    have hu : Finset.univ = {k, i, j} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
        simp [hij, hik.symm, hjk.symm])).symm
    have hp : H w = ∏ a, legFactor w a := (Fin.prod_univ_three _).symm
    rw [hp, hu]
    simp [hij, hik.symm, hjk.symm]
  rw [he, map_mul, map_mul, mul_assoc, h.numerator_minor hij hik hjk, g.minor_expansion hij hik hjk]

/-- **The three-term action of the correction**, multiplied by `H w`, on a harmonic polynomial whose
restriction to zero diagonal variables is an eigenvector of the link numbers. -/
theorem IsVertexPolynomial.correction_value (h : IsVertexPolynomial t w F)
    (g : Powers false 0 1 2 x y (off F)) :
    C (H w) * off (correction t F) =
      C (stay (legFactor w) x y t) * off F +
      C (drift (legFactor w) x) * shift false (off F) +
      C (drift (legFactor w) y) * shift true (off F) := by
  have ha : (0 : Fin 3) ≠ 1 := by decide
  have hb : (0 : Fin 3) ≠ 2 := by decide
  have hc : (1 : Fin 3) ≠ 2 := by decide
  rw [correction, minor_symm 0 2, map_add, map_add, map_add, map_add,
    mul_add, mul_add, mul_add, mul_add, h.minor_value g ha hb hc,
    h.minor_value g.rot hc ha.symm hb.symm, h.minor_value g.rot.rot hb.symm hc.symm ha]
  simp only [shift, Bool.not_false, Bool.not_true, map_mul, map_add, map_natCast, map_one,
    map_ofNat, g.off_row_eq ha hb hc, g.rot.off_row_eq hc ha.symm hb.symm,
    g.rot.rot.off_row_eq hb.symm hc.symm ha, loop_rot _ 1 2 0, loop_rot _ 0 1 2,
    cut_rot _ 1 2 0, cut_rot _ 0 1 2, stay, volume, H, drift, perimeter, map_sub]
  ring

end LGT.SU3Vertex.LoopChart

end

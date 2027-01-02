/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CutLoops

/-!
# The factors of the seventh Casimir operator in the link variables

The seventh Casimir operator of arXiv:2407.19181v2, Eq. (67), is `C_T = (T_A T_B)† T_A T_B`. Its
nonzero spectrum is that of `T_A T_B T_B† T_A†`, and hence given by the two operators `T_A T_A†` and
`T_B T_B†`. This file computes the action of `T_A`, `T_B` and of `T_B T_B†` in the six variables of
the chart.

Let `N_IJ = ∑_c a_c(I) b_c(J)` be the pairings of the bosons of the two species `a`, `b` on the legs
`I`, `J` of a trivalent `SU(3)` vertex, and `T_a` the determinant of the nine bosons of species `a`.
Harmonic polynomials are those annihilated by the three operators `∑_c ∂_{a_c(I)} ∂_{b_c(I)}`. The
chart `chart` maps `Fock` to the polynomials in nine variables `X_IJ` (`PairPoly`). It sets the
matrix of the species `a` to the identity, so that `N_IJ` becomes `X_IJ` and `T_a` becomes `1`, and
then sets the three diagonal variables `X_II` to zero; the last step alone is `off`. For a
polynomial `F` in the nine variables, `IsVertexPolynomial t w F` says that `T_a ^ t * F(N)` is
harmonic and has `w (false, i)` bosons `a` and `w (true, i)` bosons `b` on each leg `i`. The leg
factors are `r_i = w (false, i) + w (true, i) + 1` (`legFactor w i`). Let `H w = r_0 r_1 r_2`.

The predicate `Powers s i j k x y F` says that `F` is an eigenvector, or zero, of the number
operators `X_m ∂_m` of the six directed links, with the eigenvalue `x l` on the link of orientation
`s` opposite the vertex `l` and `y l` on the reversed link. The orientation `false` is the circuit
`i → j → k → i`. For an orientation `s`, `loop s i j k` is the product of the three link variables
of the circuit and `cut s i j k` the product of the three corresponding derivatives. The operator
`shift s = loop (!s) * cut s` replaces a circuit of orientation `s` by the reverse one.

Let `F` be such an eigenvector, or zero, with the eigenvalues `x` on the circuit `0 → 1 → 2 → 0` and
`y` on the reverse one. The image under `T_B`, multiplied by `H w`, is the sum of `descent` for the
two orientations, `descent false r x y F + descent true r y x F`, where
`descent s r x y F = near r x y * cut s F - loop (!s) * cut s (cut s F)` and `near` is the
polynomial of `PassiveValues.lean`. The images under `T_A` and under `T_B T_B†`, multiplied by
`H w`, have the five-term form

  `d F + l shift false F - shift false (shift false F) + u shift true F - shift true (shift true F)`

(`five d l u F`). For the species `a` of the unpaired determinants the coefficients are
`activeCenter` and `activeNear`, and for the other species `passiveCenter` and `passiveNear`. In
both cases the coefficient of the two outer terms is `-1`.

## Main definitions

* `LGT.SU3Vertex.LoopChart.activeNear`, `LGT.SU3Vertex.LoopChart.activeCenter`,
  `LGT.SU3Vertex.LoopChart.passiveNear`, `LGT.SU3Vertex.LoopChart.passiveCenter`: the coefficients.

## Main results

* `LGT.SU3Vertex.LoopChart.IsVertexPolynomial.active_value`: the operator `T_A`.
* `LGT.SU3Vertex.LoopChart.IsVertexPolynomial.passive_value`: the operator `T_B`.
* `LGT.SU3Vertex.LoopChart.Powers.passive_pair`: the operator `T_B` after `T_B†`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

section Scalars

variable {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
  (r x y : Fin 3 → R)

/-- The coefficient of the replacement of one circuit by the reverse one in `r_0 r_1 r_2 T_A`, on a
polynomial with `u` unpaired determinants of species `a`, leg factors `r`, numbers of links `x` on
the removed circuit and `y` on the reverse one. -/
def activeNear (u : R) := near r x y - volume (x - 1) + u * drift r x

/-- The diagonal coefficient in `r_0 r_1 r_2 T_A`, on a polynomial with `u` unpaired determinants of
species `a`, leg factors `r` and link numbers `x`, `y` on the two circuits. -/
def activeCenter (u : R) :=
  near r x y * volume x + near r y x * volume y + u * stay r x y u

/-- The coefficient of the replacement of one circuit by the reverse one in `r_0 r_1 r_2 T_B T_B†`,
with leg factors `r`, link numbers `x` on the removed circuit and `y` on the reverse one. -/
def passiveNear := near r x (y + 1) - volume (x + 1)

/-- The diagonal coefficient in `r_0 r_1 r_2 T_B T_B†`, with leg factors `r` and link numbers `x`,
`y` on the two circuits. -/
def passiveCenter :=
  near r (x + 1) y * volume (x + 1) + near r (y + 1) x * volume (y + 1)

end Scalars

/-- The combination of `F` with its images under one or two replacements of a circuit by the reverse
one, in either direction, with the coefficients `d`; `l` and `-1`; `u` and `-1`. -/
def five (d l u : ℂ) (F : PairPoly) :=
  C d * F + (C l * shift false F - shift false (shift false F)) +
    (C u * shift true F - shift true (shift true F))

variable {i j k : Fin 3} {w : Bool × Fin 3 → ℕ} {t : ℕ} {F : PairPoly}
variable {x y : Fin 3 → ℂ}

/-- The image under the chart of `H w` times the determinant of the derivatives of species `a` on
the harmonic polynomial `T_a ^ t * F(N)` of weight `w`, if `off F` is an eigenvector of the link
numbers: a five-term combination. -/
theorem IsVertexPolynomial.active_value (h : IsVertexPolynomial t w F)
    (g : Powers false 0 1 2 x y (off F)) :
    C (H w) * chart (tripleDeriv false (pairFun false t F)) =
      five (activeCenter (legFactor w) x y t) (activeNear (legFactor w) x y t)
        (activeNear (legFactor w) y x t) (off F) := by
  have g' : Powers true 0 1 2 y x (off F) := g.flip
  rw [chart_active, mul_add, mul_left_comm, h.numerator, g.passive_expansion, mul_add,
    g.boundary_descent, g'.boundary_descent, mul_left_comm (C (H w)), h.correction_value g]
  simp only [five, activeCenter, activeNear, map_add, map_sub, map_mul, map_natCast]
  ring

/-- The image under the chart of `H w` times the determinant of the derivatives of species `b` on
the harmonic polynomial `T_a ^ t * F(N)` of weight `w`, if `off F` is an eigenvector of the link
numbers: the sum of the terms `descent` for the two orientations. -/
theorem IsVertexPolynomial.passive_value (h : IsVertexPolynomial t w F)
    (g : Powers false 0 1 2 x y (off F)) :
    C (H w) * chart (tripleDeriv true (pairFun false t F)) =
      descent false (legFactor w) x y (off F) + descent true (legFactor w) y x (off F) := by
  rw [h.chart_passive, g.passive_expansion]

/-- The operator `descent` for the two orientations, applied to the products of `F` with the two
circuits, which are the terms of `T_B† F`, each with its own link numbers. The sum is a five-term
combination with the coefficients `passiveCenter` and `passiveNear`. -/
theorem Powers.passive_pair (g : Powers false 0 1 2 x y F) (r : Fin 3 → ℂ) :
    (descent false r (x + 1) y (loop false 0 1 2 * F) +
      descent true r y (x + 1) (loop false 0 1 2 * F)) +
    (descent false r x (y + 1) (loop true 0 1 2 * F) +
      descent true r (y + 1) x (loop true 0 1 2 * F)) =
    five (passiveCenter r x y) (passiveNear r x y) (passiveNear r y x) F := by
  have g' : Powers true 0 1 2 y x F := g.flip
  have hx := g.created_descent r
  have hy := g'.created_descent r
  rw [Bool.not_false] at hx
  rw [Bool.not_true] at hy
  rw [add_add_add_comm, hx, add_comm (descent true r _ _ _), hy, five, passiveCenter,
    passiveNear, passiveNear, map_add, add_mul]
  abel

end LGT.SU3Vertex.LoopChart

end

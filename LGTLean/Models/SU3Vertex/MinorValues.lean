/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.OrderedMinor
import LGTLean.Models.SU3Vertex.ChartAction

/-!
# A two-by-two minor on an eigenvector of the link numbers

Let `N_IJ = ∑_c a_c(I) b_c(J)` be the pairings of the bosons of the two species `a`, `b` on the legs
`I`, `J` of a trivalent `SU(3)` vertex, and `T_a` the determinant of the nine bosons of species `a`.
Harmonic polynomials are those annihilated by the three operators `∑_c ∂_{a_c(I)} ∂_{b_c(I)}`. The
pairings are represented by nine variables `X_IJ`. For a polynomial `F` in the nine variables,
`IsVertexPolynomial t w F` says that `T_a ^ t * F(N)` is harmonic and has `w (false, i)` bosons `a`
and `w (true, i)` bosons `b` on each leg `i`. The leg factors are
`r_i = w (false, i) + w (true, i) + 1` (`legFactor w i`). For two rows `i, j` the operator
`minorNum w i j k` in the six off-diagonal variables represents `r_i r_j` times the minor
`∑_{a,b} (X_ia X_jb - X_ja X_ib) ∂_ia ∂_jb` (`minor i j`) on such polynomials.

The predicate `Powers s i j k x y F` says that `F` is an eigenvector, or zero, of the number
operators `X_m ∂_m` of the six directed links, with the eigenvalue `x l` on the link of orientation
`s` opposite the vertex `l` and `y l` on the reversed link. The orientation `false` is the circuit
`i → j → k → i`. For an orientation `s`, `loop s i j k` is the product of the three link variables
of the circuit and `cut s i j k` the product of the three corresponding derivatives.

On an eigenvector `F` with the eigenvalues `x` on the circuit `i → j → k → i` and `y` on the reverse
one, for distinct `i, j, k`,

  `minorNum w i j k F = S F + (r_j - x_k + 1) loop true (cut false F)`
  `                         + (r_i - y_k + 1) loop false (cut true F)`,

with an explicit polynomial `S` in `r`, `x`, `y` (`minorStay`). The last two terms replace a circuit
by the reverse one.

## Main definitions

* `LGT.SU3Vertex.LoopChart.minorStay`: the diagonal coefficient `S`.

## Main results

* `LGT.SU3Vertex.LoopChart.Powers.minor_expansion`: the formula above.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable {i j k : Fin 3} {w : Bool × Fin 3 → ℕ} {t : ℕ} {F : PairPoly}
variable {x y : Fin 3 → ℂ}

/-- The coefficient of `F` itself in the action of `minorNum w i j k` on an eigenvector `F` of the
link numbers, with leg factors `r` and eigenvalues `x`, `y` on the two circuits. -/
def minorStay {R : Type*} [Add R] [Sub R] [Mul R] [One R]
    (r x y : Fin 3 → R) (i j k : Fin 3) : R :=
  r i * r j * (x k * y k + x k * x i + y j * y k) -
    x k * y k * (y i * (x j + 1) + x i * (y j + 1)) + r j * x k * y k +
    r j * y j * y k * (x i + 1) + r i * x i * x k * (y j + 1)

/-- The operator `minorNum w i j k` with each power of the off-diagonal variables next to the
derivatives that it multiplies, which is the form used for the normal ordering. -/
theorem minor_pack (w : Bool × Fin 3 → ℕ) (i j k : Fin 3) (F : PairPoly) :
    minorNum w i j k F =
      C (legFactor w i) * C (legFactor w j) * diagonalMinor i j k F -
      X (j, i) * X (i, j) * reroute i j k (reroute j k i F) +
      C (legFactor w j) * (X (j, i) * X (i, j) * contract i j F) +
      C (legFactor w j) * (X (j, i) * X (i, k) * pderiv (j, k) (reroute i j k F)) +
      C (legFactor w i) * (X (j, k) * X (i, j) * pderiv (i, k) (reroute j k i F)) := by
  unfold minorNum
  ring

/-- **The action of a minor on an eigenvector of the link numbers**, with the leg factors of `i` and
`j` cleared: the three terms keep the exponents, or replace one circuit by the reverse one. -/
theorem Powers.minor_expansion (h : Powers false i j k x y F)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (w : Bool × Fin 3 → ℕ) :
    minorNum w i j k F =
      C (minorStay (legFactor w) x y i j k) * F +
      C (legFactor w j - (x k - 1)) * (loop true i j k * cut false i j k F) +
      C (legFactor w i - (y k - 1)) * (loop false i j k * cut true i j k F) := by
  have hx := (h.after_cut hij hik hjk).c
  have hy := (h.flip.after_cut hij hik hjk).c
  obtain ⟨ha, hb, hc, hu, hv, hw⟩ := h
  simp only [arrow, Counts, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
    Pi.sub_apply, Pi.one_apply] at ha hb hc hu hv hw hx hy
  rw [minor_pack, diagonalMinor_eq hij hik hjk, contract_number hij, cross_left hij hik hjk,
    cross_right hij hik hjk, cross_both hij hik hjk]
  simp only [number_C, number_add, ha, hb, hc, hu, hv, hw, hx, hy]
  simp only [minorStay, map_add, map_mul, map_sub, map_one]
  ring

/-- The minor of two rows is symmetric in the two rows. -/
theorem minor_symm (i j : Fin 3) (F : PairPoly) :
    minor i j F = minor j i F := by
  unfold minor
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [pderiv_comm (i, b)]
  ring

end LGT.SU3Vertex.LoopChart

end

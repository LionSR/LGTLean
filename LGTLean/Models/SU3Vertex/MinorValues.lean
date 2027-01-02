/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.OrderedMinor
import LGTLean.Models.SU3Vertex.ChartAction

/-!
# Three terms for one minor

For either direction the off-diagonal factor of a minor is just
a leg size less the occupation of the opposite link, plus one.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable {i j k : Fin 3} {w : Bool × Fin 3 → ℕ} {t : ℕ} {F : PairPoly}
variable {x y : Fin 3 → ℂ}

/-- Unshifted part of the minor, with its two leg factors cleared. -/
def minorStay {R : Type*} [Add R] [Sub R] [Mul R] [One R]
    (r x y : Fin 3 → R) (i j k : Fin 3) : R :=
  r i * r j * (x k * y k + x k * x i + y j * y k) -
    x k * y k * (y i * (x j + 1) + x i * (y j + 1)) + r j * x k * y k +
    r j * y j * y k * (x i + 1) + r i * x i * x k * (y j + 1)

theorem minor_pack (w : Bool × Fin 3 → ℕ) (i j k : Fin 3) (F : PairPoly) :
    minorNum w i j k F =
      C (legFactor w i) * C (legFactor w j) * diagonalMinor i j k F -
      X (j, i) * X (i, j) * reroute i j k (reroute j k i F) +
      C (legFactor w j) * (X (j, i) * X (i, j) * contract i j F) +
      C (legFactor w j) * (X (j, i) * X (i, k) * pderiv (j, k) (reroute i j k F)) +
      C (legFactor w i) * (X (j, k) * X (i, j) * pderiv (i, k) (reroute j k i F)) := by
  unfold minorNum
  ring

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

theorem minor_symm (i j : Fin 3) (F : PairPoly) :
    minor i j F = minor j i F := by
  unfold minor
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [pderiv_comm (i, b)]
  ring

end LGT.SU3Vertex.LoopChart

end

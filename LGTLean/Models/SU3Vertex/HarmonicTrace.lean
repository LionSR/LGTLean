/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.LoopChart

/-!
# The trace equation on the chart

The Euler equations remove all terms using a diagonal derivative at
the traced leg. The rest is the sum over the two ways of joining an
incoming and an outgoing link, and two terms with a diagonal variable.
Only these last two can affect the next normal derivative.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable {i j k : Fin 3} {w : Bool × Fin 3 → ℕ} {t : ℕ} {F : PairPoly}

/-- The chart polynomial has the indicated weight and is harmonic. -/
def IsVertexPolynomial (t : ℕ) (w : Bool × Fin 3 → ℕ) (F : PairPoly) : Prop :=
  pairFun false t F ∈ harmonicFunctions false t w

theorem IsVertexPolynomial.row (h : IsVertexPolynomial t w F) (i : Fin 3) :
    rowOp t i i F = C (w (false, i) : ℂ) * F := by
  have he := replaceLeg_self h.1 false i
  rw [replaceLeg_pairFun, C_mul_pairFun] at he
  simpa only [coordinates_pairFun] using congrArg coordinates he

theorem IsVertexPolynomial.col (h : IsVertexPolynomial t w F) (i : Fin 3) :
    colOp i i F = C (w (true, i) : ℂ) * F := by
  have he := replaceLeg_self h.1 (!false) i
  rw [replaceLeg_not_pairFun, C_mul_pairFun] at he
  simpa only [coordinates_pairFun, Bool.not_false] using congrArg coordinates he

theorem IsVertexPolynomial.unpair_zero (h : IsVertexPolynomial t w F) (i : Fin 3) :
    unpairOp t i i F = 0 := by
  have he := mem_harmonic.mp h.2.2 i
  rw [trace_eq_unpair false, unpair_pairFun] at he
  simpa only [coordinates_pairFun, map_zero] using congrArg coordinates he

/-- The three number denominators on one application of a triple. -/
def legFactor (w : Bool × Fin 3 → ℕ) (i : Fin 3) : ℂ :=
  w (false, i) + (w (true, i) : ℂ) + 1

/-- A first normal derivative. -/
def normal (i : Fin 3) := pderiv (R := ℂ) (i, i)

/-- Remove one link in each direction on an edge. -/
def contract (j k : Fin 3) (F : PairPoly) :=
  pderiv (j, k) (pderiv (k, j) F)

/-- Eliminate a visit to `i`, in either direction. -/
def reroute (i j k : Fin 3) (F : PairPoly) :=
  X (j, k) * pderiv (i, k) (pderiv (j, i) F) +
  X (k, j) * pderiv (i, j) (pderiv (k, i) F)

theorem sum_three {R : Type*} [AddCommMonoid R] (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : Fin 3 → R) : ∑ r, f r = f i + f j + f k := by
  have he : Finset.univ = {i, j, k} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hij, hik, hjk])).symm
  rw [he]
  simp [hij, hik, hjk, add_assoc]

/-- **The trace equation**, with the sum reduced to four terms. -/
theorem IsVertexPolynomial.trace (h : IsVertexPolynomial t w F)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    C (legFactor w i) * normal i F - X (i, i) * normal i (normal i F) +
      reroute i j k F + X (j, j) * contract i j F + X (k, k) * contract i k F = 0 := by
  have hr := congrArg (normal i) (h.row i)
  have hc := congrArg (normal i) (h.col i)
  have hz := h.unpair_zero i
  simp only [rowOp, colOp, unpairOp, ite_true, sum_three hij hik hjk, normal, map_add,
    Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_apply, Prod.mk.injEq, hij.symm,
    hik.symm, and_true, true_and, ite_false, smul_eq_mul,
    map_ofNat, pderiv_comm (i, i) (i, j), pderiv_comm (i, i) (i, k)] at hr hc hz
  simp only [legFactor, map_add, map_one, normal, reroute, contract]
  linear_combination hz - hr - hc

end LGT.SU3Vertex.LoopChart

end

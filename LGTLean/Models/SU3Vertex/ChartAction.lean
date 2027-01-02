/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ClearNormals
import LGTLean.Models.SU3Vertex.BoundaryMinors

/-!
# A formula for both triples with no normal derivatives

All operations on the right are in the six-variable coordinate ring.
This avoids expanding the harmonic projection and applies to every
sector including small or zero link powers.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable {i j k : Fin 3} {w : Bool × Fin 3 → ℕ} {t : ℕ} {F : PairPoly}

/-- Numerator of the passive determinant of annihilators. -/
def passiveNum (w : Bool × Fin 3 → ℕ) (F : PairPoly) :=
  let a := C (legFactor w 0)
  let b := C (legFactor w 1)
  let c := C (legFactor w 2)
  C (H w) * (cycle 1 0 2 F + cycle 2 0 1 F) +
    b * c * contract 1 2 (reroute 0 1 2 F) +
    c * a * contract 2 0 (reroute 1 2 0 F) +
    a * b * contract 0 1 (reroute 2 0 1 F) +
    c * reroute 0 1 2 (contract 1 2 F) +
    b * contract 0 1 (reroute 2 0 1 F) +
    c * contract 2 0 (reroute 1 2 0 F) -
    reroute 0 1 2 (reroute 1 2 0 (reroute 2 0 1 F))

/-- Numerator of each two-row term in the shift formula. -/
def minorNum (w : Bool × Fin 3 → ℕ) (i j k : Fin 3) (F : PairPoly) :=
  let a := C (legFactor w i)
  let b := C (legFactor w j)
  a * b * diagonalMinor i j k F -
    X (j, i) * X (i, j) *
      (reroute i j k (reroute j k i F) - b * contract i j F) +
    b * X (j, i) * X (i, k) * pderiv (j, k) (reroute i j k F) +
    a * X (j, k) * X (i, j) * pderiv (i, k) (reroute j k i F)

namespace IsVertexPolynomial

variable (h : IsVertexPolynomial t w F)

include h

theorem numerator :
    C (H w) * off (omega F) = passiveNum w (off F) := by
  have h₁ := h.clear_contract (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have h₂ := h.clear_contract (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
  have h₃ := h.clear_contract (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
  have ht := h.clear_three
  rw [omega, map_sub, map_sub, map_sub, map_add, map_add,
    off_contract (by decide : (1 : Fin 3) ≠ 2), off_contract (by decide : (0 : Fin 3) ≠ 1),
    off_contract (by decide : (0 : Fin 3) ≠ 2), contract_symm 0 2,
    off_cycle (by decide : (1 : Fin 3) ≠ 0) (by decide) (by decide),
    off_cycle (by decide : (2 : Fin 3) ≠ 0) (by decide) (by decide)]
  simp only [passiveNum, H, map_mul] at ht ⊢
  linear_combination ht - C (legFactor w 1) * C (legFactor w 2) * h₁ -
    C (legFactor w 2) * C (legFactor w 0) * h₂ -
    C (legFactor w 0) * C (legFactor w 1) * h₃

theorem numerator_minor (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    C (legFactor w i) * C (legFactor w j) * off (minor i j F) = minorNum w i j k (off F) := by
  have h₁ := congrArg (pderiv (j, k)) (h.clear_one hij hik hjk)
  have h₂ := congrArg (pderiv (i, k)) (h.clear_one hjk hij.symm hik.symm)
  simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero, map_neg] at h₁ h₂
  rw [off_minor hij hik hjk, minorNum]
  dsimp only
  linear_combination -X (j, i) * X (i, j) * h.clear_two hij hik hjk -
    C (legFactor w j) * X (j, i) * X (i, k) * h₁ -
    C (legFactor w i) * X (j, k) * X (i, j) * h₂

theorem chart_passive :
    C (H w) * chart (tripleDeriv true (pairFun false t F)) = passiveNum w (off F) := by
  rw [passive, chart_pairFun, h.numerator]

end IsVertexPolynomial

end LGT.SU3Vertex.LoopChart

end

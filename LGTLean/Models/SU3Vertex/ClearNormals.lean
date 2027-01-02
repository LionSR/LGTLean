/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.PassiveTriple

/-!
# Transverse derivatives of a harmonic polynomial with cleared denominators

The variables of the polynomial ring `Fock` are the bosons `a_c(I)` and `b_c(I)` of two species,
`c : Fin 3`, on the three legs `I : Fin 3` of a trivalent `SU(3)` vertex; derivatives are the
annihilation operators. The pairings are `N_IJ = ∑_c a_c(I) b_c(J)` (`pair false I J`), and `T_s`
denotes the determinant of the matrix of the variables of species `s` (`triple s`). For a polynomial
`F` in the nine variables, `IsVertexPolynomial t w F` says that `T_a ^ t * F(N)` is harmonic and has
`w (false, i)` bosons `a` and `w (true, i)` bosons `b` on each leg `i`. The leg factors are
`r_i = w (false, i) + w (true, i) + 1` (`legFactor w i`). The derivative `∂_ii = ∂/∂X_ii` is
`normal i`. For distinct `i, j, k` let `R_i = X_jk ∂_ik ∂_ji + X_kj ∂_ij ∂_ki` (`reroute i j k`),
which replaces a path of two links through `i` by the direct link, and let `K_jk = ∂_jk ∂_kj`
(`contract j k`). Restriction to zero diagonal variables `X_II` is `off`.

The harmonic equations determine the restrictions of the derivatives `∂_ii F`, `∂_ii ∂_jj F` and
`∂_00 ∂_11 ∂_22 F` by `F₀ = off F`. This file solves them in closed form, multiplied by the leg
factors: for distinct `i, j, k`

  `r_i off (∂_ii F) = -R_i F₀`,
  `r_i r_j off (∂_ii ∂_jj F) = R_i R_j F₀ - r_j K_ij F₀`,

and `H w` times the restriction of `∂_00 ∂_11 ∂_22 F` is `-R_0 R_1 R_2 F₀` plus three terms with one
operator `K` and one operator `R`.

## Main definitions

* `LGT.SU3Vertex.LoopChart.H`: the product `r_0 r_1 r_2` of the leg factors.

## Main results

* `LGT.SU3Vertex.LoopChart.IsVertexPolynomial.clear_one`,
  `LGT.SU3Vertex.LoopChart.IsVertexPolynomial.clear_two`,
  `LGT.SU3Vertex.LoopChart.IsVertexPolynomial.clear_three`: the three solutions.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable {i j k : Fin 3} {w : Bool × Fin 3 → ℕ} {t : ℕ} {F : PairPoly}

@[simp] theorem contract_C (j k : Fin 3) (z : ℂ) (F : PairPoly) :
    contract j k (C z * F) = C z * contract j k F := by
  simp [contract, Derivation.leibniz]

@[simp] theorem reroute_C (i j k : Fin 3) (z : ℂ) (F : PairPoly) :
    reroute i j k (C z * F) = C z * reroute i j k F := by
  simp [reroute, Derivation.leibniz]
  ring

theorem reroute_sub (i j k : Fin 3) (F G : PairPoly) :
    reroute i j k (F - G) = reroute i j k F - reroute i j k G := by
  simp only [reroute, map_sub]
  ring

theorem reroute_neg (i j k : Fin 3) (F : PairPoly) :
    reroute i j k (-F) = -reroute i j k F := by simp [reroute]; ring

theorem contract_neg (j k : Fin 3) (F : PairPoly) :
    contract j k (-F) = -contract j k F := by simp [contract]

theorem contract_symm (j k : Fin 3) (F : PairPoly) :
    contract j k F = contract k j F := pderiv_comm _ _ _

theorem reroute_symm (i j k : Fin 3) (F : PairPoly) :
    reroute i j k F = reroute i k j F := add_comm _ _

theorem off_cycle (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (F : PairPoly) :
    off (cycle i j k F) = cycle i j k (off F) := by
  simp only [cycle, d_off hij, d_off hjk, d_off hik.symm]

/-- The product of the three leg factors `w (false, i) + w (true, i) + 1`. It clears the
denominators of a determinant of irreducible annihilation operators applied to a polynomial of
weight `w`. -/
def H (w : Bool × Fin 3 → ℕ) : ℂ := legFactor w 0 * legFactor w 1 * legFactor w 2

theorem legFactor_ne_zero (w : Bool × Fin 3 → ℕ) (i : Fin 3) : legFactor w i ≠ 0 := by
  unfold legFactor
  exact_mod_cast (show w (false, i) + w (true, i) + 1 ≠ 0 by omega)

theorem H_ne_zero (w : Bool × Fin 3 → ℕ) : H w ≠ 0 :=
  mul_ne_zero (mul_ne_zero (legFactor_ne_zero _ _) (legFactor_ne_zero _ _))
    (legFactor_ne_zero _ _)

namespace IsVertexPolynomial

variable (h : IsVertexPolynomial t w F)

include h

/-- The first transverse derivative: `r_i off (∂_ii F) = -R_i (off F)`, with `R_i` the operator
`reroute i j k`. -/
theorem clear_one (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    C (legFactor w i) * off (normal i F) = -reroute i j k (off F) :=
  eq_neg_of_add_eq_zero_left (h.single hij hik hjk)

/-- The second mixed transverse derivative:
`r_i r_j off (∂_ii ∂_jj F) = R_i R_j (off F) - r_j ∂_ij ∂_ji (off F)`, with `R_i = reroute i j k`
and `R_j = reroute j k i`. -/
theorem clear_two (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    C (legFactor w i) * C (legFactor w j) * off (normal i (normal j F)) =
      reroute i j k (reroute j k i (off F)) - C (legFactor w j) * contract i j (off F) := by
  have he := congrArg (reroute i j k) (h.clear_one hjk hij.symm hik.symm)
  rw [reroute_C, reroute_neg] at he
  linear_combination C (legFactor w j) * h.double hij hik hjk - he

/-- The derivative `∂_jk ∂_kj` of the first transverse derivative at `i`, with the leg factor of `i`
cleared. -/
theorem clear_contract (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    C (legFactor w i) * contract j k (off (normal i F)) =
      -contract j k (reroute i j k (off F)) := by
  rw [← contract_C, h.clear_one hij hik hjk, contract_neg]

/-- The third mixed transverse derivative: `r_0 r_1 r_2` times the restriction of `∂_00 ∂_11 ∂_22 F`
in terms of the restriction of `F` and its derivatives in the off-diagonal variables. -/
theorem clear_three :
    C (H w) * off (normal 0 (normal 1 (normal 2 F))) =
      -(reroute 0 1 2 (reroute 1 2 0 (reroute 2 0 1 (off F)))) +
        C (legFactor w 2) * reroute 0 1 2 (contract 1 2 (off F)) +
        C (legFactor w 1) * contract 0 1 (reroute 2 0 1 (off F)) +
        C (legFactor w 2) * contract 2 0 (reroute 1 2 0 (off F)) := by
  have he := congrArg (reroute 0 1 2) (h.clear_two (i := 1) (j := 2) (k := 0)
    (by decide) (by decide) (by decide))
  rw [mul_assoc, reroute_C, reroute_C, reroute_sub, reroute_C] at he
  have ht := h.triple (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  rw [contract_symm 0 2] at ht
  rw [H, map_mul, map_mul]
  linear_combination C (legFactor w 1) * C (legFactor w 2) * ht - he -
    C (legFactor w 1) * h.clear_contract (i := 2) (j := 0) (k := 1)
      (by decide) (by decide) (by decide) -
    C (legFactor w 2) * h.clear_contract (i := 1) (j := 2) (k := 0)
      (by decide) (by decide) (by decide)

end IsVertexPolynomial

end LGT.SU3Vertex.LoopChart

end

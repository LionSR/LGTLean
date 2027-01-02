/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.HarmonicTrace

/-!
# Transverse derivatives of a harmonic polynomial on the chart

The variables of the polynomial ring `Fock` are the bosons `a_c(I)` and `b_c(I)` of two species,
`c : Fin 3`, on the three legs `I : Fin 3` of a trivalent `SU(3)` vertex; derivatives are the
annihilation operators. The pairings are `N_IJ = ∑_c a_c(I) b_c(J)` (`pair false I J`), and `T_s`
denotes the determinant of the matrix of the variables of species `s` (`triple s`). Harmonic means
annihilated by the three trace operators `∑_c ∂_{a_c(I)} ∂_{b_c(I)}`. For a polynomial `F` in the
nine variables, `IsVertexPolynomial t w F` says that `T_a ^ t * F(N)` is harmonic and has
`w (false, i)` bosons `a` and `w (true, i)` bosons `b` on each leg `i`. The leg factors are
`r_i = w (false, i) + w (true, i) + 1` (`legFactor w i`). The derivative `∂_ii = ∂/∂X_ii` is
`normal i`. For distinct `i, j, k` let `R_i = X_jk ∂_ik ∂_ji + X_kj ∂_ij ∂_ki` (`reroute i j k`),
which replaces a path of two links through `i` by the direct link, and let `K_jk = ∂_jk ∂_kj`
(`contract j k`). The restriction to zero diagonal variables `X_II` is `off`.

The harmonic equations and their derivatives in the diagonal variables, restricted to zero diagonal
variables, give for distinct `i, j, k`, with `F₀ = off F`,

  `r_i off (∂_ii F) = -R_i F₀`,
  `r_i off (∂_ii ∂_jj F) = -R_i off (∂_jj F) - K_ij F₀`,
  `r_i off (∂_ii ∂_jj ∂_kk F) = -R_i off (∂_jj ∂_kk F) - K_ij off (∂_kk F) - K_ik off (∂_jj F)`.

Since the leg factors `r_i` do not vanish, this triangular system determines all derivatives of `F`
at most linear in each of `∂_00`, `∂_11`, `∂_22` from the restriction `F₀`. A determinant of
derivatives `∂_IJ` contains no others.

## Main results

* `LGT.SU3Vertex.LoopChart.IsVertexPolynomial.single`,
  `LGT.SU3Vertex.LoopChart.IsVertexPolynomial.double`,
  `LGT.SU3Vertex.LoopChart.IsVertexPolynomial.triple`: the three equations, with all terms on one
  side.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable {i j k : Fin 3} {w : Bool × Fin 3 → ℕ} {t : ℕ} {F : PairPoly}

/-- Restriction to zero diagonal variables commutes with `∂_jk ∂_kj` for `j ≠ k`. -/
theorem off_contract (hjk : j ≠ k) (F : PairPoly) :
    off (contract j k F) = contract j k (off F) := by
  rw [contract, contract, d_off hjk.symm, d_off hjk]

/-- Restriction to zero diagonal variables commutes with `reroute i j k` for distinct `i, j, k`. -/
theorem off_reroute (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (F : PairPoly) :
    off (reroute i j k F) = reroute i j k (off F) := by
  simp only [reroute, map_add, map_mul, off_X, hjk, hjk.symm, ite_false, d_off hik,
    d_off hij.symm, d_off hij, d_off hik.symm]

theorem normal_contract (r j k : Fin 3) (F : PairPoly) :
    normal r (contract j k F) = contract j k (normal r F) := by
  rw [normal, contract, pderiv_comm, pderiv_comm (r, r) (k, j), contract]

theorem normal_reroute (i : Fin 3) (hjk : j ≠ k) (r : Fin 3) (F : PairPoly) :
    normal r (reroute i j k F) = reroute i j k (normal r F) := by
  have h₁ : (j, k) ≠ (r, r) := by grind
  have h₂ : (k, j) ≠ (r, r) := by grind
  simp only [normal, reroute, map_add, Derivation.leibniz, pderiv_X, Pi.single_apply, h₁, h₂,
    ite_false, smul_eq_mul, mul_zero, add_zero]
  rw [pderiv_comm (r, r) (i, k), pderiv_comm (r, r) (i, j), pderiv_comm (r, r) (j, i),
    pderiv_comm (r, r) (k, i)]

theorem normal_comm (i j : Fin 3) (F : PairPoly) :
    normal i (normal j F) = normal j (normal i F) := pderiv_comm _ _ _

theorem normal_mul_C (i : Fin 3) (c : ℂ) (F : PairPoly) :
    normal i (C c * F) = C c * normal i F := by
  simp [normal, Derivation.leibniz]

theorem normal_mul_X (i j : Fin 3) (F : PairPoly) :
    normal i (X (j, j) * F) = X (j, j) * normal i F + if j = i then F else 0 := by
  simp [normal, Derivation.leibniz, Pi.single_apply]

@[simp] theorem off_C (z : ℂ) : off (C z) = C z := by simp [off]

namespace IsVertexPolynomial

variable (h : IsVertexPolynomial t w F)

include h

/-- The first transverse derivative: `r_i off (∂_ii F) + R_i (off F) = 0`, with `R_i` the operator
`reroute i j k`. -/
theorem single (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    C (legFactor w i) * off (normal i F) + reroute i j k (off F) = 0 := by
  simpa only [map_add, map_mul, off_C, map_sub, off_X, ite_true, zero_mul, sub_zero, add_zero,
    map_zero, off_reroute hij hik hjk] using congrArg off (h.trace hij hik hjk)

/-- The second mixed transverse derivative:
`r_i off (∂_ii ∂_jj F) + R_i off (∂_jj F) + ∂_ij ∂_ji (off F) = 0`, with `R_i` the operator
`reroute i j k`. -/
theorem double (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    C (legFactor w i) * off (normal i (normal j F)) + reroute i j k (off (normal j F)) +
      contract i j (off F) = 0 := by
  have he := congrArg (normal j) (h.trace hij hik hjk)
  simp only [map_add, map_sub, normal_mul_C, normal_mul_X, normal_reroute i hjk, hij,
    hjk.symm, ite_true, ite_false, add_zero, map_zero, normal_comm j i] at he
  simpa only [map_add, map_mul, map_sub, off_C, off_X, ite_true, zero_mul, sub_zero,
    add_zero, zero_add, map_zero, off_reroute hij hik hjk, off_contract hij] using congrArg off he

/-- The third mixed transverse derivative: `r_i off (∂_ii ∂_jj ∂_kk F) + R_i off (∂_jj ∂_kk F) +
∂_ij ∂_ji off (∂_kk F) + ∂_ik ∂_ki off (∂_jj F) = 0`, with `R_i` the operator `reroute i j k`. -/
theorem triple (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    C (legFactor w i) * off (normal i (normal j (normal k F))) +
      reroute i j k (off (normal j (normal k F))) +
      contract i j (off (normal k F)) + contract i k (off (normal j F)) = 0 := by
  have he := congrArg (normal j) (congrArg (normal k) (h.trace hij hik hjk))
  simp only [map_add, map_sub, normal_mul_C, normal_mul_X, normal_reroute i hjk,
    normal_contract, hij, hik, hjk, hjk.symm, ite_true, ite_false, add_zero,
    map_zero, normal_comm j i, normal_comm k i] at he
  simpa only [map_add, map_mul, map_sub, off_C, off_X, ite_true, zero_mul, sub_zero,
    zero_add, map_zero, off_reroute hij hik hjk, off_contract hij, off_contract hik]
    using congrArg off he

end IsVertexPolynomial

end LGT.SU3Vertex.LoopChart

end

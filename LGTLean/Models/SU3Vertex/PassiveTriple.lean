/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.NormalDerivatives
import LGTLean.Models.SU3Vertex.TwoCycles

/-!
# The determinant of derivatives of the species without unpaired determinants

The variables of the polynomial ring `Fock` are the bosons `a_c(I)` and `b_c(I)` of two species,
`c : Fin 3`, on the three legs `I : Fin 3` of a trivalent `SU(3)` vertex; derivatives are the
annihilation operators. The pairings are `N_IJ = ∑_c a_c(I) b_c(J)` (`pair false I J`), and `T_s`
denotes the determinant of the matrix of the variables of species `s` (`triple s`). Consider a
polynomial `T_a ^ t * F(N)` with `F` a polynomial in nine variables `X_IJ` (`pairFun false t F`).
The determinant of the derivatives of species `b` (`tripleDeriv true`), which is the annihilation
operator `T_B` on harmonic polynomials, acts on it by Cayley's operator `Ω = det (∂/∂X_IJ)`
(`omega`):

  `tripleDeriv true (T_a ^ t * F(N)) = T_a ^ (t + 1) * (Ω F)(N)`.

The operator `Ω` is written as `∂_00 ∂_11 ∂_22 + C_102 + C_201 - ∂_00 K_12 - ∂_11 K_02 - ∂_22 K_01`,
where `C_ijk = ∂_ij ∂_jk ∂_ki` (`cycle i j k`) and `K_jk = ∂_jk ∂_kj` (`contract j k`), which
separates the diagonal derivatives `∂_ii` (`normal i`) from the derivatives in the six off-diagonal
variables.

## Main definitions

* `LGT.SU3Vertex.LoopChart.omega`: Cayley's operator.

## Main results

* `LGT.SU3Vertex.LoopChart.passive`: the formula above.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

/-- A signed sum over the permutations of three elements, written out. -/
theorem alternating_three {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : Fin 3 → Fin 3 → Fin 3 → V) :
    (∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) • f (τ 0) (τ 1) (τ 2)) =
      f 0 1 2 + f 1 2 0 + f 2 0 1 - f 0 2 1 - f 2 1 0 - f 1 0 2 := by
  have hu : Finset.univ = ({1, forwardPerm, forwardPerm.symm, Equiv.swap 1 2,
      Equiv.swap 0 2, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have hs : Equiv.Perm.sign forwardPerm.symm = 1 := by
    change Equiv.Perm.sign forwardPerm⁻¹ = _
    rw [map_inv, sign_forwardPerm, inv_one]
  simp only [map_one, hs, sign_forwardPerm, Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2),
    Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2),
    Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1), Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, one_smul, neg_smul]
  change f 0 1 2 + (f 1 2 0 + (f 2 0 1 + (-f 0 2 1 + (-f 2 1 0 + -f 1 0 2)))) = _
  abel

/-- The product `∂_ij ∂_jk ∂_ki` of the derivatives along a circuit `i → j → k → i`. -/
def cycle (i j k : Fin 3) (F : PairPoly) :=
  pderiv (i, j) (pderiv (j, k) (pderiv (k, i) F))

/-- Cayley's operator `Ω = det (∂/∂X_IJ)` on the polynomials in the nine variables `X_IJ`. -/
def omega (F : PairPoly) :=
  normal 0 (normal 1 (normal 2 F)) + cycle 1 0 2 F + cycle 2 0 1 F -
    contract 1 2 (normal 0 F) - contract 0 2 (normal 1 F) - contract 0 1 (normal 2 F)

/-- Setting the matrix of species `a` to the identity turns the derivative in the variable `b_c(i)`
into `∂/∂X_ci`. -/
theorem coordinates_pderiv (i c : Fin 3) (p : Fock) :
    coordinates (pderiv (true, i, c) p) = pderiv (c, i) (coordinates p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [coordinates]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m ih =>
    have he : coordinates (pderiv (true, i, c) (X m)) = pderiv (c, i) (coordinates (X m)) := by
      obtain ⟨s, k, l⟩ := m
      cases s
      · by_cases hk : k = l <;> simp [coordinates, hk]
      · by_cases hk : k = i <;> by_cases hl : l = c <;>
          simp [coordinates, hk, hl]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, ih, he]

/-- Setting the matrix of species `a` to the identity turns the determinant of the derivatives of
species `b` into Cayley's operator. -/
theorem coordinates_passive (p : Fock) :
    coordinates (tripleDeriv true p) = omega (coordinates p) := by
  rw [tripleDeriv, map_sum]
  simp only [map_smul, coordinates_pderiv]
  rw [alternating_three (fun a b c ↦ pderiv (a, 0) (pderiv (b, 1) (pderiv (c, 2) (coordinates p))))]
  simp only [omega, cycle, normal, contract, pderiv_comm]

/-- **The determinant of the derivatives of species `b`** maps `T_a ^ t * F(N)` to
`T_a ^ (t + 1) * (Ω F)(N)`, with `Ω` Cayley's operator. -/
theorem passive (t : ℕ) (F : PairPoly) :
    tripleDeriv true (pairFun false t F) = pairFun false (t + 1) (omega F) := by
  have h : pairFun false t F ∈ pairFunctions false t := ⟨F, rfl⟩
  obtain ⟨G, hG⟩ := mem_pairFunctions.mp (tripleDeriv_mem_pairFunctions h)
  change pairFun false (t + 1) G = _ at hG
  have he := congrArg coordinates hG
  rw [coordinates_pairFun, Bool.not_false, coordinates_passive, coordinates_pairFun] at he
  exact hG.symm.trans (congrArg _ he)

end LGT.SU3Vertex.LoopChart

end

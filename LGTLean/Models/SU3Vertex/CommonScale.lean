/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.ReverseDegree

/-!
# Families of polynomials with the same boson numbers

The Fock space `Fock` of a trivalent `SU(3)` vertex is the ring of complex polynomials in the
creation operators `X (s, I, c)` of species `s` (`false` for the triplet bosons `a`, `true` for the
antitriplet bosons `b`), leg `I : Fin 3` and colour `c : Fin 3`. The annihilation operators are the
partial derivatives. The pairings are `N_IJ = ∑_c a_c(I) b_c(J)` (`pair false I J`), and `T_s`
denotes the determinant of the matrix of the variables of species `s` (`triple s`). The operator
`legScale I n = (P + Q + n)⁻¹` is the inverse of the number `P + Q` of bosons on the leg `I`,
shifted by `n`.

A family `p i` of polynomials has a common scale (`CommonScale p`) if for every leg `I` and every
`n > 0` there is a nonzero scalar `z` with `legScale I n (p i) = z • p i` for all `i`. This holds if
all `p i` have the same number of bosons on each leg. In the determinant of three annihilation
operators (arXiv:2407.19181v2, Eq. (67)) the terms are indexed by the permutations of the three
colours, and a common scale makes the denominators the same in all terms.

This file proves that the property is preserved by multiplication with variables `X (s, J, f i)`
whose species and leg do not depend on `i`, with pairings and with determinants, and it introduces
the products `N_10 ^ d * N_21 ^ e * N_02 ^ f * q` of powers of the three reverse links `N_10`,
`N_21`, `N_02` (`revProduct d e f q`).

## Main definitions

* `LGT.SU3Vertex.CommonScale`, `LGT.SU3Vertex.revProduct`.

## Main results

* `LGT.SU3Vertex.CommonScale.revProduct_mul`: products with powers of the reverse links keep a
  common scale.
* `LGT.SU3Vertex.revProduct_mem`: such a product lies in the power `d + e + f` of the ideal of the
  reverse links.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

variable {α : Type*} {p : α → Fock}

/-- For every leg `I` and `n > 0`, the operator `(P + Q + n)⁻¹` of the leg multiplies all members of
the family `p` by the same nonzero scalar. -/
def CommonScale (p : α → Fock) : Prop :=
  ∀ I n, 0 < n → ∃ z : ℂ, z ≠ 0 ∧ ∀ i, legScale I n (p i) = z • p i

theorem CommonScale.one : CommonScale (fun _ : α ↦ 1) := by
  intro I n hn
  refine ⟨(n : ℂ)⁻¹, inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'), fun _ ↦ ?_⟩
  simpa [legNumber] using legScale_monomial I n 0 1

/-- A common scale is preserved by multiplying the members with variables of the same species and
leg, whose colours may depend on the member. -/
theorem CommonScale.var_mul (h : CommonScale p) (s : Bool) (J : Fin 3) (f : α → Fin 3) :
    CommonScale (fun i ↦ X (s, J, f i) * p i) := by
  intro I n hn
  obtain ⟨z, hz, e⟩ := h I (n + if J = I then 1 else 0) (by omega)
  exact ⟨z, hz, fun i ↦ by rw [legScale_X_mul_general, e, mul_smul_comm]⟩

/-- A common scale is preserved by multiplication with a pairing `N_JK`. -/
theorem CommonScale.pair_mul (h : CommonScale p) (J K : Fin 3) :
    CommonScale (fun i ↦ pair false J K * p i) := by
  intro I n hn
  obtain ⟨z, hz, e⟩ :=
    h I ((n + if J = I then 1 else 0) + if K = I then 1 else 0) (by omega)
  exact ⟨z, hz, fun i ↦ by rw [legScale_pair_mul_general, e, mul_smul_comm]⟩

theorem CommonScale.pair_pow_mul (h : CommonScale p) (J K : Fin 3) (k : ℕ) :
    CommonScale (fun i ↦ pair false J K ^ k * p i) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    simp only [pow_succ', mul_assoc]
    exact ih.pair_mul J K

/-- `(P + Q + n)⁻¹ T_s = T_s (P + Q + n + 1)⁻¹` for the determinant `T_s`, which has one boson on
each leg. -/
theorem legScale_triple_mul (I : Fin 3) (n : ℕ) (s : Bool) (p : Fock) :
    legScale I n (triple s * p) = triple s * legScale I (n + 1) p := by
  simp only [triple, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul,
    mul_assoc, legScale_X_mul_general]
  fin_cases I <;> simp

/-- A common scale is preserved by multiplication with a determinant `T_s`. -/
theorem CommonScale.triple_mul (h : CommonScale p) (s : Bool) :
    CommonScale (fun i ↦ triple s * p i) := by
  intro I n _
  obtain ⟨z, hz, e⟩ := h I (n + 1) (by omega)
  exact ⟨z, hz, fun i ↦ by rw [legScale_triple_mul, e, mul_smul_comm]⟩

theorem CommonScale.triple_pow_mul (h : CommonScale p) (s : Bool) (k : ℕ) :
    CommonScale (fun i ↦ triple s ^ k * p i) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    simp only [pow_succ', mul_assoc]
    exact ih.triple_mul s

/-- The product `N_10 ^ d * N_21 ^ e * N_02 ^ f * q` of powers of the three reverse links and a
polynomial `q`. -/
def revProduct (d e f : ℕ) (q : Fock) : Fock :=
  reverseLink 0 ^ d * (reverseLink 1 ^ e * (reverseLink 2 ^ f * q))

/-- A common scale is preserved by multiplication with `N_10 ^ d * N_21 ^ e * N_02 ^ f`. -/
theorem CommonScale.revProduct_mul (h : CommonScale p) (d e f : ℕ) :
    CommonScale (fun i ↦ SU3Vertex.revProduct d e f (p i)) :=
  ((h.pair_pow_mul 0 2 f).pair_pow_mul 2 1 e).pair_pow_mul 1 0 d

/-- The product `N_10 ^ d * N_21 ^ e * N_02 ^ f * q` lies in the power `d + e + f` of the ideal of
the reverse links. -/
theorem revProduct_mem (d e f : ℕ) (q : Fock) :
    revProduct d e f q ∈ reverseIdeal ^ (d + e + f) := by
  rw [add_assoc, pow_add, pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (reverseLink_mem 0) _)
    (Ideal.mul_mem_mul (Ideal.pow_mem_pow (reverseLink_mem 1) _)
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (reverseLink_mem 2) _)))

end LGT.SU3Vertex

end

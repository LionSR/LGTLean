/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.ReverseEvaluation

/-!
# The seventh Casimir operator can remove four reverse circuits, and not more

The Fock space `Fock` of a trivalent `SU(3)` vertex is the ring of complex polynomials in the
creation operators `X (s, I, c)` of species `s` (`false` for the triplet bosons `a`, `true` for the
antitriplet bosons `b`), leg `I : Fin 3` and colour `c : Fin 3`. The annihilation operators are the
partial derivatives. The pairings are `N_IJ = ∑_c a_c(I) b_c(J)` (`pair false I J`), and `T_s`
denotes the determinant of the matrix of the variables of species `s` (`triple s`). The reverse
links are `N_10`, `N_21`, `N_02` (`reverseLink`), and `reverseDegree k` is the ideal
`traceIdeal + (N_10, N_21, N_02) ^ k`. The seventh Casimir operator of arXiv:2407.19181v2, Eq. (67),
is `C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`), with `T_A`, `T_B` determinants of irreducible
annihilation operators.

A polynomial `x` has the lowest term `(d, e, f)` (`HasReverseTerm d e f x`) if

  `x ≡ a • N_10 ^ d * N_21 ^ e * N_02 ^ f * p` modulo `reverseDegree (d + e + f + 1)`,

where `a ≠ 0`, `p` has a definite number of bosons on each leg, and `p` does not vanish at a point
where the traces and the reverse links vanish (`reverseEval p` at zero). Then `x` lies in
`reverseDegree (d + e + f)` but not in `reverseDegree (d + e + f + 1)`. A naive ket with `d, e, f`
reverse links has the lowest term `(d, e, f)`. Each of the operators `T_A`, `T_B` lowers the three
exponents by two if they are at least two, and `T_A†`, `T_B†` keep them. Hence `C_T` maps a ket with
`d + 4, e + 4, f + 4` reverse links to a vector with the lowest term `(d, e, f)`, with a coefficient
that is not zero.

The kets of a sector form a chain in which one step changes each of the three numbers by one. So the
matrix of `C_T` in the kets has nonvanishing entries on the fourth off-diagonal, in every dimension
at least five.

## Main definitions

* `LGT.SU3Vertex.HasReverseTerm`.

## Main results

* `LGT.SU3Vertex.hasReverseTerm_ket`: the lowest term of a ket.
* `LGT.SU3Vertex.seventhCasimir_ket_reverseTerm`: the lowest term of `C_T` applied to a ket.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- The lowest term of `x` in the filtration by reverse links is a nonzero multiple of
`N_10 ^ d * N_21 ^ e * N_02 ^ f * p`, where `p` is an eigenvector of the inverse number operators of
the legs and does not vanish at a point where the traces and the reverse links are zero. The
congruence is modulo `reverseDegree (d + e + f + 1)`. -/
def HasReverseTerm (d e f : ℕ) (x : Fock) : Prop :=
  ∃ (a : ℂ) (p : Fock), a ≠ 0 ∧ CommonScale (fun _ : Equiv.Perm (Fin 3) ↦ p) ∧
    (reverseEval p).eval 0 ≠ 0 ∧ x - a • revProduct d e f p ∈ reverseDegree (d + e + f + 1)

variable {d e f : ℕ} {x : Fock}

/-- A polynomial with the lowest term `(d, e, f)` lies in `reverseDegree (d + e + f)`. -/
theorem HasReverseTerm.mem (h : HasReverseTerm d e f x) : x ∈ reverseDegree (d + e + f) := by
  obtain ⟨a, p, -, -, -, hp⟩ := h
  rw [← sub_add_cancel x (a • revProduct d e f p)]
  exact add_mem (reverseDegree_anti (Nat.le_succ _) hp)
    (Submodule.smul_of_tower_mem _ _ (reverseIdeal_pow_le _ (revProduct_mem d e f p)))

/-- A polynomial with the lowest term `(d, e, f)` does not lie in `reverseDegree (d + e + f + 1)`.
-/
theorem HasReverseTerm.notMem (h : HasReverseTerm d e f x) :
    x ∉ reverseDegree (d + e + f + 1) := by
  obtain ⟨a, p, ha, -, h0, hp⟩ := h
  intro hx
  exact smul_notMem_ideal (revProduct_notMem d e f h0) ha
    (by simpa only [sub_sub_cancel] using sub_mem hx hp)

/-- Each determinant of annihilation operators, `T_A` or `T_B`, lowers the three exponents of the
lowest term by two, if they are at least two. -/
theorem HasReverseTerm.lower (h : HasReverseTerm (d + 2) (e + 2) (f + 2) x) (s : Bool) :
    HasReverseTerm d e f (tripleAnnihilate s x) := by
  obtain ⟨a, p, ha, hs, h0, hp⟩ := h
  obtain ⟨b, hb, he⟩ := tripleAnnihilate_lead s d e f p hs
  refine ⟨a * b, _, mul_ne_zero ha hb, hs.cycle_mul.triple_mul (!s), ?_, ?_⟩
  · simpa only [map_mul, reverseEval_forwardCycle, one_mul, Polynomial.eval_mul,
      reverseEval_triple] using h0
  · rw [show d + 2 + (e + 2) + (f + 2) + 1 = d + e + f + 1 + 6 by omega] at hp
    have ht := tripleAnnihilate_mem_reverseDegree s hp
    rw [map_sub, map_smul] at ht
    have hm := add_mem ht (Submodule.smul_of_tower_mem _ a he)
    rwa [smul_sub, sub_add_sub_cancel, smul_smul] at hm

/-- Each determinant of creation operators, `T_A†` or `T_B†`, keeps the exponents of the lowest
term. -/
theorem HasReverseTerm.create (h : HasReverseTerm d e f x) (s : Bool) :
    HasReverseTerm d e f (tripleCreate s x) := by
  obtain ⟨a, p, ha, hs, h0, hp⟩ := h
  refine ⟨a, _, ha, hs.triple_mul s, ?_, ?_⟩
  · simpa only [map_mul, Polynomial.eval_mul, reverseEval_triple, one_mul] using h0
  · have ht := add_mem (traceIdeal_le_reverseDegree (d + e + f + 1) (tripleCreate_sub_mem s x))
      (Ideal.mul_mem_left _ (triple s) hp)
    have hx : triple s * revProduct d e f p = revProduct d e f (triple s * p) := by
      unfold revProduct
      ac_rfl
    rwa [mul_sub, sub_add_sub_cancel, mul_smul_comm, hx] at ht

/-- A naive ket with `d, e, f` links on the three edges of the reverse circuit has the lowest term
`(d, e, f)`. -/
theorem hasReverseTerm_ket (s : Bool) (t a b c d e f : ℕ) :
    HasReverseTerm d e f (ket (quanta a b c d e f) s t) := by
  have hs := (((CommonScale.one (α := Equiv.Perm (Fin 3))).triple_pow_mul s t).pair_pow_mul
    2 0 c).pair_pow_mul 1 2 b
  refine ⟨1, _, one_ne_zero, hs.pair_pow_mul 0 1 a, ?_, ?_⟩
  · have hf (i : Fin 3) : reverseEval (pair false i (i + 1)) = 1 := by
      rw [reverseEval_pair, ite_eq_right (by fin_cases i <;> decide),
        ite_eq_right (by fin_cases i <;> decide)]
    have h1 : reverseEval (pair false 0 1) = 1 := hf 0
    have h2 : reverseEval (pair false 1 2) = 1 := hf 1
    have h3 : reverseEval (pair false 2 0) = 1 := hf 2
    simp [h1, h2, h3, reverseEval_triple]
  · rw [one_smul]
    apply traceIdeal_le_reverseDegree
    have he : ketProduct (quanta a b c d e f) s t =
        revProduct d e f (pair false 0 1 ^ a * (pair false 1 2 ^ b *
          (pair false 2 0 ^ c * (triple s ^ t * 1)))) := by
      change pair false 0 1 ^ a * (pair false 1 2 ^ b * (pair false 2 0 ^ c *
        revProduct d e f (triple s ^ t * 1))) = _
      unfold revProduct
      ac_rfl
    rw [← he]
    exact ket_sub_mem _ _ _

/-- **The lowest term of the seventh Casimir operator on a ket.** If the ket has
`d + 4, e + 4, f + 4` reverse links, its image has the lowest term `(d, e, f)`, for arbitrary
numbers `a, b, c` of links of the circuit `0 → 1 → 2 → 0` and `t` of unpaired determinants. -/
theorem seventhCasimir_ket_reverseTerm (s : Bool) (t a b c d e f : ℕ) :
    HasReverseTerm d e f
      (seventhCasimir (ket (quanta a b c (d + 4) (e + 4) (f + 4)) s t)) := by
  simp only [seventhCasimir, mul_apply_eq_comp]
  apply HasReverseTerm.create
  apply HasReverseTerm.create
  apply HasReverseTerm.lower
  apply HasReverseTerm.lower
  exact hasReverseTerm_ket s t a b c (d + 4) (e + 4) (f + 4)

end LGT.SU3Vertex

end

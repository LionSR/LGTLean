/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.CommonScale

/-!
# The trace operators on products of reverse links

The Fock space `Fock` of a trivalent `SU(3)` vertex is the ring of complex polynomials in the
creation operators `X (s, I, c)` of species `s` (`false` for the triplet bosons `a`, `true` for the
antitriplet bosons `b`), leg `I : Fin 3` and colour `c : Fin 3`. The annihilation operators are the
partial derivatives. The pairings are `N_IJ = ∑_c a_c(I) b_c(J)` (`pair false I J`), and `T_s`
denotes the determinant of the matrix of the variables of species `s` (`triple s`). The trace
operator of the leg `I` is `∑_c ∂_{a_c(I)} ∂_{b_c(I)}` (`trace I`). The reverse links are `N_10`,
`N_21`, `N_02` (`reverseLink`), and `reverseDegree k` is the ideal
`traceIdeal + (N_10, N_21, N_02) ^ k`.

A trace operator has two derivatives and removes at most two reverse links from a product of powers
of `N_10`, `N_21`, `N_02`. To remove two it must act on one copy of each of the two reverse links at
the leg `I`. If these are `N_IJ` and `N_KI`, the result contains `N_KJ`, which is a link of the
circuit `0 → 1 → 2 → 0`. So for a polynomial `p`, modulo the power `d + e + f + 1` of the ideal of
the reverse links,

  `trace I (N_IJ ^ (d + 1) * N_KI ^ (e + 1) * N_JK ^ f * p)`
  `  ≡ (d + 1) (e + 1) N_IJ ^ d * N_KI ^ e * N_JK ^ f * N_KJ * p`.

This is the first step in the computation of the lowest term of the seventh Casimir operator of
arXiv:2407.19181v2, Eq. (67), on a naive ket.

## Main results

* `LGT.SU3Vertex.trace_revFactors`: the congruence above.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

variable {I J K : Fin 3} {d e f : ℕ} {F G H : Fock}

/-- A product of powers `d`, `e`, `f` of three elements of the ideal of the reverse links lies in
the power `d + e + f` of this ideal. -/
theorem revFactors_mem (hF : F ∈ reverseIdeal) (hG : G ∈ reverseIdeal)
    (hH : H ∈ reverseIdeal) (d e f : ℕ) (p : Fock) :
    F ^ d * (G ^ e * (H ^ f * p)) ∈ reverseIdeal ^ (d + e + f) := by
  rw [add_assoc, pow_add, pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hF _)
    (Ideal.mul_mem_mul (Ideal.pow_mem_pow hG _)
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hH _)))

/-- The derivative of `F ^ (d + 1) * G ^ e * H ^ f * p` in a variable that occurs in `F` but not in
`G` and `H`, modulo the power `d + e + f + 1` of the ideal of the reverse links, to which `F`, `G`,
`H` belong: only the derivative of `F ^ (d + 1)` contributes. -/
theorem pderiv_revFactors (hF : F ∈ reverseIdeal) (hG : G ∈ reverseIdeal)
    (hH : H ∈ reverseIdeal) (m : Mode) (hg : pderiv m G = 0) (hh : pderiv m H = 0)
    (d e f : ℕ) (p : Fock) :
    pderiv m (F ^ (d + 1) * (G ^ e * (H ^ f * p))) -
        ((d + 1 : ℕ) : ℂ) • (F ^ d * (G ^ e * (H ^ f * (pderiv m F * p)))) ∈
      reverseIdeal ^ (d + e + f + 1) := by
  have h := revFactors_mem hF hG hH (d + 1) e f (pderiv m p)
  rw [show d + 1 + e + f = d + e + f + 1 by omega] at h
  convert h using 1
  simp only [Derivation.leibniz, pderiv_pow, hg, hh, mul_zero, Nat.add_sub_cancel,
    smul_eq_mul, smul_eq_C_mul, map_natCast]
  ring

/-- **The leading term of a trace operator**: on `N_IJ ^ (d + 1) * N_KI ^ (e + 1) * N_JK ^ f * p`,
with three reverse links, the trace operator of the leg `I` joins `N_KI` and `N_IJ` to `N_KJ`, with
the coefficient `(d + 1) (e + 1)`, modulo the power `d + e + f + 1` of the ideal of the reverse
links. -/
theorem trace_revFactors (hIJ : J ≠ I) (hIK : K ≠ I)
    (hF : pair false I J ∈ reverseIdeal) (hG : pair false K I ∈ reverseIdeal)
    (hH : pair false J K ∈ reverseIdeal) (d e f : ℕ) (p : Fock) :
    trace I (pair false I J ^ (d + 1) *
      (pair false K I ^ (e + 1) * (pair false J K ^ f * p))) -
        (((d + 1 : ℕ) : ℂ) * ((e + 1 : ℕ) : ℂ)) •
          (pair false I J ^ d * (pair false K I ^ e *
            (pair false J K ^ f * (pair false K J * p)))) ∈
      reverseIdeal ^ (d + e + f + 1) := by
  rw [trace_apply, show pair false K J = ∑ c, X (false, K, c) * X (true, J, c) from rfl,
    Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun c _ ↦ ?_
  have h1 := pderiv_revFactors hG hF hH (!false, I, c)
    (by rw [pderiv_not_pair false, ite_eq_right hIJ])
    (by rw [pderiv_not_pair false, ite_eq_right hIK]) e (d + 1) f p
  rw [show e + (d + 1) + f + 1 = d + e + f + 1 + 1 by omega] at h1
  have hd := pderiv_mem_ideal_pow (false, I, c) h1
  rw [map_sub, (pderiv _).map_smul, mul_left_comm (pair false K I ^ (e + 1)),
    mul_left_comm (pair false K I ^ e), pderiv_not_pair false, ite_eq_left rfl] at hd
  have h2 := pderiv_revFactors hF hG hH (false, I, c)
    (by rw [pderiv_pair, ite_eq_right hIK])
    (by rw [pderiv_pair, ite_eq_right hIJ]) d e f (X (false, K, c) * p)
  rw [pderiv_pair, ite_eq_left rfl] at h2
  have ht := add_mem hd (Submodule.smul_of_tower_mem _ ((e + 1 : ℕ) : ℂ) h2)
  rw [smul_sub, sub_add_sub_cancel, smul_smul, mul_comm ((e + 1 : ℕ) : ℂ),
    mul_left_comm (X (!false, J, c)), ← mul_assoc (X (false, K, c))] at ht
  exact ht

end LGT.SU3Vertex

end

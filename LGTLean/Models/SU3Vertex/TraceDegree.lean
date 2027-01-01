/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.CommonScale

/-!
# The leading term of a trace on the reverse cycle

At leg `I`, the unique way to lose two reverse links is to contract one copy
of each incident link. This produces the forward pairing of their other endpoints.
This term, including its multiplicity, is computed before harmonic projection.

For the seventh Casimir of arXiv:2407.19181v2, Eq. (67).
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

variable {I J K : Fin 3} {d e f : ℕ} {F G H : Fock}

theorem revFactors_mem (hF : F ∈ reverseIdeal) (hG : G ∈ reverseIdeal)
    (hH : H ∈ reverseIdeal) (d e f : ℕ) (p : Fock) :
    F ^ d * (G ^ e * (H ^ f * p)) ∈ reverseIdeal ^ (d + e + f) := by
  rw [add_assoc, pow_add, pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hF _)
    (Ideal.mul_mem_mul (Ideal.pow_mem_pow hG _)
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hH _)))

/-- Leading derivative when only the first of the three factors can contribute. -/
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

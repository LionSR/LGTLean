/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairGram

/-!
# The sharp norm bound for the symmetric pair factor

For n ≥ 2 the right Gram matrix has norm at most
`(2 − 2/n) ∑ |uᵢ|²`. The factor is attained at constant amplitude.
The saving of `2/n` gives the correct zero of the energy at rest.
This finite-dimensional result belongs in QICLean.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I : Type*} [Fintype I]

theorem formRe_diagonal (d : I → ℝ) [DecidableEq I] (v : I → ℂ) :
    formRe (diagonal (fun i ↦ (d i : ℂ))) v = ∑ i, d i * ‖v i‖ ^ 2 := by
  rw [formRe, dotProduct, Complex.re_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mulVec_diagonal, Pi.star_apply, mul_left_comm, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem formRe_rank_one (u v : I → ℂ) :
    formRe (vecMulVec u (star u)) v = ‖star u ⬝ᵥ v‖ ^ 2 := by
  have h : vecMulVec u (star u) *ᵥ v = (star u ⬝ᵥ v) • u := by
    rw [vecMulVec_mulVec]
    ext i
    exact mul_comm _ _
  rw [formRe, h, dotProduct_smul, smul_eq_mul, star_dotProduct v u,
    Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

variable [LinearOrder I]

theorem pairFactor_normSqSum (u w : I → ℂ) :
    normSqSum (pairFactor 1 u *ᵥ w) =
      normSqSum u * normSqSum w - 2 * normSqSum (u * w) + ‖star u ⬝ᵥ w‖ ^ 2 := by
  have h1 := formRe_gram (pairFactor 1 u)ᴴ w
  rw [conjTranspose_conjTranspose, pairFactor_gram (Or.inl rfl), formRe_add] at h1
  have h2 (i : I) : (normSqSum u : ℂ) - (1 + 1) * ((‖u i‖ ^ 2 : ℝ) : ℂ) =
      ((normSqSum u - 2 * ‖u i‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  simp only [h2, one_mul, formRe_diagonal, formRe_rank_one] at h1
  rw [← h1]
  simp only [normSqSum, sub_mul, sum_sub_distrib, ← mul_sum, Pi.mul_apply, norm_mul, mul_pow,
    mul_assoc]

omit [LinearOrder I] in
theorem norm_dot_sq_le_diagonal (u w : I → ℂ) :
    ‖star u ⬝ᵥ w‖ ^ 2 ≤ Fintype.card I * normSqSum (u * w) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sq_sum_le_card_mul_sum_sq.trans_eq ?_)
  simp [normSqSum]

/-- Sharp upper bound, in terms of total squared amplitude only. -/
theorem pairFactor_bound (h : 2 ≤ Fintype.card I) (u w : I → ℂ) :
    normSqSum (pairFactor 1 u *ᵥ w) ≤
      (2 - 2 / Fintype.card I) * normSqSum u * normSqSum w := by
  have hn : 2 ≤ (Fintype.card I : ℝ) := by exact_mod_cast h
  have hn' : 0 < (Fintype.card I : ℝ) := by linarith
  have hc : 0 ≤ 1 - 2 / (Fintype.card I : ℝ) :=
    sub_nonneg.mpr ((div_le_iff₀ hn').mpr (by linarith))
  have h1 := mul_le_mul_of_nonneg_left (norm_dot_sq_le u w) hc
  have h2 := mul_le_mul_of_nonneg_left (norm_dot_sq_le_diagonal u w)
    (show 0 ≤ 2 / (Fintype.card I : ℝ) by positivity)
  rw [← mul_assoc, div_mul_cancel₀ _ hn'.ne'] at h2
  rw [pairFactor_normSqSum]
  linarith

theorem pairFactor_adjoint_bound (h : 2 ≤ Fintype.card I) (u : I → ℂ) (v : PairIndex I → ℂ) :
    normSqSum ((pairFactor 1 u)ᴴ *ᵥ v) ≤
      (2 - 2 / Fintype.card I) * normSqSum u * normSqSum v := by
  have hn : 2 ≤ (Fintype.card I : ℝ) := by exact_mod_cast h
  refine normSqSum_adjoint_le (mul_nonneg ?_ (normSqSum_nonneg _)) (pairFactor_bound h u _)
  rw [sub_nonneg, div_le_iff₀ (by linarith : 0 < (Fintype.card I : ℝ))]
  linarith

end ManyBody

end

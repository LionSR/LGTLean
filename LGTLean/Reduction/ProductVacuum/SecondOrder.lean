/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.BlockNorm

/-!
# The second order of a conjugation by an exponential

In a Banach algebra `e^{-a} V e^a - V - [V, a]` has norm at most `3 ‖a‖² ‖V‖ e^{2 ‖a‖}`
(`LGT.ProductVacuum.norm_conjExp_sub_sub_le`), and the same holds in the block norm of the
operators on the functions of a configuration
(`LGT.ProductVacuum.blockOpNorm_conjExp_sub_sub_le`).
-/

open ManyBody
open scoped ENNReal

noncomputable section

namespace LGT

namespace ProductVacuum

section Exp

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- `‖e^a - 1 - a‖ ≤ ‖a‖² e^{‖a‖}` in a Banach algebra. -/
theorem norm_exp_sub_one_sub_le (a : A) :
    ‖NormedSpace.exp a - 1 - a‖ ≤ ‖a‖ ^ 2 * Real.exp ‖a‖ := by
  have hsum := (hasSum_nat_add_iff' 2).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a)
  have hR := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖a‖).mul_left (‖a‖ ^ 2)
  rw [← Real.exp_eq_exp_ℝ] at hR
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, Nat.factorial_one, pow_one,
    ← sub_sub] at hsum
  refine hsum.norm_le_of_bounded hR fun n ↦ ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast, smul_eq_mul, mul_left_comm, ← pow_add, add_comm 2]
  gcongr
  · exact Nat.le_add_right n 2
  · exact norm_pow_le' a (Nat.succ_pos _)

/-- **The second order of a conjugation**: `e^{-a} V e^a - V - [V, a]` has norm at most
`3 ‖a‖² ‖V‖ e^{2 ‖a‖}`. -/
theorem norm_conjExp_sub_sub_le (h1 : ‖(1 : A)‖ ≤ 1) (a V : A) :
    ‖conjExp a V - V - (V * a - a * V)‖ ≤ 3 * ‖a‖ ^ 2 * ‖V‖ * Real.exp (2 * ‖a‖) := by
  have h2 : conjExp a V - V - (V * a - a * V) =
      (NormedSpace.exp (-a) - 1 - -a) * V * NormedSpace.exp a +
        V * (NormedSpace.exp a - 1 - a) - a * V * (NormedSpace.exp a - 1) := by
    rw [conjExp]
    noncomm_ring
  have h3 := norm_exp_sub_one_sub_le (-a)
  rw [norm_neg] at h3
  have h4 := norm_exp_le h1 a
  have h5 : 1 ≤ Real.exp ‖a‖ := Real.one_le_exp (norm_nonneg a)
  have h6 := Real.exp_pos ‖a‖
  rw [h2, two_mul, Real.exp_add]
  have e1 : ‖(NormedSpace.exp (-a) - 1 - -a) * V * NormedSpace.exp a‖ ≤
      ‖a‖ ^ 2 * Real.exp ‖a‖ * ‖V‖ * Real.exp ‖a‖ :=
    norm_mul₃_le.trans (by gcongr)
  have e2 : ‖V * (NormedSpace.exp a - 1 - a)‖ ≤ ‖V‖ * (‖a‖ ^ 2 * Real.exp ‖a‖) :=
    (norm_mul_le _ _).trans (by gcongr; exact norm_exp_sub_one_sub_le a)
  have e3 : ‖a * V * (NormedSpace.exp a - 1)‖ ≤ ‖a‖ * ‖V‖ * (‖a‖ * Real.exp ‖a‖) :=
    norm_mul₃_le.trans (by gcongr; exact norm_exp_sub_one_le a)
  have e4 : ‖a‖ ^ 2 * ‖V‖ * Real.exp ‖a‖ ≤ ‖a‖ ^ 2 * ‖V‖ * (Real.exp ‖a‖ * Real.exp ‖a‖) := by
    gcongr
    exact le_mul_of_one_le_left h6.le h5
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith

end Exp

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (o : Config X)

/-- The second order of a conjugation in a block norm. -/
theorem blockOpNorm_conjExp_sub_sub_le (a V : L1 (Config X) →L[ℂ] L1 (Config X)) :
    blockOpNorm p o (conjExp a V - V - (V * a - a * V)) ≤
      3 * blockOpNorm p o a ^ 2 * blockOpNorm p o V * Real.exp (2 * blockOpNorm p o a) := by
  have h := norm_conjExp_sub_sub_le
    (A := LinearMap.range (blocks p o) →L[ℂ] LinearMap.range (blocks p o))
    ContinuousLinearMap.norm_id_le ((blockEquiv p o).conjContinuousAlgEquiv a)
      ((blockEquiv p o).conjContinuousAlgEquiv V)
  rw [← conjContinuousAlgEquiv_conjExp] at h
  rw [blockOpNorm, map_sub, map_sub, map_sub, map_mul, map_mul]
  exact h

end ProductVacuum

end LGT

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LinkTwists
import LGTLean.Net.LoopTraces

/-!
# Twists of a few bonds

* `Matrix.IsHermitian.exists_eigenvalue_ge`: a real symmetric matrix has an eigenvalue that is at
  least the mean `v · M v` of any normalized `v`.
* `LGT.SpaceTime.exists_eigenvalue_ge_of_card`: **twists of `n` bonds in space lower the largest
  eigenvalue of the quantum Potts model by at most `α n`**, since each of the bond terms
  `α 1{s_{src e} c_e = s_{dst e}}` is between `0` and `α`.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset Matrix LGT.PottsTrace

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace Matrix.IsHermitian

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {M : Matrix Y Y ℝ} (hM : M.IsHermitian)

/-- **An eigenvalue above the mean** in a normalized vector. -/
theorem exists_eigenvalue_ge {v : Y → ℝ} (hv : v ⬝ᵥ v = 1) :
    ∃ i, v ⬝ᵥ (M *ᵥ v) ≤ hM.eigenvalues i := by
  by_contra! h
  have h1 := hM.sum_dotProduct_eigenfunction_sq v
  have h2 : v ⬝ᵥ (M *ᵥ v) = ∑ i, hM.eigenvalues i * (v ⬝ᵥ hM.eigenfunction i) ^ 2 :=
    (hM.sum_mul_mulVec v).trans (sum_congr rfl fun i _ ↦ by
      rw [dotProduct_comm]
      rfl)
  rw [hv] at h1
  have h3 : ∑ i, hM.eigenvalues i * (v ⬝ᵥ hM.eigenfunction i) ^ 2 <
      ∑ i, v ⬝ᵥ (M *ᵥ v) * (v ⬝ᵥ hM.eigenfunction i) ^ 2 := by
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
    exact sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (h i).le (sq_nonneg _))
      ⟨i, mem_univ i, mul_lt_mul_of_pos_right (h i) (lt_of_le_of_ne (sq_nonneg _) hi.symm)⟩
  rw [← mul_sum, h1, mul_one, ← h2] at h3
  exact lt_irrefl _ h3

end Matrix.IsHermitian

namespace LGT.SpaceTime

variable {d M : ℕ} [NeZero M] {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]

/-- **A few twists lower the largest eigenvalue by little.** See the module docstring. -/
theorem exists_eigenvalue_ge_of_card (c : (Fin d → ZMod M) × Fin d → K) {α : ℝ} (hα : 0 ≤ α)
    (β : ℝ) (i : (Fin d → ZMod M) → K) :
    ∃ x, (isHermitian_pottsMatrix (M := M) (1 : Fin d → K) α β).eigenvalues i -
      α * (univ.filter fun e ↦ c e ≠ 1).card ≤ (isHermitian_linkMatrix c α β).eigenvalues x := by
  set hH := isHermitian_pottsMatrix (M := M) (1 : Fin d → K) α β
  set v := hH.eigenfunction i with hv
  have hv1 : v ⬝ᵥ v = 1 := hH.dotProduct_eigenfunction_self i
  refine ((isHermitian_linkMatrix c α β).exists_eigenvalue_ge hv1).imp fun x h ↦ le_trans ?_ h
  set N : ℝ := ((univ.filter fun e ↦ c e ≠ 1).card : ℝ) with hN
  set D := fun (c : (Fin d → ZMod M) × Fin d → K) (s : (Fin d → ZMod M) → K) ↦
    ∑ e, bondInd (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) spaceDst c e s with hD
  have h1 : ∀ s, D 1 s - N ≤ D c s := fun s ↦ by
    rw [sub_le_iff_le_add, hN, card_filter]
    push_cast
    rw [hD, ← sum_add_distrib]
    refine sum_le_sum fun e _ ↦ ?_
    by_cases h2 : c e = 1
    · rw [ite_eq_right (not_not.2 h2), add_zero, bondInd, bondInd, h2, Pi.one_apply]
    · rw [ite_eq_left h2, bondInd, bondInd]
      split_ifs <;> norm_num
  have h2 : ∀ c, v ⬝ᵥ (linkMatrix c α β *ᵥ v) =
      α * ∑ s, D c s * v s ^ 2 + β * (v ⬝ᵥ (siteSum (Fin d → ZMod M) K *ᵥ v)) := fun c ↦ by
    rw [linkMatrix, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    congr 2
    refine sum_congr rfl fun s _ ↦ ?_
    rw [bondSum, mulVec_diagonal]
    ring
  have h3 : v ⬝ᵥ (linkMatrix (1 : (Fin d → ZMod M) × Fin d → K) α β *ᵥ v) = hH.eigenvalues i := by
    have h4 : (1 : (Fin d → ZMod M) × Fin d → K) = spaceTwist 1 := by
      funext e
      simp [spaceTwist]
    rw [h4, linkMatrix_spaceTwist, hv, hH.mulVec_eigenfunction, dotProduct_smul, ← hv, hv1,
      smul_eq_mul, mul_one]
  rw [← h3, h2, h2]
  have h5 : ∑ s, D 1 s * v s ^ 2 - N ≤ ∑ s, D c s * v s ^ 2 := by
    have h6 : N = ∑ s, N * v s ^ 2 := by
      rw [← mul_sum, show ∑ s, v s ^ 2 = v ⬝ᵥ v from sum_congr rfl fun s _ ↦ sq _, hv1, mul_one]
    rw [h6, ← sum_sub_distrib]
    refine sum_le_sum fun s _ ↦ ?_
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right (h1 s) (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left h5 hα]

end LGT.SpaceTime

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingEvenGap

/-!
# The cost of separating the two times of a block magnetization

In a set of n spins the spectral first moment of their sum is at most
2bn. Therefore the loss of the two-time correlation over a time J
is at most 2bnJ. The set need not fill the spatial torus.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2 FieldResponse

variable {L : ℕ} [NeZero L] {a b : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

/-- The spatial spin sum over a finite set. -/
def sumSign (D : Finset (𝕍)) (U : 𝕌) := ∑ x ∈ D, oneSign x U

omit [NeZero L] in
theorem sumSign_flip (D : Finset (𝕍)) (x : 𝕍) (U : 𝕌) :
    (sumSign D U - sumSign D (flipSpin x U)) ^ 2 = if x ∈ D then 4 else 0 := by
  unfold sumSign oneSign
  rw [← sum_sub_distrib]
  by_cases h : x ∈ D
  · rw [ite_eq_left h, sum_eq_single_of_mem x h]
    · rw [flipSpin, Function.update_self, signR_ofAdd_mul]
      rcases GroupElement.sgn_eq (U x) with he | he <;> rw [he] <;> norm_num
    intro y _ hy
    rw [flipSpin, Function.update_of_ne hy, sub_self]
  · rw [ite_eq_right h, sum_eq_zero (fun y hy ↦ ?_), zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rw [flipSpin, Function.update_of_ne (show y ≠ x from fun he ↦ h (he ▸ hy)), sub_self]

theorem sum_groundPair (D : Finset (𝕍)) (i : 𝕌) :
    ∑ p ∈ D, ∑ q ∈ D, groundPair L a b i p q =
      ∑ U, (sumSign D U * (𝕄).eigenfunction i U) ^ 2 := by
  unfold groundPair
  rw [sum_congr rfl fun _ _ ↦ sum_comm, sum_comm]
  refine sum_congr rfl fun U _ ↦ ?_
  simp only [sumSign, oneSign, pairSign, ← sum_mul, ← mul_sum, mul_pow, ← sq]

theorem sum_groundTwo (D : Finset (𝕍)) (i : 𝕌) (J : ℝ) :
    ∑ p ∈ D, ∑ q ∈ D, groundTwo L a b i J (oneSign p) (oneSign q) =
      groundTwo L a b i J (sumSign D) (sumSign D) := by
  unfold groundTwo
  rw [sum_congr rfl fun _ _ ↦ sum_comm, sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  let v := (𝕄).eigenfunction i
  let c p := (𝕄).realCoefficient (fun U ↦ oneSign p U * v U) j
  have hc : (𝕄).realCoefficient (fun U ↦ sumSign D U * v U) j = ∑ p ∈ D, c p := by
    unfold c Matrix.IsHermitian.realCoefficient sumSign
    rw [sum_comm (s := D)]
    exact sum_congr rfl fun U _ ↦ by rw [← mul_sum, ← sum_mul]
  rw [hc]
  simp only [← mul_sum, ← sum_mul, c, v]

/-- Comparison of equal-time and two-time block sums by the first
moment of the spectral measure. -/
theorem sum_groundPair_le (hb : 0 ≤ b) (D : Finset (𝕍)) (i : 𝕌) {J : ℝ} (hJ : 0 ≤ J) :
    ∑ p ∈ D, ∑ q ∈ D, groundPair L a b i p q ≤
      (∑ p ∈ D, ∑ q ∈ D, groundTwo L a b i J (oneSign p) (oneSign q)) +
        2 * b * J * D.card := by
  rw [sum_groundPair, sum_groundTwo]
  let M := isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
  let f U := sumSign D U * M.eigenfunction i U
  have h₁ := sum_rule_of_le a hb (M.mulVec_eigenfunction i) (sum_eigenfunction_sq a b i)
    (sumSign D) (fun p ↦ if p ∈ D then 4 else 0) fun p U ↦ (sumSign_flip D p U).le
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul] at h₁
  have h₂ : (∑ U, f U ^ 2) - J * (M.eigenvalues i * ∑ U, f U ^ 2 -
      form (periodicMatrix L a b) f) ≤ groundTwo L a b i J (sumSign D) (sumSign D) := by
    rw [form, M.sum_mul_mulVec, M.sum_sq, mul_sum, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun j _ ↦ ?_
    have he := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (J * (M.eigenvalues j - M.eigenvalues i)))
      (sq_nonneg (M.realCoefficient f j))
    change _ ≤ Real.exp (J * (M.eigenvalues j - M.eigenvalues i)) *
      (M.realCoefficient f j * M.realCoefficient f j)
    linarith only [he]
  unfold f M at h₂
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hJ]

end LGT.Ising.Boundary

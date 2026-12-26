/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SimpleTopEigenvalue
import LGTLean.Net.TraceSpectrum

/-!
# The response to an odd field and the first odd level

`M` a real symmetric matrix (minus a Hamiltonian) that commutes with an involution `π` of the
indices, with a simple largest eigenvalue `Λ`, whose eigenvector `v` is even, and `S` an odd
function. If the energy of every odd function is at least `m > 0` below `Λ`, then a weak field `h S`
raises `Λ` by at most `2 h² ‖S v‖²/m` (`LGT.FieldResponse.energy_add_le`). So a lower bound
`(1 + T h² χ) tr e^{T M} ≤ tr e^{T (M + h S)}` for all `h` and all large `T` gives
`χ ≤ 4 ‖S v‖²/m` (`LGT.FieldResponse.response_le`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Matrix Filter
open scoped Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.FieldResponse

variable {X : Type*} [Fintype X] [DecidableEq X] {M : Matrix X X ℝ} (hM : M.IsHermitian)

/-- The energy of a function. -/
def form (M : Matrix X X ℝ) (f : X → ℝ) : ℝ := ∑ U, f U * (M *ᵥ f) U

/-- The field added to the matrix. -/
def addField (M : Matrix X X ℝ) (S : X → ℝ) (h : ℝ) : Matrix X X ℝ := M + h • diagonal S

theorem form_addField (S : X → ℝ) (h : ℝ) (f : X → ℝ) :
    form (addField M S h) f = form M f + h * ∑ U, S U * f U ^ 2 := by
  simp only [form, addField, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, mulVec_diagonal,
    smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun U _ ↦ by ring

include hM in
theorem isHermitian_addField (S : X → ℝ) (h : ℝ) : (addField M S h).IsHermitian := by
  refine hM.add ?_
  rw [IsHermitian, conjTranspose_smul, star_trivial, diagonal_conjTranspose, star_trivial]

theorem sq_sum_mul_le (f g : X → ℝ) : (∑ U, f U * g U) ^ 2 ≤ (∑ U, f U ^ 2) * ∑ U, g U ^ 2 :=
  sum_mul_sq_le_sq_mul_sq _ _ _

variable {i₀ : X} {Λ G m s : ℝ} {S : X → ℝ} {π : Equiv.Perm X}

include hM in
/-- The energy of a function with a given component on the top eigenvector. -/
theorem form_le (h₀ : hM.eigenvalues i₀ = Λ) (hG : ∀ i, i ≠ i₀ → hM.eigenvalues i ≤ Λ - G)
    (f : X → ℝ) : form M f ≤ Λ * ∑ U, f U ^ 2 -
      G * (∑ U, f U ^ 2 - hM.realCoefficient f i₀ ^ 2) := by
  rw [form, hM.sum_mul_mulVec, hM.sum_sq, ← add_sum_erase _ _ (mem_univ i₀),
    ← add_sum_erase univ (fun i ↦ hM.realCoefficient f i ^ 2) (mem_univ i₀), h₀]
  have h1 : ∑ i ∈ univ.erase i₀, hM.eigenvalues i * hM.realCoefficient f i ^ 2 ≤
      (Λ - G) * ∑ i ∈ univ.erase i₀, hM.realCoefficient f i ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_right (hG i (ne_of_mem_erase hi)) (sq_nonneg _)
  linarith

/-- The even and the odd part. -/
theorem form_even_add_odd (hπ : ∀ U U', M (π U) (π U') = M U U') {e o : X → ℝ}
    (he : ∀ U, e (π U) = e U) (ho : ∀ U, o (π U) = -o U) :
    form M (fun U ↦ e U + o U) = form M e + form M o := by
  have h1 : ∑ U, e U * (M *ᵥ o) U = 0 := by
    have h2 : ∑ U, e U * (M *ᵥ o) U = -∑ U, e U * (M *ᵥ o) U := by
      conv_lhs => rw [← Equiv.sum_comp π]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun U _ ↦ ?_
      simp only [mulVec, dotProduct]
      rw [← Equiv.sum_comp π]
      simp only [hπ, he, ho, mul_neg, sum_neg_distrib]
    linarith
  have h3 : ∑ U, o U * (M *ᵥ e) U = 0 := by
    have h2 : ∑ U, o U * (M *ᵥ e) U = -∑ U, o U * (M *ᵥ e) U := by
      conv_lhs => rw [← Equiv.sum_comp π]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun U _ ↦ ?_
      simp only [mulVec, dotProduct]
      rw [← Equiv.sum_comp π]
      simp only [hπ, he, ho, neg_mul]
    linarith
  have h4 : (fun U ↦ e U + o U) = e + o := rfl
  rw [form, h4, mulVec_add]
  simp only [Pi.add_apply, add_mul, mul_add, sum_add_distrib, h1, h3, form]
  ring

include hM in
/-- **The top of the spectrum in a weak odd field.** -/
theorem energy_add_le (h₀ : hM.eigenvalues i₀ = Λ) (hG0 : 0 < G)
    (hG : ∀ i, i ≠ i₀ → hM.eigenvalues i ≤ Λ - G) (hπ : ∀ U U', M (π U) (π U') = M U U')
    (hππ : ∀ U, π (π U) = U) (hm : 0 < m)
    (hodd : ∀ o : X → ℝ, (∀ U, o (π U) = -o U) → form M o ≤ (Λ - m) * ∑ U, o U ^ 2)
    (hS : ∀ U, S (π U) = -S U) (hs : ∀ U, |S U| ≤ s) {h : ℝ}
    (hh : h ^ 2 * s ^ 2 / G ≤ m / 2) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∑ U, (S U * hM.eigenfunction i₀ U) ^ 2 ≤ B) (f : X → ℝ) :
    form (addField M S h) f ≤ (Λ + 2 * h ^ 2 * B / m) * ∑ U, f U ^ 2 := by
  set v := hM.eigenfunction i₀ with hv
  set e : X → ℝ := fun U ↦ (f U + f (π U)) / 2 with he
  set o : X → ℝ := fun U ↦ (f U - f (π U)) / 2 with ho
  have heπ : ∀ U, e (π U) = e U := fun U ↦ by simp only [he, hππ]; ring
  have hoπ : ∀ U, o (π U) = -o U := fun U ↦ by simp only [ho, hππ]; ring
  have hf : f = fun U ↦ e U + o U := funext fun U ↦ by simp only [he, ho]; ring
  have hzero : ∀ g : X → ℝ, (∀ U, g (π U) = -g U) → ∑ U, g U = 0 := fun g hg ↦ by
    have h1 := Equiv.sum_comp π g
    simp only [hg, sum_neg_distrib] at h1
    linarith
  have hsq : ∑ U, f U ^ 2 = ∑ U, e U ^ 2 + ∑ U, o U ^ 2 := by
    have h1 := hzero (fun U ↦ e U * o U) fun U ↦ by rw [heπ, hoπ]; ring
    have h2 : ∀ U, f U ^ 2 = e U ^ 2 + o U ^ 2 + 2 * (e U * o U) := fun U ↦ by
      rw [congrFun hf U]; ring
    simp only [h2, sum_add_distrib, ← mul_sum, h1]
    ring
  set α := hM.realCoefficient e i₀ with hα
  set r : X → ℝ := fun U ↦ e U - α * v U with hr
  have hv1 : ∑ U, v U ^ 2 = 1 := by
    have h1 := hM.sum_eigenfunction_mul i₀ i₀
    rw [ite_eq_left rfl] at h1
    rw [← h1]
    exact sum_congr rfl fun U _ ↦ sq _
  have hrsq : ∑ U, r U ^ 2 = ∑ U, e U ^ 2 - α ^ 2 := by
    have h1 : ∀ U, r U ^ 2 = e U ^ 2 - 2 * α * (v U * e U) + α ^ 2 * v U ^ 2 := fun U ↦ by
      simp only [hr]; ring
    have h2 : ∑ U, v U * e U = α := rfl
    simp only [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, h2, hv1]
    ring
  -- the field couples the even and the odd part
  have hfield : ∑ U, S U * f U ^ 2 =
      2 * α * ∑ U, S U * v U * o U + 2 * ∑ U, r U * (S U * o U) := by
    have h1 := hzero (fun U ↦ S U * (e U ^ 2 + o U ^ 2)) fun U ↦ by rw [heπ, hoπ, hS]; ring
    have h2 : ∀ U, S U * f U ^ 2 = S U * (e U ^ 2 + o U ^ 2) + (2 * α * (S U * v U * o U) +
        2 * (r U * (S U * o U))) := fun U ↦ by
      rw [congrFun hf U]; simp only [hr]; ring
    simp only [h2, sum_add_distrib, ← mul_sum] at h1 ⊢
    rw [h1, zero_add]
  set O := ∑ U, o U ^ 2 with hO
  set P := ∑ U, r U ^ 2 with hP
  have hO0 : 0 ≤ O := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hP0 : 0 ≤ P := sum_nonneg fun _ _ ↦ sq_nonneg _
  have c1 : (∑ U, S U * v U * o U) ^ 2 ≤ B * O :=
    (sq_sum_mul_le _ _).trans (mul_le_mul_of_nonneg_right hB hO0)
  have c2 : (∑ U, r U * (S U * o U)) ^ 2 ≤ P * (s ^ 2 * O) := by
    refine (sq_sum_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ hP0)
    rw [hO, mul_sum]
    refine sum_le_sum fun U _ ↦ ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [abs_le.1 (hs U)])
      (abs_le.1 (hs U)).2) (sq_nonneg _)
  set p := ∑ U, S U * v U * o U with hp
  set q := ∑ U, r U * (S U * o U) with hq
  -- the two cross terms
  have d1 : h * (2 * α * p) ≤ 2 * h ^ 2 * B / m * α ^ 2 + m / 2 * O := by
    rcases hB0.eq_or_lt with hB1 | hB1
    · have hp0 : p = 0 := by
        rw [← hB1, zero_mul] at c1
        exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm c1 (sq_nonneg _))
      rw [hp0, ← hB1]
      have : 0 ≤ m / 2 * O := by positivity
      simpa using this
    · have h1 : 0 ≤ (2 * h * B * α - m * p) ^ 2 := sq_nonneg _
      have h2 : m ^ 2 * p ^ 2 ≤ m ^ 2 * (B * O) := mul_le_mul_of_nonneg_left c1 (sq_nonneg m)
      have h3 : 2 * h ^ 2 * B / m * α ^ 2 + m / 2 * O - h * (2 * α * p) =
          (4 * h ^ 2 * B ^ 2 * α ^ 2 + m ^ 2 * (B * O) - 4 * h * B * α * (m * p)) /
            (2 * m * B) := by field_simp; ring
      have h4 : 0 ≤ (4 * h ^ 2 * B ^ 2 * α ^ 2 + m ^ 2 * (B * O) - 4 * h * B * α * (m * p)) /
          (2 * m * B) := div_nonneg (by nlinarith) (by positivity)
      linarith
  have d2 : h * (2 * q) ≤ G * P + m / 2 * O := by
    have h1 : 0 ≤ (h * q - G * P) ^ 2 := sq_nonneg _
    have h2 : h ^ 2 * q ^ 2 ≤ h ^ 2 * (P * (s ^ 2 * O)) :=
      mul_le_mul_of_nonneg_left c2 (sq_nonneg h)
    have h3 : h ^ 2 * s ^ 2 ≤ m / 2 * G := (div_le_iff₀ hG0).1 hh
    have h4 : h ^ 2 * (P * (s ^ 2 * O)) ≤ m / 2 * G * (P * O) := by
      calc _ = h ^ 2 * s ^ 2 * (P * O) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (mul_nonneg hP0 hO0)
    rcases hP0.eq_or_lt with hP1 | hP1
    · have hq0 : q = 0 := by
        rw [← hP1, zero_mul] at c2
        exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm c2 (sq_nonneg _))
      rw [hq0, ← hP1]
      have : 0 ≤ m / 2 * O := by positivity
      simpa using this
    · have h5 : 0 < G * P := mul_pos hG0 hP1
      have h6 : h * (2 * q) * (G * P) ≤ (G * P + m / 2 * O) * (G * P) := by nlinarith
      exact le_of_mul_le_mul_right h6 h5
  have e1 := form_le hM h₀ hG e
  rw [← hα] at e1
  have e2 := hodd o hoπ
  have e3 : form M f = form M e + form M o := by
    conv_lhs => rw [hf]
    exact form_even_add_odd hπ heπ hoπ
  have e4 : 0 ≤ 2 * h ^ 2 * B / m := by positivity
  have e5 : ∑ U, e U ^ 2 = α ^ 2 + P := by rw [hrsq]; ring
  have e6 : 0 ≤ 2 * h ^ 2 * B / m * (P + O) := mul_nonneg e4 (add_nonneg hP0 hO0)
  rw [form_addField, hfield, e3, hsq, mul_add]
  rw [← hO] at e2
  rw [e5] at e1 ⊢
  linarith

include hM in
/-- All eigenvalues in the field but one are below the second level. -/
theorem exists_forall_eigenvalue_le [Nonempty X] (h₀ : hM.eigenvalues i₀ = Λ)
    (hG : ∀ i, i ≠ i₀ → hM.eigenvalues i ≤ Λ - G) (hs : ∀ U, |S U| ≤ s) {h : ℝ}
    (hh : 0 ≤ h) : ∃ i₁, ∀ i, i ≠ i₁ →
      (isHermitian_addField hM S h).eigenvalues i ≤ Λ - G + h * s := by
  set hN := isHermitian_addField hM S h with hhN
  obtain ⟨i₁, hi₁⟩ := Finite.exists_max hN.eigenvalues
  refine ⟨i₁, fun i hi ↦ ?_⟩
  set v := hM.eigenfunction i₀ with hv
  set a := ∑ U, v U * hN.eigenfunction i₁ U with ha
  set b := ∑ U, v U * hN.eigenfunction i U with hb
  -- a combination that is orthogonal to the top eigenvector
  obtain ⟨x, y, hxy, hne⟩ : ∃ x y : ℝ, x * b + y * a = 0 ∧ 0 < x ^ 2 + y ^ 2 := by
    by_cases h1 : a = 0 ∧ b = 0
    · exact ⟨1, 0, by rw [h1.1, h1.2]; ring, by norm_num⟩
    · refine ⟨a, -b, by ring, ?_⟩
      rw [neg_sq]
      rcases not_and_or.1 h1 with h2 | h2
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h2) (sq_nonneg b)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero h2)
  set f : X → ℝ := fun U ↦ x * hN.eigenfunction i U + y * hN.eigenfunction i₁ U with hf
  have hc : ∀ j, hN.realCoefficient f j = x * (if j = i then 1 else 0) +
      y * if j = i₁ then 1 else 0 := fun j ↦ by
    rw [← hN.sum_eigenfunction_mul, ← hN.sum_eigenfunction_mul, mul_sum, mul_sum,
      ← sum_add_distrib]
    exact sum_congr rfl fun U _ ↦ by simp only [hf]; ring
  have hcα : hM.realCoefficient f i₀ = 0 := by
    rw [← hxy, hb, ha, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun U _ ↦ by simp only [hf]; ring
  have hsum : ∀ g : X → ℝ, ∑ j, g j * (x * (if j = i then 1 else 0) +
      y * if j = i₁ then 1 else 0) ^ 2 = g i * x ^ 2 + g i₁ * y ^ 2 := fun g ↦ by
    have h1 : ∀ j, g j * (x * (if j = i then 1 else 0) + y * if j = i₁ then 1 else 0) ^ 2 =
        (if j = i then g j * x ^ 2 else 0) + if j = i₁ then g j * y ^ 2 else 0 := fun j ↦ by
      by_cases h2 : j = i
      · subst h2
        simp only [ite_true, ite_eq_right hi]
        ring
      · by_cases h3 : j = i₁ <;> simp [h2, h3, Ne.symm hi]
    simp only [h1, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  have hE : form (addField M S h) f = hN.eigenvalues i * x ^ 2 + hN.eigenvalues i₁ * y ^ 2 := by
    rw [form, hN.sum_mul_mulVec]
    simp only [hc]
    exact hsum _
  have hnorm : ∑ U, f U ^ 2 = x ^ 2 + y ^ 2 := by
    rw [hN.sum_sq]
    simp only [hc]
    have := hsum fun _ ↦ 1
    simpa using this
  have h1 := form_le hM h₀ hG f
  rw [hcα] at h1
  have h2 : ∑ U, S U * f U ^ 2 ≤ s * ∑ U, f U ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun U _ ↦ mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hs U))
      (sq_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left h2 hh
  have h4 := form_addField (M := M) S h f
  rw [hE] at h4
  rw [hnorm] at h1 h3
  have h5 := mul_le_mul_of_nonneg_right (hi₁ i) (sq_nonneg y)
  have h6 : hN.eigenvalues i * (x ^ 2 + y ^ 2) ≤ (Λ - G + h * s) * (x ^ 2 + y ^ 2) := by
    linarith
  exact le_of_mul_le_mul_right h6 hne

include hM in
/-- The trace in a weak field. -/
theorem trace_addField_le [Nonempty X] (h₀ : hM.eigenvalues i₀ = Λ) (hG0 : 0 < G)
    (hG : ∀ i, i ≠ i₀ → hM.eigenvalues i ≤ Λ - G) (hπ : ∀ U U', M (π U) (π U') = M U U')
    (hππ : ∀ U, π (π U) = U) (hm : 0 < m)
    (hodd : ∀ o : X → ℝ, (∀ U, o (π U) = -o U) → form M o ≤ (Λ - m) * ∑ U, o U ^ 2)
    (hS : ∀ U, S (π U) = -S U) (hs : ∀ U, |S U| ≤ s) {h : ℝ} (hh0 : 0 ≤ h)
    (hh : h ^ 2 * s ^ 2 / G ≤ m / 2) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∑ U, (S U * hM.eigenfunction i₀ U) ^ 2 ≤ B) {T : ℝ} (hT : 0 ≤ T) :
    (NormedSpace.exp (T • addField M S h)).trace ≤
      Real.exp (T * (Λ + 2 * h ^ 2 * B / m)) +
        Fintype.card X * Real.exp (T * (Λ - G + h * s)) := by
  classical
  set hN := isHermitian_addField hM S h with hhN
  obtain ⟨i₁, hi₁⟩ := exists_forall_eigenvalue_le hM h₀ hG hs hh0
  rw [hN.trace_exp_smul, ← add_sum_erase _ _ (mem_univ i₁)]
  refine add_le_add (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hT)) ?_
  · have h1 := energy_add_le hM h₀ hG0 hG hπ hππ hm hodd hS hs hh hB0 hB (hN.eigenfunction i₁)
    have h2 := hN.sum_eigenfunction_mul i₁ i₁
    rw [ite_eq_left rfl] at h2
    have h3 : ∑ U, hN.eigenfunction i₁ U ^ 2 = 1 := by
      rw [← h2]
      exact sum_congr rfl fun U _ ↦ sq _
    rw [form, hN.energy_eigenfunction, h3, mul_one, mul_one] at h1
    exact h1
  · refine (sum_le_sum (g := fun _ ↦ Real.exp (T * (Λ - G + h * s))) fun i hi ↦
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hi₁ i (ne_of_mem_erase hi)) hT)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact_mod_cast card_le_univ _

include hM in
/-- **The response to an odd field bounds the first odd level.** -/
theorem response_le [Nonempty X] (h₀ : hM.eigenvalues i₀ = Λ) (hG0 : 0 < G)
    (hG : ∀ i, i ≠ i₀ → hM.eigenvalues i ≤ Λ - G) (hπ : ∀ U U', M (π U) (π U') = M U U')
    (hππ : ∀ U, π (π U) = U) (hm : 0 < m)
    (hodd : ∀ o : X → ℝ, (∀ U, o (π U) = -o U) → form M o ≤ (Λ - m) * ∑ U, o U ^ 2)
    (hS : ∀ U, S (π U) = -S U) (hs : ∀ U, |S U| ≤ s) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∑ U, (S U * hM.eigenfunction i₀ U) ^ 2 ≤ B) {χ : ℝ} (T₀ : ℕ)
    (hχ : ∀ T : ℕ, T₀ ≤ T → ∀ h : ℝ, 0 ≤ h → (1 + T * h ^ 2 * χ) *
      (NormedSpace.exp ((T : ℝ) • M)).trace ≤
        (NormedSpace.exp ((T : ℝ) • addField M S h)).trace) :
    χ ≤ 4 * B / m := by
  -- `h = θ/√T`, `T → ∞`
  have key : ∀ θ : ℝ, 0 < θ → 1 + θ ^ 2 * χ ≤ Real.exp (2 * θ ^ 2 * B / m) := fun θ hθ ↦ by
    have hsq : Tendsto (fun T : ℕ ↦ Real.sqrt T) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun T : ℕ ↦ Real.exp (2 * θ ^ 2 * B / m) + Fintype.card X *
        Real.exp (-(Real.sqrt T * (Real.sqrt T * G - θ * s)))) atTop
          (𝓝 (Real.exp (2 * θ ^ 2 * B / m) + Fintype.card X * 0)) := by
      refine tendsto_const_nhds.add (Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hsq.atTop_mul_atTop₀ ?_)))
      exact tendsto_atTop_add_const_right _ (-(θ * s)) (hsq.atTop_mul_const hG0)
    rw [mul_zero, add_zero] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop T₀, eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (θ ^ 2 * s ^ 2 / G / (m / 2))]
      with T hT hT1 hT2
    have hT0 : (0 : ℝ) < T := Nat.cast_pos.2 hT1
    have hr : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
    have hr0 : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0
    have hh2 : (θ / Real.sqrt T) ^ 2 = θ ^ 2 / T := by rw [div_pow, hr]
    have h1 := hχ T hT (θ / Real.sqrt T) (by positivity)
    have h2 := trace_addField_le hM h₀ hG0 hG hπ hππ hm hodd hS hs (h := θ / Real.sqrt T)
      (by positivity) (by
        rw [hh2]
        have h3 : θ ^ 2 / T * s ^ 2 / G = θ ^ 2 * s ^ 2 / G / T := by ring
        rw [h3, div_le_iff₀ hT0]
        rw [div_le_iff₀ (by positivity)] at hT2
        linarith) hB0 hB (T := T) hT0.le
    have h3 : Real.exp (T * Λ) ≤ (NormedSpace.exp ((T : ℝ) • M)).trace := by
      rw [hM.trace_exp_smul, ← h₀]
      exact single_le_sum (f := fun i ↦ Real.exp (T * hM.eigenvalues i))
        (fun _ _ ↦ (Real.exp_pos _).le) (mem_univ i₀)
    have h4 : (T : ℝ) * (θ / Real.sqrt T) ^ 2 = θ ^ 2 := by rw [hh2]; field_simp
    rw [h4] at h1
    by_cases hneg : 1 + θ ^ 2 * χ ≤ 0
    · exact hneg.trans (by positivity)
    · push Not at hneg
      have h5 := (mul_le_mul_of_nonneg_left h3 hneg.le).trans (h1.trans h2)
      have h6 : Real.exp (T * (Λ + 2 * (θ / Real.sqrt T) ^ 2 * B / m)) =
          Real.exp (2 * θ ^ 2 * B / m) * Real.exp (T * Λ) := by
        rw [← Real.exp_add, hh2]
        congr 1
        field_simp
        ring
      have h7 : Real.exp (T * (Λ - G + θ / Real.sqrt T * s)) =
          Real.exp (-(Real.sqrt T * (Real.sqrt T * G - θ * s))) * Real.exp (T * Λ) := by
        rw [← Real.exp_add]
        congr 1
        have h8 : (T : ℝ) * (θ / Real.sqrt T * s) = Real.sqrt T * θ * s := by
          nth_rw 1 [← hr]
          field_simp
        rw [mul_add, h8, mul_sub]
        nth_rw 2 [← hr]
        ring
      rw [h6, h7, ← mul_assoc, ← add_mul] at h5
      exact le_of_mul_le_mul_right h5 (Real.exp_pos _)
  -- `θ → 0`
  by_contra! hlt
  have hc0 : 0 ≤ 2 * B / m := by positivity
  set c := 2 * B / m with hc
  have h2c : 4 * B / m = 2 * c := by rw [hc]; ring
  rw [h2c] at hlt
  have h1 := key (Real.sqrt (1 / (2 * (c + 1)))) (by positivity)
  have h2 : Real.sqrt (1 / (2 * (c + 1))) ^ 2 = 1 / (2 * (c + 1)) := Real.sq_sqrt (by positivity)
  set x := 1 / (2 * (c + 1)) with hx
  have hx0 : 0 < x := by positivity
  have h3 : 2 * Real.sqrt x ^ 2 * B / m = x * c := by rw [h2, hc]; ring
  rw [h3, h2] at h1
  have h4 : x * c ≤ 1 / 2 := by
    rw [hx, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have h5 := Real.add_one_le_exp (-(x * c))
  have h6 : Real.exp (x * c) * Real.exp (-(x * c)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h7 : 0 ≤ x * c := by positivity
  have h8 : Real.exp (x * c) ≤ 1 + 2 * (x * c) := by nlinarith [Real.exp_pos (x * c)]
  have h9 := mul_lt_mul_of_pos_left hlt hx0
  linarith

/-! ### An upper bound for the trace in a field -/

include hM in
/-- **An upper bound for the response bounds the mean square.** If the trace in the field `h S` is
at most `1 + F T h² cosh(h T s)` times that without a field, then for the top eigenvector `v`
`‖S v‖⁴ ≤ F D`, `D` the energy of `S v` below the top: the inequality of Cauchy and Schwarz for
`(Λ - M)^{±1/2} S v`. -/
theorem sq_sum_sq_le [Nonempty X] (h₀ : hM.eigenvalues i₀ = Λ) (hG0 : 0 < G)
    (hG : ∀ i, i ≠ i₀ → hM.eigenvalues i ≤ Λ - G)
    (hv : ∀ U, hM.eigenfunction i₀ (π U) = hM.eigenfunction i₀ U)
    (hS : ∀ U, S (π U) = -S U) {F D : ℝ} (hD0 : 0 ≤ D)
    (hD : Λ * ∑ U, (S U * hM.eigenfunction i₀ U) ^ 2 -
      form M (fun U ↦ S U * hM.eigenfunction i₀ U) ≤ D)
    (hF : ∀ T : ℕ, 0 < T → ∀ h : ℝ, 0 ≤ h →
      (NormedSpace.exp ((T : ℝ) • addField M S h)).trace ≤
        (1 + F * T * h ^ 2 * Real.cosh (h * T * s)) * (NormedSpace.exp ((T : ℝ) • M)).trace) :
    (∑ U, (S U * hM.eigenfunction i₀ U) ^ 2) ^ 2 ≤ F * D := by
  classical
  set v := hM.eigenfunction i₀ with hvdef
  set x := ∑ U, (S U * v U) ^ 2 with hx
  have hx0 : 0 ≤ x := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hv1 : ∑ U, v U ^ 2 = 1 := by
    have h1 := hM.sum_eigenfunction_mul i₀ i₀
    rw [ite_eq_left rfl] at h1
    rw [← h1]
    exact sum_congr rfl fun U _ ↦ sq _
  have hzero : ∀ g : X → ℝ, (∀ U, g (π U) = -g U) → ∑ U, g U = 0 := fun g hg ↦ by
    have h1 := Equiv.sum_comp π g
    simp only [hg, sum_neg_distrib] at h1
    linarith
  have hMv : M *ᵥ v = Λ • v := by rw [hvdef, hM.mulVec_eigenfunction, h₀]
  -- the energy of a trial function
  have htrial : ∀ η h : ℝ, form (addField M S h) (fun U ↦ v U + η * h * (S U * v U)) ≥
      Λ * (1 + η ^ 2 * h ^ 2 * x) + h ^ 2 * (2 * η * x - η ^ 2 * D) := fun η h ↦ by
    have e1 : form M (fun U ↦ v U + η * h * (S U * v U)) = Λ + η ^ 2 * h ^ 2 *
        form M (fun U ↦ S U * v U) := by
      have h1 : (fun U ↦ v U + η * h * (S U * v U)) = v + (η * h) • fun U ↦ S U * v U := by
        funext U
        simp
      have h2 : ∑ U, (S U * v U) * (Λ * v U) = 0 := hzero _ fun U ↦ by rw [hS, hv]; ring
      have h3 : ∑ U, v U * (M *ᵥ fun U ↦ S U * v U) U = 0 := by
        have h4 : ∑ U, v U * (M *ᵥ fun U ↦ S U * v U) U = ∑ U, (S U * v U) * (M *ᵥ v) U := by
          simp only [mulVec, dotProduct, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun U _ ↦ sum_congr rfl fun U' _ ↦ ?_
          have h5 : M U' U = M U U' := by
            have := hM.apply U U'
            rwa [star_trivial] at this
          rw [h5]
          ring
        rw [h4, hMv]
        exact h2
      have h6 : form M v = Λ := by
        rw [form, hMv]
        simp only [Pi.smul_apply, smul_eq_mul]
        have h7 : ∀ U, v U * (Λ * v U) = Λ * v U ^ 2 := fun U ↦ by ring
        rw [sum_congr rfl fun U _ ↦ h7 U, ← mul_sum, hv1, mul_one]
      rw [h1, form, mulVec_add, mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_add, sum_add_distrib]
      have h8 : ∑ U, v U * (η * h * (M *ᵥ fun U ↦ S U * v U) U) = 0 := by
        have : ∀ U, v U * (η * h * (M *ᵥ fun U ↦ S U * v U) U) =
          η * h * (v U * (M *ᵥ fun U ↦ S U * v U) U) := fun U ↦ by ring
        rw [sum_congr rfl fun U _ ↦ this U, ← mul_sum, h3, mul_zero]
      have h9 : ∑ U, η * h * (S U * v U) * (M *ᵥ v) U = 0 := by
        rw [hMv]
        have : ∀ U, η * h * (S U * v U) * (Λ • v) U = η * h * ((S U * v U) * (Λ * v U)) :=
          fun U ↦ by rw [Pi.smul_apply, smul_eq_mul]; ring
        rw [sum_congr rfl fun U _ ↦ this U, ← mul_sum, h2, mul_zero]
      have h10 : ∑ U, η * h * (S U * v U) * (η * h * (M *ᵥ fun U ↦ S U * v U) U) =
          η ^ 2 * h ^ 2 * form M (fun U ↦ S U * v U) := by
        rw [form, mul_sum]
        exact sum_congr rfl fun U _ ↦ by ring
      rw [h8, h9, h10]
      change form M v + 0 + _ = _
      rw [h6]
      ring
    have e2 : ∑ U, S U * (v U + η * h * (S U * v U)) ^ 2 = 2 * η * h * x := by
      have h1 := hzero (fun U ↦ S U * v U ^ 2 + η ^ 2 * h ^ 2 * (S U ^ 3 * v U ^ 2)) fun U ↦ by
        rw [hS, hv]; ring
      have h2 : ∀ U, S U * (v U + η * h * (S U * v U)) ^ 2 = 2 * η * h * (S U * v U) ^ 2 +
          (S U * v U ^ 2 + η ^ 2 * h ^ 2 * (S U ^ 3 * v U ^ 2)) := fun U ↦ by ring
      rw [sum_congr rfl fun U _ ↦ h2 U, sum_add_distrib, h1, ← mul_sum, add_zero]
    rw [form_addField, e1, e2]
    have h3 := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ η ^ 2 * h ^ 2)
    linarith
  have hnorm : ∀ η h : ℝ, ∑ U, (v U + η * h * (S U * v U)) ^ 2 = 1 + η ^ 2 * h ^ 2 * x :=
    fun η h ↦ by
      have h1 := hzero (fun U ↦ S U * v U ^ 2) fun U ↦ by rw [hS, hv]; ring
      have h2 : ∀ U, (v U + η * h * (S U * v U)) ^ 2 = v U ^ 2 + 2 * η * h * (S U * v U ^ 2) +
          η ^ 2 * h ^ 2 * (S U * v U) ^ 2 := fun U ↦ by ring
      rw [sum_congr rfl fun U _ ↦ h2 U, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h1,
        hv1]
      ring
  -- the trace is at least the exponential of the energy of the trial function
  have hlow : ∀ η h : ℝ, ∀ T : ℕ, Real.exp (T * (Λ + h ^ 2 * (2 * η * x - η ^ 2 * D) /
      (1 + η ^ 2 * h ^ 2 * x))) ≤ (NormedSpace.exp ((T : ℝ) • addField M S h)).trace :=
    fun η h T ↦ by
      have hN := isHermitian_addField hM S h
      obtain ⟨j, hj⟩ := Finite.exists_max hN.eigenvalues
      have hpos : 0 < 1 + η ^ 2 * h ^ 2 * x := by positivity
      have h1 := form_le hN (Λ := hN.eigenvalues j) (G := 0) rfl
        (fun i _ ↦ by rw [sub_zero]; exact hj i) fun U ↦ v U + η * h * (S U * v U)
      rw [zero_mul, sub_zero, hnorm] at h1
      have h2 := (htrial η h).le.trans h1
      have h3 : Λ + h ^ 2 * (2 * η * x - η ^ 2 * D) / (1 + η ^ 2 * h ^ 2 * x) ≤
          hN.eigenvalues j := by
        have h4 : Λ + h ^ 2 * (2 * η * x - η ^ 2 * D) / (1 + η ^ 2 * h ^ 2 * x) =
            (Λ * (1 + η ^ 2 * h ^ 2 * x) + h ^ 2 * (2 * η * x - η ^ 2 * D)) /
              (1 + η ^ 2 * h ^ 2 * x) := by field_simp
        rw [h4, div_le_iff₀ hpos]
        exact h2
      rw [hN.trace_exp_smul]
      exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg T))).trans
        (single_le_sum (f := fun i ↦ Real.exp (T * hN.eigenvalues i))
          (fun _ _ ↦ (Real.exp_pos _).le) (mem_univ j))
  -- `h = θ/T`
  have key : ∀ η : ℝ, 2 * η * x - η ^ 2 * D ≤ F := by
    intro η
    set c := 2 * η * x - η ^ 2 * D with hc
    have hθ : ∀ θ : ℝ, 0 < θ → c ≤ F * Real.cosh (θ * s) := fun θ hθ ↦ by
      set N : ℝ := (Fintype.card X : ℝ) with hN
      have hT : Tendsto (fun T : ℕ ↦ (T : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have hinv : Tendsto (fun T : ℕ ↦ (θ / (T : ℝ)) ^ 2) atTop (𝓝 0) := by
        have := (tendsto_const_nhds (x := θ)).div_atTop hT
        simpa using this.pow 2
      have hdec : Tendsto (fun T : ℕ ↦ (T : ℝ) * Real.exp (-(G * T))) atTop (𝓝 0) := by
        have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (hT.const_mul_atTop hG0)
        have h2 := h1.const_mul G⁻¹
        rw [mul_zero] at h2
        refine h2.congr fun T ↦ ?_
        simp only [Function.comp_apply, pow_one]
        field_simp
      have hdec' : Tendsto (fun T : ℕ ↦ Real.exp (-(G * T))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (hT.const_mul_atTop hG0)
      have hl : Tendsto (fun T : ℕ ↦ θ ^ 2 * (c / (1 + η ^ 2 * (θ / T) ^ 2 * x))) atTop
          (𝓝 (θ ^ 2 * (c / (1 + η ^ 2 * 0 * x)))) :=
        (tendsto_const_nhds.div (((hinv.const_mul _).mul_const _).const_add 1)
          (by norm_num)).const_mul _
      have hr : Tendsto (fun T : ℕ ↦ F * θ ^ 2 * Real.cosh (θ * s) * (1 + N * Real.exp (-(G * T))) +
          N * (T * Real.exp (-(G * T)))) atTop
            (𝓝 (F * θ ^ 2 * Real.cosh (θ * s) * (1 + N * 0) + N * 0)) :=
        (((hdec'.const_mul _).const_add 1).const_mul _).add (hdec.const_mul _)
      have h1 := le_of_tendsto_of_tendsto hl hr (by
        filter_upwards [eventually_gt_atTop 0] with T hT0
        have hT' : (0 : ℝ) < T := Nat.cast_pos.2 hT0
        have h1 := (hlow η (θ / T) T).trans (hF T hT0 (θ / T) (by positivity))
        have h2 : (NormedSpace.exp ((T : ℝ) • M)).trace ≤
            Real.exp (T * Λ) * (1 + N * Real.exp (-(G * T))) := by
          rw [hM.trace_exp_smul, ← add_sum_erase _ _ (mem_univ i₀), h₀, mul_add, mul_one]
          refine add_le_add le_rfl ?_
          refine (sum_le_sum (g := fun _ ↦ Real.exp (T * (Λ - G))) fun i hi ↦
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hG i (ne_of_mem_erase hi))
              hT'.le)).trans ?_
          rw [sum_const, nsmul_eq_mul]
          have h3 : Real.exp (T * Λ) * (N * Real.exp (-(G * T))) =
              N * Real.exp (T * (Λ - G)) := by
            rw [mul_left_comm, ← Real.exp_add]
            congr 2
            ring
          rw [h3]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact Nat.cast_le.2 (card_le_univ _)
        set y := c / (1 + η ^ 2 * (θ / T) ^ 2 * x) with hy
        have h3 : Real.exp (T * (Λ + (θ / T) ^ 2 * c / (1 + η ^ 2 * (θ / T) ^ 2 * x))) =
            Real.exp (T * Λ) * Real.exp (θ ^ 2 * y / T) := by
          rw [← Real.exp_add]
          congr 1
          rw [mul_div_assoc, ← hy]
          field_simp
        have h4 : θ / (T : ℝ) * T * s = θ * s := by rw [div_mul_cancel₀ _ hT'.ne']
        have h5 : F * T * (θ / (T : ℝ)) ^ 2 = F * θ ^ 2 / T := by field_simp
        rw [h3, h4, h5] at h1
        have hq : 0 ≤ 1 + F * θ ^ 2 / T * Real.cosh (θ * s) := by
          by_contra! h6
          have h7 : 0 < (NormedSpace.exp ((T : ℝ) • M)).trace := by
            rw [hM.trace_exp_smul]
            exact sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty
          have h8 := mul_neg_of_neg_of_pos h6 h7
          have h9 := mul_pos (Real.exp_pos (T * Λ)) (Real.exp_pos (θ ^ 2 * y / T))
          linarith
        have h6 := h1.trans (mul_le_mul_of_nonneg_left h2 hq)
        have h7 : Real.exp (θ ^ 2 * y / T) ≤ (1 + F * θ ^ 2 / T * Real.cosh (θ * s)) *
            (1 + N * Real.exp (-(G * T))) := by
          refine le_of_mul_le_mul_left ?_ (Real.exp_pos (T * Λ))
          linarith
        have h8 := (Real.add_one_le_exp (θ ^ 2 * y / T)).trans h7
        have h9 := mul_le_mul_of_nonneg_left h8 hT'.le
        have h10 : (T : ℝ) * (θ ^ 2 * y / T + 1) = θ ^ 2 * y + T := by field_simp
        have h11 : (T : ℝ) * ((1 + F * θ ^ 2 / T * Real.cosh (θ * s)) *
            (1 + N * Real.exp (-(G * T)))) = T + (F * θ ^ 2 * Real.cosh (θ * s) *
              (1 + N * Real.exp (-(G * T))) + N * (T * Real.exp (-(G * T)))) := by
          field_simp
          ring
        rw [h10, h11] at h9
        linarith)
      have h2 : θ ^ 2 * c ≤ θ ^ 2 * (F * Real.cosh (θ * s)) := by
        simp only [mul_zero, zero_mul, add_zero, div_one, mul_one] at h1
        linarith
      exact le_of_mul_le_mul_left h2 (by positivity)
    have h1 : Tendsto (fun θ : ℝ ↦ F * Real.cosh (θ * s)) (𝓝[>] 0) (𝓝 (F * Real.cosh (0 * s))) :=
      ((continuous_const.mul (Real.continuous_cosh.comp
        (continuous_id.mul continuous_const))).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [zero_mul, Real.cosh_zero, mul_one] at h1
    exact ge_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with θ h using hθ θ h)
  -- the discriminant
  rcases hD0.eq_or_lt with h1 | h1
  · rw [← h1] at key ⊢
    have h2 : x = 0 := by
      by_contra hne
      have h3 : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hne)
      have h4 := key ((F + 1) / (2 * x))
      have h5 : 2 * ((F + 1) / (2 * x)) * x = F + 1 := by field_simp
      rw [h5] at h4
      linarith
    rw [h2]
    norm_num
  · have h2 := key (x / D)
    have h3 : 2 * (x / D) * x - (x / D) ^ 2 * D = x ^ 2 / D := by field_simp; ring
    rw [h3, div_le_iff₀ h1] at h2
    exact h2

end LGT.FieldResponse

end

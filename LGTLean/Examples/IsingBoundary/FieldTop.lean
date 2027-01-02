/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingEvenGap

/-!
# Variational inequalities for the field response

The traces control the energy at the top of the Ising matrix as
the period tends to infinity. The secant slopes from 0 to u and
from u to 2u bound the moment in every eigenvector at the top.
The matrix has the sign convention of the exponential in the trace.
-/

open Filter Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open FieldResponse

variable {X : Type*} [Fintype X] [DecidableEq X] {A B : Matrix X X ℝ} {Λ d : ℝ}

theorem top_le_of_traces (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hΛ : ∀ i, hA.eigenvalues i ≤ Λ)
    (htrace : ∀ᶠ T : ℕ in atTop, (NormedSpace.exp ((T : ℝ) • B)).trace ≤
      Real.exp (T * d) * (NormedSpace.exp ((T : ℝ) • A)).trace) (j : X) :
    hB.eigenvalues j ≤ Λ + d := by
  by_contra! h
  have hd : 1 < Real.exp (hB.eigenvalues j - (Λ + d)) :=
    Real.one_lt_exp_iff.mpr (sub_pos.mpr h)
  obtain ⟨T, ht, he⟩ := (htrace.and
    ((tendsto_pow_atTop_atTop_of_one_lt hd).eventually_gt_atTop (Fintype.card X : ℝ))).exists
  rw [hB.trace_exp_smul, hA.trace_exp_smul] at ht
  have h₁ := single_le_sum (s := univ) (f := fun i ↦ Real.exp (T * hB.eigenvalues i))
    (fun _ _ ↦ (Real.exp_pos _).le) (mem_univ j)
  have h₂ := sum_le_sum (s := univ) fun i _ ↦ Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hΛ i) (Nat.cast_nonneg T))
  rw [sum_const, card_univ, nsmul_eq_mul] at h₂
  rw [← Real.exp_natCast_mul, mul_sub, Real.exp_sub, lt_div_iff₀ (Real.exp_pos _),
    mul_add, Real.exp_add] at he
  linarith only [h₁, he, ht, mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (T * d)).le]

theorem top_form (hA : A.IsHermitian) (i : X) :
    form A (hA.eigenfunction i) = hA.eigenvalues i := by
  rw [form, hA.mulVec_eigenfunction]
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (hA.eigenfunction i _), ← sq, ← mul_sum]
  have h : ∑ x, hA.eigenfunction i x ^ 2 = 1 := by
    simpa only [sq, ite_true] using hA.sum_eigenfunction_mul i i
  rw [h, mul_one]

theorem form_le_max (hA : A.IsHermitian) {i : X}
    (hi : ∀ j, hA.eigenvalues j ≤ hA.eigenvalues i) (v : X → ℝ) :
    form A v ≤ hA.eigenvalues i * ∑ x, v x ^ 2 := by
  have h := FieldResponse.form_le hA (i₀ := i) (G := 0) rfl
    (fun j _ ↦ by rw [sub_zero]; exact hi j) v
  rwa [zero_mul, sub_zero] at h

/-- A secant of the top eigenvalue lies below the tangent taken at
its right endpoint. No simplicity assumption is needed. -/
theorem field_secant (hA : A.IsHermitian) (S : X → ℝ) (u v : ℝ)
    {i : X} (hi : ∀ j, (isHermitian_addField hA S v).eigenvalues j ≤
      (isHermitian_addField hA S v).eigenvalues i) (j : X) :
    (isHermitian_addField hA S u).eigenvalues j + (v - u) *
        ∑ x, S x * ((isHermitian_addField hA S u).eigenfunction j x) ^ 2 ≤
      (isHermitian_addField hA S v).eigenvalues i := by
  let B := isHermitian_addField hA S u
  have hn : ∑ x, B.eigenfunction j x ^ 2 = 1 := by
    simpa only [sq, ite_true] using B.sum_eigenfunction_mul j j
  have he := top_form B j
  have h := form_le_max _ hi (B.eigenfunction j)
  rw [hn, mul_one, form_addField] at h
  rw [form_addField] at he
  linarith only [h, he]

/-- At the zero-field starting point the same estimate bounds the
top eigenvalue of any reference matrix. -/
theorem field_excess (hA : A.IsHermitian) (S : X → ℝ) (u : ℝ)
    {i : X} (hi : ∀ j, hA.eigenvalues j ≤ hA.eigenvalues i) (j : X) :
    (isHermitian_addField hA S u).eigenvalues j - hA.eigenvalues i ≤
      u * ∑ x, S x * ((isHermitian_addField hA S u).eigenfunction j x) ^ 2 := by
  let B := isHermitian_addField hA S u
  have hn : ∑ x, B.eigenfunction j x ^ 2 = 1 := by
    simpa only [sq, ite_true] using B.sum_eigenfunction_mul j j
  have h := form_le_max hA hi (B.eigenfunction j)
  rw [hn, mul_one] at h
  rw [← top_form _ j, form_addField]
  linarith only [h]

end LGT.Ising.Boundary

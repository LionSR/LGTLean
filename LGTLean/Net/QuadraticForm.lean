/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Adjoint
import LGTLean.Net.Leakage.DiagonalEnd
import LGTLean.Net.SymmetricBasis

/-!
# The quadratic form of an operator on the finite combinations of a basis

For an operator `T` on a vector space `M` with a basis `b`, dense in `ℓ²` by the coefficients, the
real number `ManyBody.formValue b T x = Re ⟨x, T x⟩` is the quadratic form of `T` at a finite
combination `x`. It is used for bounds from below of unbounded operators: it is additive in `T`
(`ManyBody.formValue_add`), it is `‖B x‖²` for `T = B† B` (`ManyBody.formValue_mul_self`), at most
`C ‖x‖²` for an operator of norm `C` (`ManyBody.abs_formValue_le`), and
`Σ_k ω_k |x_k|²` for the multiplication by `ω` (`ManyBody.formValue_diagonalEnd`).

For `z A† L B` with `‖L‖ ≤ 1` it is at most `|z| (‖A x‖² + ‖B x‖²) / 2`
(`ManyBody.abs_formValue_smul_mul_mul_le`).

This file mentions no gauge theory and belongs in QICLean.
-/

open LGT
open scoped lp InnerProductSpace

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

variable (b) in
/-- **The quadratic form** `Re ⟨x, T x⟩` of an operator on the finite combinations of a basis. -/
def formValue (T : Module.End ℂ M) (x : M) : ℝ := (⟪toL2 b x, toL2 b (T x)⟫_ℂ).re

variable {T T' A A' B L : Module.End ℂ M} {C : ℝ} (x : M)

theorem formValue_add : formValue b (T + T') x = formValue b T x + formValue b T' x := by
  rw [formValue, LinearMap.add_apply, map_add, inner_add_right, Complex.add_re]
  rfl

theorem formValue_sum {ι : Type*} (s : Finset ι) (T : ι → Module.End ℂ M) :
    formValue b (∑ i ∈ s, T i) x = ∑ i ∈ s, formValue b (T i) x := by
  rw [formValue, LinearMap.sum_apply, map_sum, inner_sum, Complex.re_sum]
  rfl

theorem formValue_smul (c : ℝ) : formValue b ((c : ℂ) • T) x = c * formValue b T x := by
  rw [formValue, LinearMap.smul_apply, map_smul, inner_smul_right, Complex.re_ofReal_mul]
  rfl

theorem formValue_one : formValue b 1 x = ‖toL2 b x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) (toL2 b x)

theorem formValue_mul (h : IsAdjoint b A A') :
    formValue b (A * B) x = (⟪toL2 b (A' x), toL2 b (B x)⟫_ℂ).re := by
  rw [formValue, mul_apply_eq_comp, inner_toL2, inner_toL2, h.symm]

/-- The form of `B† B` is `‖B x‖²`. -/
theorem formValue_mul_self (h : IsAdjoint b A B) :
    formValue b (A * B) x = ‖toL2 b (B x)‖ ^ 2 := by
  rw [formValue_mul x h]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (toL2 b (B x))

theorem abs_formValue_le_norm : |formValue b T x| ≤ ‖toL2 b x‖ * ‖toL2 b (T x)‖ :=
  (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

theorem abs_formValue_le (h : IsL2Bounded b T C) :
    |formValue b T x| ≤ C * ‖toL2 b x‖ ^ 2 := by
  refine (abs_formValue_le_norm x).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (h x) (norm_nonneg (toL2 b x))]

/-- **A bound for hopping terms**: the form of `z A† L B` with `‖L‖ ≤ 1` is at most
`|z| (‖A x‖² + ‖B x‖²) / 2`. -/
theorem abs_formValue_smul_mul_mul_le (h : IsAdjoint b A A') (hL : IsL2Bounded b L 1) (z : ℂ) :
    |formValue b (z • (A * (L * B))) x| ≤
      ‖z‖ * ((‖toL2 b (A' x)‖ ^ 2 + ‖toL2 b (B x)‖ ^ 2) / 2) := by
  rw [formValue, LinearMap.smul_apply, map_smul, inner_smul_right, mul_apply_eq_comp, inner_toL2,
    ← h.symm, ← inner_toL2]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
  have h1 := hL (B x)
  rw [one_mul, ← mul_apply_eq_comp] at h1
  nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg (toL2 b (A' x))),
    sq_nonneg (‖toL2 b (A' x)‖ - ‖toL2 b (B x)‖)]

/-- The form of the multiplication by a real function `ω` of the configurations. -/
theorem formValue_diagonalEnd (ω : κ → ℝ) :
    formValue b (diagonalEnd b fun k ↦ (ω k : ℂ)) x =
      ∑ k ∈ (b.repr x).support, ω k * ‖b.repr x k‖ ^ 2 := by
  rw [formValue, inner_toL2, basisInner_eq_sum b subset_rfl, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [repr_diagonalEnd, mul_left_comm, Complex.re_ofReal_mul, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem formValue_diagonalEnd_mono {ω ω' : κ → ℝ} (h : ∀ k, ω k ≤ ω' k) :
    formValue b (diagonalEnd b fun k ↦ (ω k : ℂ)) x ≤
      formValue b (diagonalEnd b fun k ↦ (ω' k : ℂ)) x := by
  rw [formValue_diagonalEnd, formValue_diagonalEnd]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (h k) (sq_nonneg _)

theorem formValue_diagonalEnd_const (c : ℝ) :
    formValue b (diagonalEnd b fun _ ↦ (c : ℂ)) x = c * ‖toL2 b x‖ ^ 2 := by
  have h : (diagonalEnd b fun _ ↦ (c : ℂ)) = (c : ℂ) • 1 := b.ext fun k ↦ by
    rw [diagonalEnd_basis]
    rfl
  rw [h, formValue_smul, formValue_one]

/-- The multiplication by a real function is symmetric. -/
theorem isAdjoint_diagonalEnd_ofReal (ω : κ → ℝ) :
    IsAdjoint b (diagonalEnd b fun k ↦ (ω k : ℂ)) (diagonalEnd b fun k ↦ (ω k : ℂ)) := by
  classical
  refine isAdjoint_iff.mpr fun k l ↦ ?_
  rw [diagonalEnd_basis, diagonalEnd_basis, map_smul, map_smul, b.repr_self, b.repr_self,
    Finsupp.smul_apply, Finsupp.smul_apply]
  by_cases h : k = l
  · subst h
    simp
  · simp [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (Ne.symm h)]

/-- The norm after the multiplication by a real function. -/
theorem norm_sq_toL2_diagonalEnd (ω : κ → ℝ) :
    ‖toL2 b (diagonalEnd b (fun k ↦ (ω k : ℂ)) x)‖ ^ 2 =
      formValue b (diagonalEnd b fun k ↦ ((ω k ^ 2 : ℝ) : ℂ)) x := by
  have h : IsAdjoint b (diagonalEnd b fun k ↦ (ω k : ℂ)) (diagonalEnd b fun k ↦ (ω k : ℂ)) :=
    isAdjoint_diagonalEnd_ofReal ω
  rw [← formValue_mul_self x h, diagonalEnd_mul_diagonalEnd]
  simp only [sq, Complex.ofReal_mul]

end ManyBody

end

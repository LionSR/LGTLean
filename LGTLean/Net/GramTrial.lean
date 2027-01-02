/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.VectorForms

/-!
# Bounds for eigenvalues from quadratic forms and trial vectors

Let `A` be a complex square matrix, `Re ⟪v, A v⟫` its quadratic form (`ManyBody.formRe A v`) and
`‖v‖² = ∑ i, |v i|²` (`ManyBody.normSqSum v`).

* If `Re ⟪v, A v⟫ ≥ c ‖v‖²` for all `v`, every eigenvalue has real part at least `c`.
* If `A` is Hermitian and `Re ⟪v, A v⟫ ≤ c ‖v‖²` for one `v ≠ 0`, some eigenvalue is at most `c`.
* For a rectangular matrix `B`, with at least one row, a vector `u` with `‖B u‖² ≥ c ‖u‖²`, `u ≠ 0`
  if `c > 0`, gives a vector `v ≠ 0` with `‖Bᴴ v‖² ≥ c ‖v‖²`. For `c > 0` one takes `v = B u`. So a
  trial vector for `Bᴴ B` gives one for `B Bᴴ`, which may act on a much larger space.

## Main results

* `LGT.exists_adjoint_trial`, `LGT.le_re_spectrum_form`, `LGT.exists_mem_spectrum_le_form`.
-/

open Matrix Finset ManyBody

noncomputable section

namespace LGT

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Let `I` be nonempty and `‖B u‖² ≥ c ‖u‖²`, where `u ≠ 0` if `c > 0`. Then `‖Bᴴ v‖² ≥ c ‖v‖²` for
some `v ≠ 0`. -/
theorem exists_adjoint_trial [Nonempty I] (B : Matrix I J ℂ) (u : J → ℂ) {c : ℝ}
    (hu : 0 < c → 0 < normSqSum u)
    (h : c * normSqSum u ≤ normSqSum (B *ᵥ u)) :
    ∃ v : I → ℂ, v ≠ 0 ∧ c * normSqSum v ≤ normSqSum (Bᴴ *ᵥ v) := by
  rcases le_or_gt c 0 with hc | hc
  · obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨fun _ ↦ 1, fun he ↦ one_ne_zero (congrFun he i),
      (mul_nonpos_of_nonpos_of_nonneg hc (normSqSum_nonneg _)).trans (normSqSum_nonneg _)⟩
  have h1 := norm_dot_sq_le u (Bᴴ *ᵥ B *ᵥ u)
  have h2 := normSqSum_eq (B *ᵥ u)
  rw [star_mulVec] at h2
  rw [dotProduct_mulVec, h2, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
  have h3 := (mul_pos hc (hu hc)).trans_le h
  refine ⟨B *ᵥ u, ?_, le_of_mul_le_mul_left (by
    linarith [mul_le_mul_of_nonneg_right h h3.le]) (hu hc)⟩
  intro he
  simp [he, normSqSum] at h3

/-- If `Re ⟪v, A v⟫ ≥ c ‖v‖²` for all `v`, then every point of the spectrum of `A` has real part at
least `c`. -/
theorem le_re_spectrum_form [DecidableEq I] {A : Matrix I I ℂ} {z : ℂ} {c : ℝ}
    (h : ∀ v : I → ℂ, c * normSqSum v ≤ formRe A v) (hz : z ∈ spectrum ℂ A) :
    c ≤ z.re := by
  rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨v, hv', hv⟩ := hz.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hv'
  simpa using sub_le_re_of_mulVec_eq (S := A) (c := c) (le_refl 0)
    (fun _ _ ↦ by simp) h hv hv'

/-- If `A` is Hermitian and `Re ⟪v, A v⟫ ≤ c ‖v‖²` for some `v ≠ 0`, then `A` has a real eigenvalue
`x ≤ c`. -/
theorem exists_mem_spectrum_le_form [DecidableEq I] {A : Matrix I I ℂ} {c : ℝ}
    (hA : A.IsHermitian) {v : I → ℂ} (hv : v ≠ 0) (h : formRe A v ≤ c * normSqSum v) :
    ∃ x : ℝ, (x : ℂ) ∈ spectrum ℂ A ∧ x ≤ c := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_le (c := c) hA hv h
  refine ⟨_, ?_, hi⟩
  rw [hA.spectrum_eq_image_range]
  exact ⟨_, ⟨i, rfl⟩, rfl⟩

end LGT

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.VectorForms

/-!
# Rayleigh bounds using a trial vector in the smaller space

A right trial vector for a rectangular factor gives a left trial
vector, including when the factor vanishes. This file belongs in
QICLean.
-/

open Matrix Finset ManyBody

noncomputable section

namespace LGT

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A lower bound on the squared gain on a right vector yields
the same lower bound for a trial vector of the adjoint. -/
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

/-- A uniform lower bound for the form applies to every spectral value. -/
theorem le_re_spectrum_form [DecidableEq I] {A : Matrix I I ℂ} {z : ℂ} {c : ℝ}
    (h : ∀ v : I → ℂ, c * normSqSum v ≤ formRe A v) (hz : z ∈ spectrum ℂ A) :
    c ≤ z.re := by
  rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨v, hv', hv⟩ := hz.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hv'
  simpa using sub_le_re_of_mulVec_eq (S := A) (c := c) (le_refl 0)
    (fun _ _ ↦ by simp) h hv hv'

/-- A single trial vector yields a spectral upper bound. -/
theorem exists_mem_spectrum_le_form [DecidableEq I] {A : Matrix I I ℂ} {c : ℝ}
    (hA : A.IsHermitian) {v : I → ℂ} (hv : v ≠ 0) (h : formRe A v ≤ c * normSqSum v) :
    ∃ x : ℝ, (x : ℂ) ∈ spectrum ℂ A ∧ x ≤ c := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_le (c := c) hA hv h
  refine ⟨_, ?_, hi⟩
  rw [hA.spectrum_eq_image_range]
  exact ⟨_, ⟨i, rfl⟩, rfl⟩

end LGT

end

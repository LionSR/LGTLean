/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ApproximateEigenvector
import LGTLean.Net.IsolatedLevels

/-!
# The least positive point of the spectrum of a self-adjoint operator

A limit of real points of the spectrum of a self-adjoint operator is a point of the spectrum
(`ManyBody.mem_spectrumSet_of_real_approx`). So if the spectrum has a point other than `0`, and all
such points are at least `c > 0`, then there is a least one, the gap above `0`
(`ManyBody.exists_least_mem_spectrumSet`).

This file mentions no gauge theory and belongs in QICLean, with `ManyBody.spectrumSet`.
-/

noncomputable section

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : E →ₗ.[ℂ] E}

/-- A limit of real points of the spectrum is a point of the spectrum. -/
theorem mem_spectrumSet_of_real_approx (hA : IsSelfAdjoint A) {m : ℝ}
    (h : ∀ ε > 0, ∃ x : ℝ, (x : ℂ) ∈ spectrumSet A ∧ |x - m| ≤ ε) : (m : ℂ) ∈ spectrumSet A := by
  refine mem_spectrumSet_of_approx hA.isClosed fun ε hε ↦ ?_
  obtain ⟨x, hx, hxm⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨u, w, huw, hlt⟩ : ∃ u w, (u, w) ∈ A.graph ∧ ‖w - (x : ℂ) • u‖ < ε / 2 * ‖u‖ := by
    by_contra! hcon
    refine notMem_spectrumSet_of_le hA (half_pos hε) hcon ?_ hx
    simpa only [Complex.conj_ofReal] using hcon
  refine ⟨u, w, huw, fun h0 ↦ ?_, ?_⟩
  · rw [h0, norm_zero, mul_zero] at hlt
    exact absurd hlt (not_lt.2 (norm_nonneg _))
  · have h1 : w - (m : ℂ) • u = (w - (x : ℂ) • u) + ((x - m : ℝ) : ℂ) • u := by
      rw [Complex.ofReal_sub, sub_smul]
      abel
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_right hxm (norm_nonneg u)]

/-- **The gap above `0` is a point of the spectrum.** -/
theorem exists_least_mem_spectrumSet (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c)
    (h : ∀ z ∈ spectrumSet A, z = 0 ∨ c ≤ z.re) {x : ℝ} (hx : (x : ℂ) ∈ spectrumSet A)
    (hx0 : x ≠ 0) : ∃ m : ℝ, (m : ℂ) ∈ spectrumSet A ∧ c ≤ m ∧ m ≤ x ∧
      ∀ z ∈ spectrumSet A, z = 0 ∨ m ≤ z.re := by
  set S : Set ℝ := {y | (y : ℂ) ∈ spectrumSet A ∧ y ≠ 0} with hS
  have hSc : ∀ y ∈ S, c ≤ y := fun y hy ↦ by
    simpa using (h y hy.1).resolve_left (Complex.ofReal_ne_zero.2 hy.2)
  have hbdd : BddBelow S := ⟨c, hSc⟩
  have hne : S.Nonempty := ⟨x, hx, hx0⟩
  refine ⟨sInf S, mem_spectrumSet_of_real_approx hA fun ε hε ↦ ?_, le_csInf hne hSc,
    csInf_le hbdd ⟨hx, hx0⟩, fun z hz ↦ ?_⟩
  · obtain ⟨y, hy, hlt⟩ := Real.lt_sInf_add_pos hne hε
    refine ⟨y, hy.1, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.2 (csInf_le hbdd hy))]
    linarith
  · by_cases hz0 : z = 0
    · exact .inl hz0
    have h1 : z = (z.re : ℂ) :=
      (Complex.conj_eq_iff_re.1
      (Complex.conj_eq_iff_im.2 (im_eq_zero_of_mem_spectrumSet hA hz))).symm
    refine .inr (csInf_le hbdd ⟨h1 ▸ hz, fun h0 ↦ hz0 ?_⟩)
    rw [h1, h0, Complex.ofReal_zero]

end ManyBody

end

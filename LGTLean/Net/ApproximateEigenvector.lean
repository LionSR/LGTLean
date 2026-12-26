/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CompactResolvent

/-!
# Approximate eigenvectors belong to points of the spectrum

If a closed operator `A` has, for every `ε > 0`, a vector `x ≠ 0` in its domain with
`‖A x - z x‖ ≤ ε ‖x‖`, then `z` is in its spectrum (`ManyBody.mem_spectrumSet_of_approx`), which is
one half of Weyl's criterion.

This file mentions no gauge theory and belongs in QICLean, with `ManyBody.spectrumSet`.
-/

noncomputable section

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Approximate eigenvectors** of a closed operator belong to a point of its spectrum. -/
theorem mem_spectrumSet_of_approx [CompleteSpace E] {A : E →ₗ.[ℂ] E} (hA : A.IsClosed) {z : ℂ}
    (h : ∀ ε > 0, ∃ x y, (x, y) ∈ A.graph ∧ x ≠ 0 ∧ ‖y - z • x‖ ≤ ε * ‖x‖) :
    z ∈ spectrumSet A := by
  rw [spectrumSet, Set.mem_ofPred_eq]
  intro hbij
  set F : A.graph →L[ℂ] E := (ContinuousLinearMap.snd ℂ E E -
    z • ContinuousLinearMap.fst ℂ E E) ∘L A.graph.subtypeL with hF
  have hFz : ∀ w : A.graph, F w = w.val.2 - z • w.val.1 := fun _ ↦ rfl
  have hgc : CompleteSpace A.graph := hA.completeSpace_coe
  have hker : F.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    obtain ⟨x, hx1, hx2⟩ := (LinearPMap.mem_graph_iff _).1 w.property
    have h1 : A x - z • (x : E) = A 0 - z • ((0 : A.domain) : E) := by
      have h2 : F w = 0 := hw
      rw [hFz, ← hx1, ← hx2] at h2
      rw [h2]
      simp
    have h2 := hbij.1 h1
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [← hx1, h2]; rfl
    · rw [← hx2, h2]; simp
  have hrange : F.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w
    obtain ⟨x, hx⟩ := hbij.2 w
    exact ⟨⟨_, A.mem_graph x⟩, hx⟩
  let e := ContinuousLinearEquiv.ofBijective F hker hrange
  set C : ℝ := ‖(e.symm : E →L[ℂ] A.graph)‖ with hC
  have hC0 : 0 ≤ C := norm_nonneg _
  obtain ⟨x, y, hxy, hx, hle⟩ := h (1 / (2 * (C + 1))) (by positivity)
  let w : A.graph := ⟨(x, y), hxy⟩
  have h1 : ‖w‖ ≤ C * ‖F w‖ := by
    have h2 := (e.symm : E →L[ℂ] A.graph).le_opNorm (F w)
    have h3 : (e.symm : E →L[ℂ] A.graph) (F w) = w := e.symm_apply_apply w
    rwa [h3] at h2
  have h2 : ‖x‖ ≤ ‖w‖ := le_max_left _ _
  have h3 := h2.trans (h1.trans (mul_le_mul_of_nonneg_left hle hC0))
  have h4 : C * (1 / (2 * (C + 1)) * ‖x‖) ≤ 1 / 2 * ‖x‖ := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have h5 := norm_pos_iff.2 hx
  linarith

end ManyBody

end

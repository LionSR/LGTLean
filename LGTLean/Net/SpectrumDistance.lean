/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ApproximateEigenvector
import LGTLean.Net.GroundFlow
import LGTLean.Net.IsolatedLevels

/-!
# The distance of a number from the spectrum of a self-adjoint operator

Let `A` be a self-adjoint operator, not bounded in general, and `λ` a real number. If
`‖A x - λ x‖ ≤ s ‖x‖` for a vector `x ≠ 0` of the domain, there is a point of the spectrum of `A` at
a distance of at most `s` from `λ` (`ManyBody.UnitaryFlow.exists_mem_spectrumSet_abs_sub_le`, for
the generators of unitary groups, and `ManyBody.exists_mem_spectrumSet_abs_le` for `λ = 0`).

*Proof.* The resolvent `R = (A + i)⁻¹` is bounded and normal, so its norm is the absolute value of a
point `z` of its spectrum, and `z⁻¹ - i` is in the spectrum of `A`.

This file mentions no gauge theory and belongs in QICLean, with `ManyBody.spectrumSet`.
-/

open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : E →ₗ.[ℂ] E}

/-- The resolvent of a self-adjoint operator is normal. -/
theorem isStarNormal_resolventI (hA : IsSelfAdjoint A) :
    IsStarNormal (hA.resolventI (one_ne_zero : (1 : ℝ) ≠ 0)) := by
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  have h1' : (-1 : ℝ) ≠ 0 := neg_ne_zero.2 h1
  have hstar : star (hA.resolventI h1) = hA.resolventI h1' := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun w z ↦ ?_).symm
    rw [← inner_conj_symm, ← hA.inner_resolventI h1, inner_conj_symm]
  refine ⟨?_⟩
  rw [hstar]
  exact hA.commute_resolventI h1' h1

/-- A point `z ≠ 0` of the spectrum of `(A + i)⁻¹` gives the point `z⁻¹ - i` of that of `A`. -/
theorem mem_spectrumSet_of_resolventI (hA : IsSelfAdjoint A) {z : ℂ} (hz0 : z ≠ 0)
    (hz : z ∈ spectrum ℂ (hA.resolventI (one_ne_zero : (1 : ℝ) ≠ 0))) :
    z⁻¹ - Complex.I ∈ spectrumSet A := by
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  set R := hA.resolventI h1 with hR
  have hRg : ∀ w, (R w, w - Complex.I • R w) ∈ A.graph := fun w ↦ by
    simpa using hA.resolventI_mem_graph h1 w
  by_contra hzA
  rw [spectrumSet, Set.mem_ofPred_eq, not_not] at hzA
  have hop : ∀ u, (algebraMap ℂ (E →L[ℂ] E) z - R) u = z • u - R u := fun u ↦ by
    simp [Algebra.algebraMap_eq_smul_one]
  refine hz (ContinuousLinearMap.isUnit_iff_bijective.2 ⟨?_, fun w ↦ ?_⟩)
  · refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
    have h2 : R u = z • u := (sub_eq_zero.1 ((hop u).symm.trans hu)).symm
    have h3 := A.graph.smul_mem z⁻¹ (hRg u)
    rw [h2, Prod.smul_mk, smul_smul, inv_mul_cancel₀ hz0, one_smul] at h3
    obtain ⟨v, hv1, hv2⟩ := (LinearPMap.mem_graph_iff _).1 h3
    have h4 : v = 0 := hzA.1 (by
      have h4 : z⁻¹ • (u - Complex.I • z • u) = (z⁻¹ - Complex.I) • u := by
        rw [smul_sub, smul_comm Complex.I, smul_smul z⁻¹ z, inv_mul_cancel₀ hz0, one_smul, sub_smul]
      dsimp only
      rw [hv2, hv1, LinearPMap.map_zero, ZeroMemClass.coe_zero, smul_zero, sub_zero]
      exact sub_eq_zero.2 h4)
    rw [← show (v : E) = u from hv1, h4, ZeroMemClass.coe_zero]
  · obtain ⟨v, hv⟩ := hzA.2 (z⁻¹ • w)
    have hv' : A v + Complex.I • (v : E) = z⁻¹ • (w + v) := by
      have h2 : A v - (z⁻¹ - Complex.I) • (v : E) = z⁻¹ • w := hv
      rw [smul_add, ← h2, sub_smul]
      abel
    have h3 : R (z⁻¹ • (w + v)) = v := by
      have h4 := hA.resolventI_apply_add h1 (A.mem_graph v)
      rwa [Complex.ofReal_one, one_mul, hv'] at h4
    refine ⟨z⁻¹ • (w + v), ?_⟩
    rw [hop, h3, smul_smul, mul_inv_cancel₀ hz0, one_smul, add_sub_cancel_right]

/-- For a vector of the domain of a self-adjoint operator `‖A x + i x‖² = ‖A x‖² + ‖x‖²`. -/
theorem norm_add_I_smul_sq (hA : IsSelfAdjoint A) {x y : E} (hxy : (x, y) ∈ A.graph) :
    ‖y + Complex.I • x‖ ^ 2 = ‖y‖ ^ 2 + ‖x‖ ^ 2 := by
  have h4 : (⟪y, Complex.I • x⟫_ℂ).re = 0 := by
    have h5 := hA.mem_graph_iff_inner.mp hxy _ _ hxy
    have h6 := congrArg Complex.im h5
    rw [← inner_conj_symm, Complex.conj_im] at h6
    have h7 : (⟪y, x⟫_ℂ).im = 0 := by
      rw [h5]
      linarith
    rw [inner_smul_right, Complex.I_mul_re, h7, neg_zero]
  have h8 := norm_add_sq (𝕜 := ℂ) y (Complex.I • x)
  rw [show RCLike.re ⟪y, Complex.I • x⟫_ℂ = 0 from h4, norm_smul, Complex.norm_I, one_mul] at h8
  linarith

/-- **The distance of zero from the spectrum**: if `‖A x‖ ≤ s ‖x‖` for a vector `x ≠ 0` of the
domain, a point `e` of the spectrum of `A` has `|e| ≤ s`. -/
theorem exists_mem_spectrumSet_abs_le (hA : IsSelfAdjoint A) {x y : E} (hxy : (x, y) ∈ A.graph)
    (hx : x ≠ 0) {s : ℝ} (h : ‖y‖ ≤ s * ‖x‖) : ∃ e : ℝ, (e : ℂ) ∈ spectrumSet A ∧ |e| ≤ s := by
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hs : 0 ≤ s := nonneg_of_mul_nonneg_left ((norm_nonneg y).trans h) hx0
  have : Nontrivial E := ⟨x, 0, hx⟩
  set R := hA.resolventI h1 with hR
  have hnormal : IsStarNormal R := isStarNormal_resolventI hA
  -- the norm of the resolvent
  have hRn : 1 ≤ ‖R‖ ^ 2 * (s ^ 2 + 1) := by
    have h2 : R (y + Complex.I • x) = x := by
      simpa using hA.resolventI_apply_add h1 hxy
    have h3 := R.le_opNorm (y + Complex.I • x)
    rw [h2] at h3
    have h4 : ‖x‖ ^ 2 ≤ ‖R‖ ^ 2 * (s ^ 2 + 1) * ‖x‖ ^ 2 := by
      calc ‖x‖ ^ 2 ≤ (‖R‖ * ‖y + Complex.I • x‖) ^ 2 := by gcongr
        _ = ‖R‖ ^ 2 * (‖y‖ ^ 2 + ‖x‖ ^ 2) := by rw [mul_pow, norm_add_I_smul_sq hA hxy]
        _ ≤ ‖R‖ ^ 2 * ((s * ‖x‖) ^ 2 + ‖x‖ ^ 2) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right (by rwa [one_mul]) (by positivity : 0 < ‖x‖ ^ 2)
  obtain ⟨z, hz, hzR⟩ := spectrum.exists_eNorm_eq_spectralRadius R
  rw [IsStarNormal.spectralRadius_eq_nnNorm R] at hzR
  have hzn : ‖z‖ = ‖R‖ := by simpa using congrArg ENNReal.toReal hzR
  rw [← hzn] at hRn
  have hz0 : z ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hRn
    norm_num at hRn
  have h2 := mem_spectrumSet_of_resolventI hA hz0 hz
  have h3 := im_eq_zero_of_mem_spectrumSet hA h2
  set e := z⁻¹ - Complex.I with he
  have h4 : e = (e.re : ℂ) := Complex.ext rfl (by rw [h3, Complex.ofReal_im])
  refine ⟨e.re, h4 ▸ h2, abs_le_of_sq_le_sq ?_ hs⟩
  have h5 : ‖z⁻¹‖ ^ 2 = e.re ^ 2 + 1 := by
    have h6 : z⁻¹ = e + Complex.I := by rw [he, sub_add_cancel]
    rw [h6, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, h3, Complex.I_re,
      Complex.I_im]
    ring
  have h6 : ‖z⁻¹‖ ^ 2 ≤ s ^ 2 + 1 := by
    rw [norm_inv, inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  linarith

/-- **The distance of a number from the spectrum** of the generator `A` of a unitary group: if
`‖A x - λ x‖ ≤ s ‖x‖` for a vector `x ≠ 0` of the domain, a point `e` of the spectrum of `A` has
`|e - λ| ≤ s`. -/
theorem UnitaryFlow.exists_mem_spectrumSet_abs_sub_le (V : UnitaryFlow E) {x y : E}
    (hxy : (x, y) ∈ V.generator.graph) (hx : x ≠ 0) {lam s : ℝ}
    (h : ‖y - (lam : ℂ) • x‖ ≤ s * ‖x‖) :
    ∃ e : ℝ, (e : ℂ) ∈ spectrumSet V.generator ∧ |e - lam| ≤ s := by
  have hV := (V.rotate lam).isSelfAdjoint_generator
  obtain ⟨e, he, hes⟩ := exists_mem_spectrumSet_abs_le hV
    (UnitaryFlow.mem_generator_graph_rotate lam hxy) hx h
  refine ⟨e + lam, mem_spectrumSet_of_approx V.isSelfAdjoint_generator.isClosed fun ε hε ↦ ?_,
    by rwa [add_sub_cancel_right]⟩
  obtain ⟨u, w, huw, hlt⟩ : ∃ u w, (u, w) ∈ (V.rotate lam).generator.graph ∧
      ‖w - (e : ℂ) • u‖ < ε * ‖u‖ := by
    by_contra! hcon
    refine notMem_spectrumSet_of_le hV hε hcon ?_ he
    simpa only [Complex.conj_ofReal] using hcon
  refine ⟨u, _, UnitaryFlow.mem_generator_graph_of_rotate lam huw, fun h0 ↦ ?_, ?_⟩
  · rw [h0, norm_zero, mul_zero] at hlt
    exact absurd hlt (not_lt.2 (norm_nonneg _))
  · refine le_of_eq_of_le (congrArg _ ?_) hlt.le
    rw [Complex.ofReal_add, add_smul]
    abel

end ManyBody

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.VacuumPenaltyGap

/-!
# An operator that is exactly diagonal on a space of low states

Let `Ψ_j`, `q` in number, be orthonormal with the span `W`, let the self-adjoint `A'` map `W` to
`W`, and let its matrix elements between the `Ψ_j` be within `κ` of those of `A`. Let `v_j` be
another orthonormal basis of `W` in which `A` is diagonal, `⟨v_i, A v_j⟩ = δ_ij m_j`. For a filtered
operator `A'` the `v_j` are eigenvectors of `A'` up to a small error only.
`LGT.FluxTail.exists_diagonal_on_span`: there is a self-adjoint `A''` within `κ q²` of `A'` that
maps `W` to `W` and has the eigenvectors `v_j` with the eigenvalues `m_j`.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

variable {F J : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Fintype J]

omit [CompleteSpace F] in
/-- The norm of a combination of orthonormal vectors. -/
theorem norm_sq_sum_smul_of_orthonormal {v : J → F} (hv : Orthonormal ℂ v) (c : J → ℂ) :
    ‖∑ i, c i • v i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  have h1 := hv.inner_sum c c Finset.univ
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ((‖∑ i, c i • v i‖ ^ 2 : ℝ) : ℂ) = ((∑ i, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact h1.trans (Finset.sum_congr rfl fun i _ ↦ Complex.conj_mul' (c i))
  exact_mod_cast h2

omit [CompleteSpace F] in
theorem eq_sum_inner_of_mem_span {v : J → F} (hv : Orthonormal ℂ v) {y : F}
    (hy : y ∈ Submodule.span ℂ (Set.range v)) : y = ∑ i, ⟪v i, y⟫_ℂ • v i := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hy
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hv.inner_right_fintype]

/-- **An operator near `A'` that is diagonal on `W`.** -/
theorem exists_diagonal_on_span [DecidableEq J] {Ψ v : J → F} (hΨ : Orthonormal ℂ Ψ)
    (hv : Orthonormal ℂ v) (hvΨ : Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range Ψ))
    {A A' : F →L[ℂ] F} (hA' : IsSelfAdjoint A')
    (hAW : ∀ w ∈ Submodule.span ℂ (Set.range Ψ), A' w ∈ Submodule.span ℂ (Set.range Ψ)) {κ : ℝ}
    (hκ : ∀ i j, ‖⟪Ψ i, A' (Ψ j)⟫_ℂ - ⟪Ψ i, A (Ψ j)⟫_ℂ‖ ≤ κ) {m : J → ℝ}
    (hdiag : ∀ i j, ⟪v i, A (v j)⟫_ℂ = if i = j then (m j : ℂ) else 0) {ε : ℝ}
    (hsep : ∀ i j, i ≠ j → ε ≤ |m i - m j|) (hε : 0 ≤ ε) :
    ∃ A'' : F →L[ℂ] F, IsSelfAdjoint A'' ∧ ‖A' - A''‖ ≤ κ * Fintype.card J ^ 2 ∧
      (∀ w ∈ Submodule.span ℂ (Set.range Ψ), A'' w ∈ Submodule.span ℂ (Set.range Ψ)) ∧
      (∀ j, A'' (v j) = (m j : ℂ) • v j) ∧
      ∀ j, ∀ w ∈ Submodule.span ℂ (Set.range Ψ),
        ε ^ 2 * (‖w‖ ^ 2 - ‖⟪v j, w⟫_ℂ‖ ^ 2) ≤ ‖A'' w - (m j : ℂ) • w‖ ^ 2 := by
  set W := Submodule.span ℂ (Set.range Ψ) with hW
  have hfd : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range Ψ)
  have hvW : ∀ i, v i ∈ W := fun i ↦ hvΨ ▸ Submodule.subset_span ⟨i, rfl⟩
  have hΨW : ∀ i, Ψ i ∈ W := fun i ↦ Submodule.subset_span ⟨i, rfl⟩
  have hexp : ∀ w ∈ W, w = ∑ i, ⟪v i, w⟫_ℂ • v i := fun w hw ↦
    eq_sum_inner_of_mem_span hv (hvΨ ▸ hw)
  set P := W.starProjection with hP
  have hPW : ∀ w ∈ W, P w = w := fun w hw ↦ W.starProjection_eq_self_iff.2 hw
  have hPs : IsSelfAdjoint P := isSelfAdjoint_starProjection W
  -- the diagonal operator
  set D : F →L[ℂ] F := ∑ i, (m i : ℂ) • InnerProductSpace.rankOne ℂ (v i) (v i) with hD
  have hDa : ∀ x, D x = ∑ i, ((m i : ℂ) * ⟪v i, x⟫_ℂ) • v i := fun x ↦ by
    simp only [hD, _root_.sum_apply, _root_.smul_apply, InnerProductSpace.rankOne_apply, smul_smul]
  have hDW : ∀ x, D x ∈ W := fun x ↦ by
    rw [hDa]
    exact W.sum_mem fun i _ ↦ W.smul_mem _ (hvW i)
  have hDs : IsSelfAdjoint D := isSelfAdjoint_sum _ fun i _ ↦ by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_smulₛₗ, InnerProductSpace.adjoint_rankOne,
      Complex.conj_ofReal]
  have hDi : ∀ i x, ⟪v i, D x⟫_ℂ = (m i : ℂ) * ⟪v i, x⟫_ℂ := fun i x ↦ by
    rw [hDa, hv.inner_right_fintype]
  have hcomm : P * A' = A' * P := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change P (A' x) = A' (P x)
    have h1 : A' (x - P x) ∈ Wᗮ := (Submodule.mem_orthogonal _ _).2 fun y hy ↦ by
      have h2 := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hA') y (x - P x)
      change ⟪A' y, x - P x⟫_ℂ = ⟪y, A' (x - P x)⟫_ℂ at h2
      rw [← h2]
      exact (Submodule.mem_orthogonal _ _).1 (W.sub_starProjection_mem_orthogonal x) _ (hAW y hy)
    have h2 : A' x = A' (P x) + A' (x - P x) := by rw [← map_add, add_sub_cancel]
    rw [h2, map_add, hPW _ (hAW _ (W.starProjection_apply_mem x)),
      W.starProjection_apply_eq_zero_iff.2 h1, add_zero]
  have hA''a : ∀ w ∈ W, (A' * (1 - P) + D) w = D w := fun w hw ↦ by
    change A' (w - P w) + D w = D w
    rw [hPW w hw, sub_self, map_zero, zero_add]
  have hDw : ∀ j, ∀ w ∈ W, D w - (m j : ℂ) • w =
      ∑ i, (((m i - m j : ℝ) : ℂ) * ⟪v i, w⟫_ℂ) • v i := fun j w hw ↦ by
    rw [hDa]
    nth_rw 2 [hexp w hw]
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    module
  refine ⟨A' * (1 - P) + D, ?_, ?_, fun w hw ↦ by rw [hA''a w hw]; exact hDW w, fun j ↦ ?_,
    fun j w hw ↦ ?_⟩
  · refine IsSelfAdjoint.add ?_ hDs
    rw [IsSelfAdjoint, star_mul, star_sub, star_one, hPs.star_eq, hA'.star_eq, sub_mul, mul_sub,
      one_mul, mul_one, hcomm]
  · -- the difference acts on `W`
    have hκ0 : ∀ _ : J, 0 ≤ κ := fun j ↦ (norm_nonneg _).trans (hκ j j)
    have hC : 0 ≤ κ * Fintype.card J ^ 2 := by
      rcases isEmpty_or_nonempty J with h0 | ⟨⟨j⟩⟩
      · simp
      · exact mul_nonneg (hκ0 j) (sq_nonneg _)
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
    set w := P x with hw
    have hwW : w ∈ W := W.starProjection_apply_mem x
    have hdiff : (A' - (A' * (1 - P) + D)) x = A' w - D w := by
      change A' x - (A' (x - P x) + D x) = A' w - D w
      have h1 : D x = D w := by
        rw [hDa, hDa]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h2 := (Submodule.mem_orthogonal _ _).1 (W.sub_starProjection_mem_orthogonal x) _
          (hvW i)
        rw [inner_sub_right, sub_eq_zero] at h2
        rw [h2]
      rw [h1, map_sub]
      abel
    rw [hdiff]
    -- `A w - D w` is orthogonal to `W`
    have h1 : ∀ i, ⟪Ψ i, D w⟫_ℂ = ⟪Ψ i, A w⟫_ℂ := fun i ↦ by
      have h2 : ∀ l, ⟪v l, A w⟫_ℂ = (m l : ℂ) * ⟪v l, w⟫_ℂ := fun l ↦ by
        conv_lhs => rw [hexp w hwW]
        rw [map_sum, inner_sum, Finset.sum_eq_single l]
        · rw [map_smul, inner_smul_right, hdiag, ite_eq_left rfl, mul_comm]
        · intro l' _ hl
          rw [map_smul, inner_smul_right, hdiag, ite_eq_right hl.symm, mul_zero]
        · exact fun h0 ↦ absurd (Finset.mem_univ l) h0
      conv_lhs => rw [hexp _ (hΨW i)]
      conv_rhs => rw [hexp _ (hΨW i)]
      rw [sum_inner, sum_inner]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [inner_smul_left, inner_smul_left, hDi, h2]
    have hc : ∀ j, ‖⟪Ψ j, w⟫_ℂ‖ ≤ ‖x‖ := fun j ↦ by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hΨ.1 j, one_mul]
      exact W.norm_starProjection_apply_le x
    have h2 : ∀ i, ‖⟪Ψ i, A' w - D w⟫_ℂ‖ ≤ Fintype.card J * (κ * ‖x‖) := fun i ↦ by
      rw [inner_sub_right, h1]
      conv_lhs => rw [eq_sum_inner_of_mem_span hΨ hwW]
      simp only [map_sum, map_smul, inner_sum, inner_smul_right, ← Finset.sum_sub_distrib,
        ← mul_sub]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (κ * ‖x‖) fun j _ ↦ ?_).trans
        (le_of_eq (by rw [Finset.card_univ, nsmul_eq_mul])))
      rw [norm_mul, mul_comm]
      exact mul_le_mul (hκ i j) (hc j) (norm_nonneg _) (hκ0 j)
    rw [eq_sum_inner_of_mem_span hΨ (W.sub_mem (hAW w hwW) (hDW w))]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (Fintype.card J * (κ * ‖x‖)) fun i _ ↦ ?_).trans
        (le_of_eq (by rw [Finset.card_univ, nsmul_eq_mul]; ring)))
    rw [norm_smul, hΨ.1 i, mul_one]
    exact h2 i
  · rw [hA''a _ (hvW j), hDa, Finset.sum_eq_single j]
    · rw [inner_self_eq_norm_sq_to_K, hv.1 j]
      simp
    · intro i _ hij
      rw [hv.2 hij, mul_zero, zero_smul]
    · exact fun h0 ↦ absurd (Finset.mem_univ j) h0
  · rw [hA''a w hw, hDw j w hw, norm_sq_sum_smul_of_orthonormal hv]
    have h1 : ‖w‖ ^ 2 = ∑ i, ‖⟪v i, w⟫_ℂ‖ ^ 2 := by
      conv_lhs => rw [hexp w hw]
      exact norm_sq_sum_smul_of_orthonormal hv _
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_left, Finset.mul_sum]
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j _) fun _ _ _ ↦ sq_nonneg _)
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hε (hsep i j (Finset.ne_of_mem_erase hi)) 2) (sq_nonneg _)

end FluxTail

end LGT

end

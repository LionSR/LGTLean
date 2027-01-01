/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GappedVacua

/-!
# Replacing a band by one eigenvalue

A band of width `δ` with lower edge `E` can be made into the ground
eigenspace at `E` at a cost at most `δ` in operator norm. The modified
Hamiltonian need not be local. Locality estimates must be applied to the
original Hamiltonian, with the difference of the two evolutions accounted for.

This is a finite-dimensional result for the `IsGappedVacua` interface of LGTLean.
It can move to QICLean with that interface.
-/

open Matrix ManyBody SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT.IsGappedVacua

variable {n J : Type*} [Fintype n] [DecidableEq n]
  {H : Matrix n n ℂ} {v : J → EuclideanSpace ℂ n} {E δ Δ : ℝ}

local notation "W" => Submodule.span ℂ (Set.range v)

/-- On the band, the norm of the Hamiltonian measured from its lower edge
is bounded by the width. There is no factor depending on the multiplicity. -/
theorem norm_sub_lowerEdge_le (h : IsGappedVacua H v E δ Δ)
    (hδ : 0 ≤ δ) (hsep : δ < Δ) {x : EuclideanSpace ℂ n} (hx : x ∈ W) :
    ‖toEuclideanLin H x - (E : ℂ) • x‖ ≤ δ * ‖x‖ := by
  let b := h.isHermitian.eigenvectorBasis
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, ← b.sum_sq_norm_inner_right, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : toEuclideanLin H (b i) = (h.isHermitian.eigenvalues i : ℂ) • b i := by
    apply WithLp.ofLp_injective 2
    exact mulVec_eigenvectorBasis_complex h.isHermitian i
  rw [inner_sub_right, inner_toEuclideanLin_comm h.isHermitian, hi, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow]
  rcases h.eigenvector_cases hsep i with ⟨_, h₁, h₂⟩ | ⟨hm, _⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr h₁) (by linarith) 2) (sq_nonneg _)
  · have hz : ⟪b i, x⟫_ℂ = 0 := (Submodule.mem_orthogonal' _ _).1 hm x hx
    simp [hz]

/-- Every zero-width band with a positive gap is the full ground space. -/
theorem groundSpace_eq_span_of_zero (h : IsGappedVacua H v E 0 Δ) (hΔ : 0 < Δ) :
    groundSpace H E = W := by
  refine le_antisymm ?_ ?_
  · intro x hx
    apply h.mem_of_inner_eq_zero
    intro i hi
    have hg := ((h.eigenvector_cases hΔ i).resolve_left fun a ↦ hi a.1).2
    have hb : toEuclideanLin H (h.isHermitian.eigenvectorBasis i) =
        (h.isHermitian.eigenvalues i : ℂ) • h.isHermitian.eigenvectorBasis i := by
      apply WithLp.ofLp_injective 2
      exact mulVec_eigenvectorBasis_complex h.isHermitian i
    have eq := inner_toEuclideanLin_comm h.isHermitian (h.isHermitian.eigenvectorBasis i) x
    rw [hb, mem_groundSpace_iff.mp hx, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at eq
    exact (mul_left_cancel₀ (show (E : ℂ) - (h.isHermitian.eigenvalues i : ℂ) ≠ 0 from
      sub_ne_zero.mpr (by exact_mod_cast (show E ≠ h.isHermitian.eigenvalues i by linarith)))
      (by rw [mul_zero, sub_mul, sub_eq_zero.mpr eq]))
  · intro x hx
    have ha := h.norm_sub_lowerEdge_le le_rfl hΔ hx
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at ha
    exact mem_groundSpace_iff.mpr ha

theorem isGapped_of_zero [Nonempty J] (h : IsGappedVacua H v E 0 Δ) (hΔ : 0 < Δ) :
    IsGapped H E Δ := by
  refine (isGapped_iff_eigenvalues h.isHermitian).2 ⟨?_, fun i ↦ ?_⟩
  · obtain ⟨j⟩ := ‹Nonempty J›
    rw [h.groundSpace_eq_span_of_zero hΔ]
    intro hbot
    have hj : v j ∈ W := Submodule.subset_span (Set.mem_range_self j)
    rw [hbot, Submodule.mem_bot] at hj
    exact h.orthonormal.ne_zero j hj
  · rcases h.eigenvector_cases hΔ i with ⟨_, h₁, h₂⟩ | ⟨_, h₃⟩
    · exact Or.inl (by linarith)
    · exact Or.inr h₃

/-- Collapse all energies of the band to `E` and leave its orthogonal complement unchanged. -/
theorem exists_flat [Nonempty J] (h : IsGappedVacua H v E δ Δ)
    (hδ : 0 ≤ δ) (hsep : δ < Δ) :
    ∃ K : Matrix n n ℂ, K.IsHermitian ∧ IsGapped K E Δ ∧ groundSpace K E = W ∧
      ‖K - H‖ ≤ δ ∧ ∀ x ∈ (W)ᗮ, toEuclideanLin K x = toEuclideanLin H x := by
  let P := (W).starProjection
  let T := toEuclideanCLM (n := n) (𝕜 := ℂ)
  let D := T H - (E : ℂ) • 1
  let K := T.symm (T H - P * D * P)
  have hK : T K = T H - P * D * P := T.apply_symm_apply _
  have hP : star P = P := (isSelfAdjoint_starProjection _).star_eq
  have hH : star (T H) = T H := by rw [← map_star, h.isHermitian.isSelfAdjoint.star_eq]
  have hD : star D = D := by
    simp only [D, star_sub, star_smul, star_one, hH, Complex.star_def, Complex.conj_ofReal]
  have herm : K.IsHermitian := by
    rw [isHermitian_iff_isSelfAdjoint, isSelfAdjoint_iff]
    apply T.injective
    change T (star K) = T K
    rw [map_star, hK, star_sub, star_mul, star_mul, hP, hH, hD, mul_assoc]
  have act (x : EuclideanSpace ℂ n) :
      toEuclideanLin K x = toEuclideanLin H x -
        P (toEuclideanLin H (P x) - (E : ℂ) • P x) := by
    change T K x = T H x - P (T H (P x) - (E : ℂ) • P x)
    rw [hK]
    rfl
  have low (x : EuclideanSpace ℂ n) (hx : x ∈ W) : toEuclideanLin K x = (E : ℂ) • x := by
    have h₁ : P x = x := Submodule.starProjection_eq_self_iff.mpr hx
    have h₂ : P (toEuclideanLin H x) = toEuclideanLin H x :=
      Submodule.starProjection_eq_self_iff.mpr (h.mem_of_mem hx)
    rw [act, h₁, map_sub, map_smul, h₁, h₂, sub_sub_cancel]
  have high (x : EuclideanSpace ℂ n) (hx : x ∈ (W)ᗮ) :
      toEuclideanLin K x = toEuclideanLin H x := by
    have h₁ : P x = 0 := (W).starProjection_apply_eq_zero_iff.mpr hx
    simp [act, h₁]
  have energy (x : EuclideanSpace ℂ n) (hx : x ∈ W) :
      (⟪x, toEuclideanLin K x⟫_ℂ).re = E * ‖x‖ ^ 2 := by
    rw [low x hx, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change ((E : ℂ) * (‖x‖ : ℂ) ^ 2).re = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have flat : IsGappedVacua K v E 0 Δ := by
    refine ⟨herm, h.orthonormal, ?_, fun x hx ↦ (energy x hx).ge, ?_, ?_⟩
    · intro j
      have hj : v j ∈ W := Submodule.subset_span (Set.mem_range_self j)
      rw [low _ hj]
      exact (W).smul_mem _ hj
    · intro x hx
      rw [energy x hx, add_zero]
    · intro x hx
      rw [high x hx]
      exact h.gap _ hx
  have hΔ := hδ.trans_lt hsep
  refine ⟨K, herm, flat.isGapped_of_zero hΔ, flat.groundSpace_eq_span_of_zero hΔ, ?_, high⟩
  rw [← l2_opNorm_toEuclideanCLM]
  change ‖T (K - H)‖ ≤ δ
  rw [map_sub, hK, sub_right_comm, sub_self, zero_sub, norm_neg]
  refine ContinuousLinearMap.opNorm_le_bound _ hδ fun x ↦ ?_
  change ‖P (toEuclideanLin H (P x) - (E : ℂ) • P x)‖ ≤ δ * ‖x‖
  exact ((W).norm_starProjection_apply_le _).trans
    ((h.norm_sub_lowerEdge_le hδ hsep ((W).starProjection_apply_mem x)).trans
      (mul_le_mul_of_nonneg_left ((W).norm_starProjection_apply_le x) hδ))

end LGT.IsGappedVacua

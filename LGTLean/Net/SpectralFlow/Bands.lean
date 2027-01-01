/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Norm.MatrixToEuclidean
import LGTLean.Net.SpectralFlow.Step
import QICLean.Analysis.FunctionalCalculus.ModularExpectation

/-!
# Moving a low spectral subspace by an exact filter

Given a cluster of width at most `s` and a threshold `4s` for the rest, the filtered intertwiner
of bandwidth `s` carries the cluster into the next one for a change of norm at most `s`.
Only the receiving space needs a gap. In particular the first step can start from any ground
vector, with no choice of a basis at the initial point.

This belongs with the low-energy spectral theory in QICLean once the transport interface is stable.
-/

open Matrix SpectralFilter Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.IsGappedVacua

variable {n J : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
  {v : J → EuclideanSpace ℂ n} {e δ Δ : ℝ}

private theorem energy_eq (hH : H.IsHermitian) (x : EuclideanSpace ℂ n) :
    (⟪x, toEuclideanLin H x⟫_ℂ).re =
      ∑ i, hH.eigenvalues i * ‖⟪hH.eigenvectorBasis i, x⟫_ℂ‖ ^ 2 := by
  rw [← hH.eigenvectorBasis.sum_inner_mul_inner x (toEuclideanLin H x), Complex.re_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have hi : toEuclideanLin H (hH.eigenvectorBasis i) =
      (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i := by
    apply WithLp.ofLp_injective 2
    exact mulVec_eigenvectorBasis_complex hH i
  rw [inner_toEuclideanLin_comm hH, hi, inner_smul_left, Complex.conj_ofReal,
    ← inner_conj_symm x (hH.eigenvectorBasis i), mul_left_comm, Complex.conj_mul',
    Complex.re_ofReal_mul]
  norm_cast

/-- Construct the quadratic-form gap directly from a list of orthonormal low eigenvectors
and a lower bound on the other eigenvalues. -/
theorem of_eigenvectors [Finite J] (hH : H.IsHermitian) (hv : Orthonormal ℂ v)
    {E : J → ℝ} (hE : ∀ j, toEuclideanLin H (v j) = (E j : ℂ) • v j)
    (hlo : ∀ j, e ≤ E j) (hhi : ∀ j, E j ≤ e + δ)
    (hgap : ∀ y : EuclideanSpace ℂ n, y ∉ Submodule.span ℂ (Set.range v) → ∀ r : ℝ,
      toEuclideanLin H y = (r : ℂ) • y → e + Δ ≤ r) :
    IsGappedVacua H v e δ Δ := by
  let := Fintype.ofFinite J
  let W := Submodule.span ℂ (Set.range v)
  have h1 (c : J → ℂ) :
      (⟪∑ i, c i • v i, toEuclideanLin H (∑ i, c i • v i)⟫_ℂ).re =
        ∑ i, E i * ‖c i‖ ^ 2 := by
    rw [map_sum, inner_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hE, inner_smul_right, inner_smul_right, ← inner_conj_symm,
      hv.inner_right_fintype]
    have h : c i * ((E i : ℂ) * starRingEnd ℂ (c i)) =
        (E i : ℂ) * (starRingEnd ℂ (c i) * c i) := by ring
    rw [h, Complex.conj_mul', Complex.re_ofReal_mul]
    norm_cast
  refine ⟨hH, hv, fun j ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hE]
    exact W.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hy
    rw [norm_sq_sum_smul hv, h1, mul_sum]
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hlo i) (sq_nonneg _)
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hy
    rw [norm_sq_sum_smul hv, h1, mul_sum]
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hhi i) (sq_nonneg _)
  · rw [energy_eq hH, ← hH.eigenvectorBasis.sum_sq_norm_inner_right y, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases hi : hH.eigenvectorBasis i ∈ W
    · rw [(Submodule.mem_orthogonal _ _).1 hy _ hi]
      simp
    · refine mul_le_mul_of_nonneg_right (hgap _ hi _ ?_) (sq_nonneg _)
      apply WithLp.ofLp_injective 2
      exact mulVec_eigenvectorBasis_complex hH i

/-- A vector in the low subspace is a combination of eigenvectors with energies at most
`e + δ`, even if the given spanning vectors are not eigenvectors. -/
theorem le_span_low (h : IsGappedVacua H v e δ Δ) (hδ : δ < Δ) :
    Submodule.span ℂ (Set.range v) ≤ Submodule.span ℂ
      {x | ∃ r : ℝ, r ≤ e + δ ∧ toEuclideanLin H x = (r : ℂ) • x} := by
  intro x hx
  rw [← h.isHermitian.eigenvectorBasis.sum_repr x]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hi : h.isHermitian.eigenvectorBasis i ∈ Submodule.span ℂ (Set.range v)
  · have h1 := (h.eigenvector_cases hδ i).resolve_right fun h2 ↦ by
      have h3 : h.isHermitian.eigenvectorBasis i = 0 :=
        (Submodule.mem_bot ℂ).1
          ((Submodule.span ℂ (Set.range v)).inf_orthogonal_eq_bot ▸ ⟨hi, h2.1⟩)
      exact h.isHermitian.eigenvectorBasis.orthonormal.ne_zero i h3
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h1.2.2, ?_⟩)
    apply WithLp.ofLp_injective 2
    exact mulVec_eigenvectorBasis_complex h.isHermitian i
  · rw [h.isHermitian.eigenvectorBasis.repr_apply_apply, h.inner_eigenvector_eq_zero hδ hi hx,
      zero_smul]
    exact Submodule.zero_mem _

/-- A lowest energy and a normalized ground vector of an arbitrary finite Hamiltonian. -/
theorem exists_lowest [Nonempty n] (hH : H.IsHermitian) :
    ∃ e : ℝ, (∀ x, e * ‖x‖ ^ 2 ≤ (⟪x, toEuclideanLin H x⟫_ℂ).re) ∧
      ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧ toEuclideanLin H x = (e : ℂ) • x := by
  obtain ⟨i, -, hi⟩ := exists_min_image univ hH.eigenvalues univ_nonempty
  refine ⟨hH.eigenvalues i, fun x ↦ ?_, hH.eigenvectorBasis i, hH.eigenvectorBasis.orthonormal.1 i,
    ?_⟩
  · rw [energy_eq hH, ← hH.eigenvectorBasis.sum_sq_norm_inner_right x, mul_sum]
    exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hi j (mem_univ _)) (sq_nonneg _)
  · apply WithLp.ofLp_injective 2
    exact mulVec_eigenvectorBasis_complex hH i

/-- **Exact transport into a neighbouring band** by the filtered overlap. -/
theorem mapsTo_balancedIntertwiner [Nonempty J] {H' : Matrix n n ℂ} {p : ℕ} {s e' : ℝ}
    (hp : 1 ≤ p) (hs : 0 < s) (hH : H.IsHermitian) (h : IsGappedVacua H' v e' s (4 * s))
    (hlo : ∀ x, e * ‖x‖ ^ 2 ≤ (⟪x, toEuclideanLin H x⟫_ℂ).re) (hd : ‖H - H'‖ ≤ s)
    {W : Submodule ℂ (EuclideanSpace ℂ n)}
    (hW : W ≤ Submodule.span ℂ {x | ∃ r : ℝ, r ≤ e + s ∧ toEuclideanLin H x = (r : ℂ) • x}) :
    W ≤ (Submodule.span ℂ (Set.range v)).comap
      (toEuclideanLin (balancedIntertwiner p s H' H)) := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have h1 := hlo (v j)
  have h2 := h.energy_le (v j) (Submodule.subset_span ⟨j, rfl⟩)
  have h3 := (Complex.re_le_norm ⟪v j, toEuclideanLin (H - H') (v j)⟫_ℂ).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (Matrix.norm_toEuclideanLin_apply_le _ _) (norm_nonneg _)))
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re] at h3
  rw [h.orthonormal.1, one_pow, mul_one] at h1 h2
  rw [h.orthonormal.1, one_mul, mul_one] at h3
  refine hW.trans (Submodule.span_le.2 ?_)
  rintro x ⟨r, hr, hx⟩
  exact h.weightedPropagator_mem (by linarith) (integrable_balancedKernel hp hs)
    (fun _ ↦ integral_balancedKernel_mul_exp_eq_zero hp hs) hH hx (by linarith)

end LGT.IsGappedVacua

end

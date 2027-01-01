/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Window

/-!
# Selecting low eigenfunctions

A low window counted with multiplicity gives orthonormal eigenfunctions on configurations
and a bound on every other eigenvalue. Conversely the quadratic-form gap extracts the
window. No choice of a basis varying continuously with the couplings is needed.

This belongs with the low-energy spectral theory in QICLean once its interface settles.
-/

open Matrix SpectralFilter
open scoped InnerProductSpace

noncomputable section

namespace LGT

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} {d : ℕ}
  {e δ g s : ℝ} {ψ : Fin d → n → ℂ}

/-- Orthonormal low eigenfunctions and the spectral exclusion statement in configuration
coordinates. -/
def IsLowFamily (H : Matrix n n ℂ) (ψ : Fin d → n → ℂ) (e δ g : ℝ) : Prop :=
  (∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0) ∧
  (∃ E : Fin d → ℝ, ∀ i, H *ᵥ ψ i = (E i : ℂ) • ψ i ∧ |E i - e| ≤ δ) ∧
  ∀ f : n → ℂ, f ≠ 0 → ∀ μ : ℂ, H *ᵥ f = μ • f →
    ∃ r : ℝ, μ = r ∧ (f ∈ Submodule.span ℂ (Set.range ψ) ∨ e + g ≤ r)

omit [DecidableEq n] in
theorem IsLowFamily.orthonormal (h : IsLowFamily H ψ e δ g) :
    Orthonormal ℂ (fun i ↦ (WithLp.toLp 2 (ψ i) : EuclideanSpace ℂ n)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact h.1 i j

omit [DecidableEq n] in
theorem IsLowFamily.linearIndependent (h : IsLowFamily H ψ e δ g) : LinearIndependent ℂ ψ :=
  h.orthonormal.linearIndependent.map' (WithLp.linearEquiv 2 ℂ (n → ℂ)).toLinearMap
    (WithLp.linearEquiv 2 ℂ (n → ℂ)).ker

theorem IsLowFamily.vacua (h : IsLowFamily H ψ e δ g) (hH : H.IsHermitian) {Δ : ℝ}
    (hw : 2 * δ ≤ s) (hg : Δ ≤ g + δ) :
    IsGappedVacua H (fun i ↦ WithLp.toLp 2 (ψ i)) (e - δ) s Δ := by
  obtain ⟨ho, ⟨E, hE⟩, he⟩ := h
  refine IsGappedVacua.of_eigenfunctions hH ho hE (g := g) ?_ hw hg
  intro f hf r hr
  obtain ⟨r', he', h'⟩ := he f hf r hr
  rwa [Complex.ofReal_injective he']

theorem IsLowFamily.window (h : IsLowFamily H ψ e δ g) (hH : H.IsHermitian) (hδ : δ < g) :
    HasLowWindow hH d δ g := by
  simpa only [Fintype.card_fin] using (h.vacua hH le_rfl le_rfl).hasLowWindow hδ

private theorem eigenvalue_of_overlap (hH : H.IsHermitian) {x : EuclideanSpace ℂ n} {μ : ℂ}
    (hx : toEuclideanLin H x = μ • x) (i : n) (hi : ⟪hH.eigenvectorBasis i, x⟫_ℂ ≠ 0) :
    μ = hH.eigenvalues i := by
  have he : toEuclideanLin H (hH.eigenvectorBasis i) =
      (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i :=
    WithLp.ofLp_injective 2 (mulVec_eigenvectorBasis_complex hH i)
  have h := inner_toEuclideanLin_comm hH (hH.eigenvectorBasis i) x
  rw [hx, he, inner_smul_right, inner_smul_left, Complex.conj_ofReal] at h
  exact mul_right_cancel₀ hi h

set_option maxHeartbeats 450000 in
-- The spectral subspace and its orthonormal basis have different index types.
/-- **Recovery of a family with the original splitting and gap constants.** -/
theorem HasLowWindow.exists_family {hH : H.IsHermitian} (h : HasLowWindow hH d δ g) :
    ∃ (e : ℝ) (ψ : Fin d → n → ℂ), IsLowFamily H ψ e δ g := by
  classical
  obtain ⟨S, e, hS, hnear, hfar⟩ := h
  let σ := (Fintype.equivFinOfCardEq (show Fintype.card S = d by simpa using hS)).symm
  let b := hH.eigenvectorBasis
  let ψ (i) := (b (σ i)).ofLp
  refine ⟨e, ψ, fun i j ↦ ?_, ⟨fun i ↦ hH.eigenvalues (σ i), fun i ↦
    ⟨mulVec_eigenvectorBasis_complex hH _, hnear _ (σ i).property⟩⟩, ?_⟩
  · have h1 := b.orthonormal.comp (fun i ↦ (σ i : n)) (Subtype.val_injective.comp σ.injective)
    have h2 := orthonormal_iff_ite.1 h1 i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h2
    exact h2
  intro f hf μ hμ
  let x : EuclideanSpace ℂ n := WithLp.toLp 2 f
  have hx : toEuclideanLin H x = μ • x := WithLp.ofLp_injective 2 hμ
  obtain ⟨i, hi⟩ : ∃ i, ⟪b i, x⟫_ℂ ≠ 0 := by
    by_contra! h
    have he : x = 0 := by
      rw [← b.sum_repr x]
      simp [b.repr_apply_apply, h]
    exact hf ((WithLp.ofLp_eq_zero 2).2 he)
  have he := eigenvalue_of_overlap hH hx i hi
  refine ⟨_, he, or_iff_not_imp_right.2 fun hlt ↦ ?_⟩
  change x.ofLp ∈ _
  rw [IsGappedVacua.ofLp_mem_span_iff, ← b.sum_repr x]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hj : j ∈ S
  · obtain ⟨k, hk⟩ := σ.surjective ⟨j, hj⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, by simp [ψ, hk]⟩)
  · have h0 : ⟪b j, x⟫_ℂ = 0 := by
      by_contra hj'
      have h1 := eigenvalue_of_overlap hH hx j hj'
      exact hlt ((Complex.ofReal_injective (he.symm.trans h1)).symm ▸ hfar j hj)
    rw [b.repr_apply_apply, h0, zero_smul]
    exact zero_mem _

end LGT

end

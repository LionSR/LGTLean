/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandSeparation

/-!
# Variational thresholds in a subspace of the physical space

Given an eigenbasis of the first band, a member of the basis minimizes
the energy in a prescribed subspace if it belongs to that subspace and
all lower band states are orthogonal to the subspace. This test remains
valid at degeneracies and for subspaces which need not contain the vacuum.
-/

open Matrix
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.PatternGap

variable {X I J : Type*} [Fintype I] [Finite J] {m : ℕ} {F : Submodule ℂ ℓ²(X, ℂ)}
    {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ψ : Fin (m + 1) → ℓ²(X, ℂ)}
    {E : Fin (m + 1) → ℝ} {Φ : I → ℓ²(X, ℂ)} {t : Matrix I I ℂ} {γ : ℝ}
    {V : J → ℓ²(X, ℂ)} {τ : J → ℝ}

/-- One can test orthogonality using any one orthonormal eigenbasis of
the band, including when a symmetry acts nontrivially in a degenerate
eigenspace. -/
theorem IsIsolatedBand.le_inner_of_frame (h : IsIsolatedBand F d T Ψ E Φ t γ)
    (hT : IsSelfAdjoint T) (hV : Orthonormal ℂ V)
    (hspan : Submodule.span ℂ (Set.range V) = Submodule.span ℂ (Set.range Φ))
    (hτ : ∀ i x, (d x : ℂ) * V i x + T (V i) x = τ i * V i x)
    {b : ℝ} {w y : ℓ²(X, ℂ)} (hw : w ∈ F) (hw₀ : ⟪Ψ 0, w⟫_ℂ = 0)
    (hy : ∀ x, y x = (d x : ℂ) * w x + T w x)
    (hsmall : ∀ i, τ i < b → ⟪V i, w⟫_ℂ = 0) :
    min γ b * ‖w‖ ^ 2 ≤ (⟪w, y⟫_ℂ).re := by
  let := Fintype.ofFinite J
  refine h.le_inner_of_band hT hw hw₀ hy fun v hv e he hv' ↦ ?_
  rw [← hspan] at hv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hv
  rw [sum_inner]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [inner_smul_left]
  by_cases hi : τ i = e
  · rw [hsmall i (hi ▸ he), mul_zero]
  · have ho := inner_eq_zero_of_energy_ne hT hi (hτ i) hv'
    rw [hV.inner_right_fintype] at ho
    rw [ho, map_zero, zero_mul]

/-- **Variational principle for a subspace.** In addition to the minimum,
record that the chosen band eigenvector is physical, orthogonal to the
vacuum and strictly above it. -/
theorem IsIsolatedBand.isLeast_subspace (h : IsIsolatedBand F d T Ψ E Φ t γ)
    (hT : IsSelfAdjoint T) (hV : Orthonormal ℂ V)
    (hspan : Submodule.span ℂ (Set.range V) = Submodule.span ℂ (Set.range Φ))
    (hτ : ∀ i x, (d x : ℂ) * V i x + T (V i) x = τ i * V i x)
    (hwin : ∀ k, k ≠ 0 → E 0 < E k ∧ E k ≤ γ)
    {G : Submodule ℂ ℓ²(X, ℂ)} (i : J) (hi : V i ∈ G)
    (hlow : ∀ j, τ j < τ i → ∀ w ∈ G, ⟪V j, w⟫_ℂ = 0) :
    V i ∈ F ∧ ⟪Ψ 0, V i⟫_ℂ = 0 ∧ E 0 < τ i ∧
      IsLeast (IsIsolatedBand.excitationEnergies (F ⊓ G) d T (Ψ 0) (E 0)) (τ i - E 0) := by
  have hm : V i ∈ Submodule.span ℂ (Set.range fun k : Fin m ↦ Ψ k.succ) := by
    rw [← h.span_eq, ← hspan]
    exact Submodule.subset_span (Set.mem_range_self i)
  have hF : V i ∈ F := Submodule.span_le.2
    (by rintro _ ⟨k, rfl⟩; exact h.mem k.succ) hm
  obtain ⟨k, hk⟩ := energy_mem_range_of_mem_span hT (hV.ne_zero i) (hτ i)
    (fun j : Fin m ↦ h.eigen j.succ) hm
  have hwi := hwin k.succ (Fin.succ_ne_zero k)
  change E k.succ = τ i at hk
  rw [hk] at hwi
  have ho := inner_eq_zero_of_energy_ne hT hwi.1.ne (h.eigen 0) (hτ i)
  refine ⟨hF, ho, hwi.1, ⟨V i, ⟨hF, hi⟩, hV.norm_eq_one i, ho, (τ i : ℂ) • V i,
    fun x ↦ (hτ i x).symm, ?_⟩, ?_⟩
  · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hV.norm_eq_one]
    simp
  · rintro _ ⟨w, hw, hn, hw₀, y, hy, rfl⟩
    have hc := h.le_inner_of_frame hT hV hspan hτ hw.1 hw₀ hy
      fun j hj ↦ hlow j hj w hw.2
    rw [min_eq_right hwi.2, hn, one_pow, mul_one] at hc
    exact sub_le_sub hc le_rfl

/-- A minimum in a fixed symmetry sector is the minimum over the
corresponding labels in a simultaneous eigenbasis of the first band. -/
theorem IsIsolatedBand.isLeast_eigenspace (h : IsIsolatedBand F d T Ψ E Φ t γ)
    (hT : IsSelfAdjoint T) (hV : Orthonormal ℂ V)
    (hspan : Submodule.span ℂ (Set.range V) = Submodule.span ℂ (Set.range Φ))
    (hτ : ∀ i x, (d x : ℂ) * V i x + T (V i) x = τ i * V i x)
    (hwin : ∀ k, k ≠ 0 → E 0 < E k ∧ E k ≤ γ)
    {U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hU : ∀ v w, ⟪U v, U w⟫_ℂ = ⟪v, w⟫_ℂ)
    {s : J → ℂ} (hUV : ∀ i, U (V i) = s i • V i)
    (i : J) (hle : ∀ j, s j = s i → τ i ≤ τ j) :
    V i ∈ F ∧ ⟪Ψ 0, V i⟫_ℂ = 0 ∧ E 0 < τ i ∧
      IsLeast (IsIsolatedBand.excitationEnergies
        (F ⊓ Module.End.eigenspace U.toLinearMap (s i)) d T (Ψ 0) (E 0)) (τ i - E 0) := by
  refine h.isLeast_subspace hT hV hspan hτ hwin i
    (Module.End.mem_eigenspace_iff.2 (hUV i)) fun j hj w hw ↦ ?_
  have hw' : U w = s i • w := Module.End.mem_eigenspace_iff.1 hw
  have hn : starRingEnd ℂ (s j) * s j = 1 := by
    have he := hU (V j) (V j)
    rw [hUV, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
      hV.norm_eq_one] at he
    simpa using he
  have he := hU (V j) w
  rw [hUV, hw', inner_smul_left, inner_smul_right, ← mul_assoc] at he
  have he' : (starRingEnd ℂ (s j) * s i - 1) * ⟪V j, w⟫_ℂ = 0 := by
    rw [sub_mul, he, one_mul, sub_self]
  refine (mul_eq_zero.mp he').resolve_left fun hz ↦ hj.not_ge (hle j ?_)
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hn) (hn.trans (sub_eq_zero.mp hz).symm)

end LGT.PatternGap

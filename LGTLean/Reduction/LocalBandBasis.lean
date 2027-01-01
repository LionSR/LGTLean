/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CovariantBasis
import LGTLean.Reduction.BandDetection
import LGTLean.Reduction.BandLimit

/-!
# A local basis of an entire spectral band

The hypotheses concern finite volumes. They allow the dimension of the excited band
to tend to infinity. The conclusion includes the orthogonal projection of each local
excitation, its energy, and completeness with quantitative Riesz bounds. In particular
the orthonormalization can be made covariantly for *all* symmetries of the family.
-/

open Filter ManyBody Topology
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

variable {Λ K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {A' : K →ₗ.[ℂ] K} {M B : Submodule ℂ K} {s g y : Λ → K} {δ γ c C : ℝ}

/-- **A Riesz basis of an isolated band.** The vectors `s k` are the local excitations,
`g k` their projections and `y k` the result of applying the shifted Hamiltonian. -/
structure IsLocalBandBasis (A' : K →ₗ.[ℂ] K) (M B : Submodule ℂ K) (s g y : Λ → K)
    (δ γ c C : ℝ) : Prop where
  isolated : IsIsolatedSubspace A' M B δ γ
  mem : ∀ k, g k ∈ B
  orthogonal : ∀ k, s k - g k ∈ Bᗮ
  graph : ∀ k, (g k, y k) ∈ A'.graph
  energy_mem : ∀ k, y k ∈ B
  total : (Submodule.span ℂ (Set.range g)).topologicalClosure = B
  lower_pos : 0 < c
  upper_nonneg : 0 ≤ C
  bounds : ∀ (t : Finset Λ) (a : Λ → ℂ),
    c * ∑ k ∈ t, ‖a k‖ ^ 2 ≤ ‖∑ k ∈ t, a k • g k‖ ^ 2 ∧
      ‖∑ k ∈ t, a k • g k‖ ^ 2 ≤ C * ∑ k ∈ t, ‖a k‖ ^ 2

namespace IsLocalBandBasis

variable (h : IsLocalBandBasis A' M B s g y δ γ c C)

include h

private theorem subtype_bounds (t : Finset Λ) (a : Λ → ℂ) :
    c * ∑ k ∈ t, ‖a k‖ ^ 2 ≤ ‖∑ k ∈ t, a k • (⟨g k, h.mem k⟩ : B)‖ ^ 2 ∧
      ‖∑ k ∈ t, a k • (⟨g k, h.mem k⟩ : B)‖ ^ 2 ≤ C * ∑ k ∈ t, ‖a k‖ ^ 2 := by
  rw [← Submodule.norm_coe, Submodule.coe_sum]
  simpa only [Submodule.coe_smul] using h.bounds t a

variable [CompleteSpace K]

/-- The coefficient space of the band is all of `ℓ²(Λ, ℂ)`. -/
theorem exists_synthesis :
    ∃ S : ℓ²(Λ, ℂ) ≃L[ℂ] B, ∀ a, HasSum (fun k ↦ a k • g k) (S a : K) := by
  have : CompleteSpace B := h.isolated.closed.completeSpace_coe
  obtain ⟨S, hS⟩ := exists_synthesis_equiv h.lower_pos h.upper_nonneg h.subtype_bounds
    (dense_span_subtype h.mem h.total)
  exact ⟨S, fun a ↦ (hS a).mapL B.subtypeL⟩

/-- Orthonormalization preserves the action of every symmetry permuting the projections. -/
theorem exists_basis :
    ∃ b : HilbertBasis Λ ℂ B, ∀ (V : K ≃ₗᵢ[ℂ] K) (σ : Equiv.Perm Λ),
      (∀ j, V (g j) = g (σ j)) → ∀ j, V (b j) = b (σ j) := by
  have : CompleteSpace B := h.isolated.closed.completeSpace_coe
  obtain ⟨b, hb⟩ := exists_covariant_hilbertBasis h.lower_pos h.upper_nonneg h.subtype_bounds
    (dense_span_subtype h.mem h.total)
  refine ⟨b, fun V σ hV j ↦ ?_⟩
  obtain ⟨W, hW⟩ := exists_restrict_of_permutation h.total V σ hV
  rw [← hW, hb W σ (fun k ↦ Subtype.ext ((hW _).trans (hV k)))]

end IsLocalBandBasis

variable {I : Type*} {l : Filter I} [l.NeBot] {H : I → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)] [CompleteSpace K]
  {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜]
  {v : ∀ i, 𝒜 →ₗ[ℂ] H i} {u : 𝒜 →ₗ[ℂ] K} {A : ∀ i, H i →ₗ.[ℂ] H i}
  {F : ∀ i, Submodule ℂ (H i)} {m : I → ℕ}
  {Ψ : ∀ i, Fin (m i + 1) → H i} {lam : ∀ i, Fin (m i + 1) → ℝ}
  {J : I → Type*} [∀ i, Fintype (J i)] {label : ∀ i, J i → Λ} {pos : ∀ i, Λ → J i}
  {raw f p z : ∀ i, J i → H i} {P : I → ℕ}

/-- **The projected probes are a Riesz basis of the isolated band in infinite volume.**
The finite projected vectors `p` and their energies `z` converge. For completeness it is
enough to control the overlaps of any probes `f` that have the same band projections.
In the application they are `raw` with their vacuum components subtracted. -/
theorem IsBandApproximation.exists_localBandBasis
    (h : IsBandApproximation l v u A A' F M Ψ lam δ γ) (hP : Tendsto P l atTop)
    (hpos : ∀ i j, pos i (label i j) = j) (hlabel : ∀ k, ∀ᶠ i in l, label i (pos i k) = k)
    (hs : ∀ k, s k ∈ M)
    (ht : ∀ k, TendstoLocally l v u (fun i ↦ raw i (pos i k)) (s k))
    (hsplit : ∀ i j, p i j ∈ bandSpan (Ψ i) ∧ z i j ∈ bandSpan (Ψ i) ∧
      raw i j - p i j ∈ F i ⊓ (bandSpan (Ψ i))ᗮ ∧ (p i j, z i j) ∈ (A i).graph)
    (hΦ : ∀ i, ∃ Φ : J i → H i, Orthonormal ℂ Φ ∧ Submodule.span ℂ (Set.range Φ) = bandSpan (Ψ i))
    (hc : 0 < c) (hC : 0 ≤ C)
    (hb : ∀ i (a : J i → ℂ), c * ∑ j, ‖a j‖ ^ 2 ≤ ‖∑ j, a j • p i j‖ ^ 2 ∧
      ‖∑ j, a j • p i j‖ ^ 2 ≤ C * ∑ j, ‖a j‖ ^ 2)
    (hf : ∀ i j, raw i j - f i j ∈ (bandSpan (Ψ i))ᗮ)
    (hB : ∃ D : ℝ, 0 ≤ D ∧ ∀ i (w : H i), ∑ j, ‖⟪f i j, w⟫_ℂ‖ ^ 2 ≤ D * ‖w‖ ^ 2)
    (hloc : ∀ X, ∃ b : Λ → ℝ, Summable b ∧ (∀ k, 0 ≤ b k) ∧
      ∀ᶠ i in l, ∀ j, ‖⟪f i j, v i X⟫_ℂ‖ ^ 2 ≤ b (label i j)) :
    ∃ g y : Λ → K, IsLocalBandBasis A' M (localLimitSpace l v u M (fun i ↦ bandSpan (Ψ i)))
      s g y δ γ c C ∧ (∀ k, TendstoLocally l v u (fun i ↦ p i (pos i k)) (g k)) ∧
      ∀ k, TendstoLocally l v u (fun i ↦ z i (pos i k)) (y k) := by
  have hproj : ∀ i, ∀ w ∈ bandSpan (Ψ i), ∀ j, ⟪p i j, w⟫_ℂ = ⟪f i j, w⟫_ℂ := by
    intro i w hw j
    have ha := (Submodule.mem_orthogonal' _ _).1 (hsplit i j).2.2.1.2 _ hw
    have hb := (Submodule.mem_orthogonal' _ _).1 (hf i j) _ hw
    rw [inner_sub_left, sub_eq_zero] at ha hb
    exact ha.symm.trans hb
  have hdet : ∀ i, ∀ w ∈ bandSpan (Ψ i), c * ‖w‖ ^ 2 ≤ ∑ j, ‖⟪f i j, w⟫_ℂ‖ ^ 2 := by
    intro i w hw
    obtain ⟨Φ, hΦ, he⟩ := hΦ i
    exact LocalFrame.le_sum_sq hΦ hc (fun a ↦ (hb i a).1)
      (fun j ↦ by rw [he]; exact (hsplit i j).1) (by rwa [he]) (hproj i w hw)
  have he := fun k ↦ h.projection (hs k) (ht k)
    (fun i ↦ (hsplit i (pos i k)).1) (fun i ↦ (hsplit i (pos i k)).2.1)
    (fun i ↦ (hsplit i (pos i k)).2.2.1) (fun i ↦ (hsplit i (pos i k)).2.2.2)
  choose g hg y hy hp hz hgy ho using he
  obtain ⟨D, hD, hB⟩ := hB
  have hi := h.isIsolatedSubspace hP
  have hd := topologicalClosure_span_eq_localLimitSpace h.norms hi.closed hpos hc hD hB
    hloc hdet hproj hg hp
  exact ⟨g, y, ⟨hi, hg, ho, hgy, hy, hd, hc, hC,
    norm_sum_sq_mem_of_tendstoLocally h.norms hpos hlabel hp hb⟩, hp, hz⟩

end LGT

end

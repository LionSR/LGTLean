/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CovariantBasis
import LGTLean.Reduction.BandDetection
import LGTLean.Reduction.BandLimit

/-!
# A Riesz basis of a spectral subspace from local vectors

Let `A'` be an operator on `K`, possibly unbounded, and `B` a subspace of the sector `M` with
`‖A' x‖ ≤ δ ‖x‖` on `B` and `‖A' x‖ ≥ γ ‖x‖` on its orthogonal complement in `M`
(`IsIsolatedSubspace`, `LGTLean/Reduction/BandLimit.lean`). `IsLocalBandBasis` says that the
orthogonal projections `g k` of given vectors `s k`, `k ∈ Λ`, onto `B` form a Riesz basis of `B`
with the constants `0 < c ≤ C`, and `y k = A' g k`. Orthonormalizing it by the inverse square root
of the Gram matrix gives an orthonormal basis on which every unitary that permutes the `g k` acts by
the same permutation.

The main theorem obtains such a basis in infinite volume from bands in finite volumes whose
dimensions may tend to infinity (`IsBandApproximation`): the projected vectors in finite volume
satisfy the Riesz bounds uniformly, and the scalar products with local vectors are dominated by a
summable function of the index, which gives completeness in the limit.

## Main definitions

* `LGT.IsLocalBandBasis`.

## Main results

* `LGT.IsBandApproximation.exists_localBandBasis`: the basis in infinite volume.
* `LGT.IsLocalBandBasis.exists_synthesis`, `LGT.IsLocalBandBasis.exists_basis`.
-/

open Filter ManyBody Topology
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

variable {Λ K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {A' : K →ₗ.[ℂ] K} {M B : Submodule ℂ K} {s g y : Λ → K} {δ γ c C : ℝ}

/-- **A Riesz basis of an isolated spectral subspace `B`.** The vectors `g k` are the orthogonal
projections of the vectors `s k` onto `B`, `y k` is the image of `g k` under `A'`, and the `g k` are
a Riesz basis of `B` with the constants `c` and `C`. -/
structure IsLocalBandBasis (A' : K →ₗ.[ℂ] K) (M B : Submodule ℂ K) (s g y : Λ → K)
    (δ γ c C : ℝ) : Prop where
  /-- The subspace is isolated: `‖A' x‖ ≤ δ ‖x‖` on `B`, and `‖A' x‖ ≥ γ ‖x‖` on its complement in
  `M`. -/
  isolated : IsIsolatedSubspace A' M B δ γ
  /-- The vectors `g k` lie in `B`. -/
  mem : ∀ k, g k ∈ B
  /-- `g k` is the orthogonal projection of `s k` onto `B`. -/
  orthogonal : ∀ k, s k - g k ∈ Bᗮ
  /-- `g k` is in the domain of `A'` and `A' (g k) = y k`. -/
  graph : ∀ k, (g k, y k) ∈ A'.graph
  /-- The images lie in `B`. -/
  energy_mem : ∀ k, y k ∈ B
  /-- The span of the vectors `g k` is dense in `B`. -/
  total : (Submodule.span ℂ (Set.range g)).topologicalClosure = B
  /-- The lower constant is positive. -/
  lower_pos : 0 < c
  /-- The upper constant is nonnegative. -/
  upper_nonneg : 0 ≤ C
  /-- The Riesz bounds for finite linear combinations. -/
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

/-- The map `a ↦ ∑_k a_k g k` is an isomorphism of `ℓ²(Λ)` onto `B`. -/
theorem exists_synthesis :
    ∃ S : ℓ²(Λ, ℂ) ≃L[ℂ] B, ∀ a, HasSum (fun k ↦ a k • g k) (S a : K) := by
  have : CompleteSpace B := h.isolated.closed.completeSpace_coe
  obtain ⟨S, hS⟩ := exists_synthesis_equiv h.lower_pos h.upper_nonneg h.subtype_bounds
    (dense_span_subtype h.mem h.total)
  exact ⟨S, fun a ↦ (hS a).mapL B.subtypeL⟩

/-- There is an orthonormal basis `b` of `B` such that every unitary `V` of `K` that permutes the
vectors `g` by `σ` also permutes the vectors `b` by `σ`. -/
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

/-- **The projections of local vectors are a Riesz basis of the band in infinite volume.** Let the
band of each finite volume contain the projections `p i j` of the vectors `raw i j`, with uniform
Riesz bounds `c`, `C`, and let `raw i` converge locally to `s`. For completeness let `f i j` be
vectors with the same projections onto the band as `raw i j`, with a uniform upper bound of
`∑_j |⟪f i j, w⟫|²`, whose scalar products with each local vector are dominated by a summable
function of the index. Then the projections of the vectors `s k` are a Riesz basis of the limit of
the bands with the same constants, and `p i` and their images converge locally to them and to their
images. -/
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

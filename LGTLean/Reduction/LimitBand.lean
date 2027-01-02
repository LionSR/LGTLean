/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.VacuumLimitFullSpectrum
import LGTLean.Reduction.BandTransfer
import LGTLean.Reduction.FlowBandLimit
import LGTLean.Reduction.FrameCompletion

/-!
# The spectral subspace of an isolated band in a limit

Let the unitary groups `N_i(t)` of finite systems have bands `B_i` within `δ` of an energy `λ`, and
no other spectrum on subspaces `F_i` except `0` and `[γ, ∞)` (`LGT.IsMovedBand`). Let all scalar
products `⟨v_i X, N_i(t) v_i Y⟩` of vectors `v_i X` of `F_i` converge to `⟨u X, V(t) u Y⟩`, where
the vectors `u X` are dense.

* `LGT.IsBandSubspace`: a closed subspace `M` that `V(t)` and its symmetries preserve, such that the
  generator has its spectrum in `[λ - δ, λ + δ]` on `M` and in `{0} ∪ [γ, ∞)` on the orthogonal
  complement.
* `LGT.exists_isBandSubspace`: **the limit has such a subspace**, and the scalar products of the
  parts of the `v_i X` in the `B_i`, at all times, converge to those of the parts of the `u X` in
  `M`.
* `LGT.eq_closure_span_of_tendsto`: **the parts in `M` of a family of vectors span `M`**, if the
  parts in the `B_i` of all `v_i X` are combinations of finitely many of those of the family, with
  an error that is small uniformly in `i`.
-/

open Filter ManyBody Topology
open scoped ComplexOrder InnerProductSpace lp

noncomputable section

namespace LGT

section Subspace

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **The spectral subspace of an isolated band.** -/
structure IsBandSubspace (V : UnitaryFlow K) (M : Submodule ℂ K) (lam δ γ : ℝ) : Prop where
  /-- The subspace is closed. -/
  isClosed : IsClosed (M : Set K)
  /-- The group preserves it. -/
  preserves : V.Preserves M
  /-- Every bounded operator that commutes with the group preserves it. -/
  symmetry : ∀ T : K →L[ℂ] K, (∀ t x, T (V t x) = V t (T x)) → ∀ x ∈ M, T x ∈ M
  /-- The spectrum on the subspace. -/
  spectrum : ∀ μ : ℝ, (μ : ℂ) ∈ spectrumSet (V.restrict preserves).generator → |μ - lam| ≤ δ
  /-- The spectrum on the orthogonal complement. -/
  spectrum_orthogonal : ∀ μ : ℝ,
    (μ : ℂ) ∈ spectrumSet (V.restrict preserves.orthogonal).generator → μ = 0 ∨ γ ≤ μ

omit [CompleteSpace K] in
/-- **A unitary operator that commutes with the group commutes with the projection on the band.** -/
theorem IsBandSubspace.starProjection_comm {V : UnitaryFlow K} {M : Submodule ℂ K}
    [M.HasOrthogonalProjection] {lam δ γ : ℝ} (h : IsBandSubspace V M lam δ γ) (U : K ≃ₗᵢ[ℂ] K)
    (hU : ∀ t x, U (V t x) = V t (U x)) (x : K) :
    U (M.starProjection x) = M.starProjection (U x) := by
  have h1 : ∀ x ∈ M, U x ∈ M := h.symmetry (U : K →L[ℂ] K) hU
  have h2 : ∀ x ∈ M, U.symm x ∈ M := h.symmetry (U.symm : K →L[ℂ] K) fun t x ↦ by
    change U.symm (V t x) = V t (U.symm x)
    rw [LinearIsometryEquiv.symm_apply_eq, hU, LinearIsometryEquiv.apply_symm_apply]
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h1 _ (M.starProjection_apply_mem x)) fun w hw ↦ ?_).symm
  rw [← map_sub, ← U.apply_symm_apply w, LinearIsometryEquiv.inner_map_map]
  exact M.starProjection_inner_eq_zero x _ (h2 w hw)

omit [CompleteSpace K] in
/-- A larger interval. -/
theorem IsBandSubspace.mono {V : UnitaryFlow K} {M : Submodule ℂ K} {lam δ δ' γ : ℝ}
    (h : IsBandSubspace V M lam δ γ) (hδ : δ ≤ δ') : IsBandSubspace V M lam δ' γ where
  isClosed := h.isClosed
  preserves := h.preserves
  symmetry := h.symmetry
  spectrum μ hμ := (h.spectrum μ hμ).trans hδ
  spectrum_orthogonal := h.spectrum_orthogonal

/-- A distance to the spectrum on a closed subspace. -/
theorem notMem_spectrumSet_restrict_of_le {V : UnitaryFlow K} {M : Submodule ℂ K}
    (hM : IsClosed (M : Set K)) (hV : V.Preserves M) {μ s : ℝ} (hs : 0 < s)
    (h : ∀ x y, (x, y) ∈ V.generator.graph → x ∈ M → y ∈ M → s * ‖x‖ ≤ ‖y - (μ : ℂ) • x‖) :
    (μ : ℂ) ∉ spectrumSet (V.restrict hV).generator := by
  have : CompleteSpace M := hM.completeSpace_coe
  have h1 : ∀ x y : M, (x, y) ∈ (V.restrict hV).generator.graph →
      s * ‖x‖ ≤ ‖y - (μ : ℂ) • x‖ := fun x y hxy ↦
    h x y ((UnitaryFlow.mem_generator_graph_restrict hV).1 hxy) x.property y.property
  exact notMem_spectrumSet_of_le (V.restrict hV).isSelfAdjoint_generator hs h1
    (by rwa [Complex.conj_ofReal])

end Subspace

/-- **The flows of a sequence of vacua converge** on the vectors of observables. -/
theorem flowConverges_of_isVacuumLimit {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {I : Type*} {l : Filter I} {π : A →⋆ₐ[ℂ] (E →L[ℂ] E)} {ω : A →ₚ[ℂ] ℂ}
    {τ : ℝ → A →⋆ₐ[ℂ] A} {Ω : I → E} {N : I → UnitaryFlow E} (h : IsVacuumLimit l π ω τ Ω N)
    (hω : IsStateFlow ω fun t ↦ (τ t).toAlgHom.toLinearMap) (S : Set A) :
    FlowConverges l (fun i (X : S) ↦ π X (Ω i)) (fun X : S ↦ gnsVector ω (X : A)) N
      hω.unitaryFlow := fun X Y t ↦ by
  rw [IsStateFlow.unitaryFlow_gnsVector, inner_gnsVector]
  exact h.tendsto_inner t Y X

variable {I 𝒜 X K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {l : Filter I} [l.NeBot] [l.IsCountablyGenerated] {v : I → 𝒜 → ℓ²(X, ℂ)} {u : 𝒜 → K}
  {N : I → UnitaryFlow ℓ²(X, ℂ)} {V : UnitaryFlow K} (h : FlowConverges l v u N V)
  (hu : DenseRange u) {F B : I → Submodule ℂ ℓ²(X, ℂ)} [∀ i, FiniteDimensional ℂ (B i)]
  {lam δ γ : ℝ}
  (hB : ∀ᶠ i in l, (N i).Preserves (F i) ∧ IsClosed (F i : Set ℓ²(X, ℂ)) ∧
    IsMovedBand (N i) (F i) (B i) lam δ γ)
  (hv : ∀ X, ∀ᶠ i in l, v i X ∈ F i)
include h hu hB hv

/-- **The spectral subspace of the band in the limit.** -/
theorem exists_isBandSubspace (hδ : 0 ≤ δ) (hδ4 : 4 * δ ≤ min lam (γ - lam))
    (hlam : 0 < min lam (γ - lam)) :
    ∃ (M : Submodule ℂ K) (_ : M.HasOrthogonalProjection), IsBandSubspace V M lam δ γ ∧
      ∀ t X Y, Tendsto (fun i ↦ ⟪(B i).starProjection (v i X),
        N i t ((B i).starProjection (v i Y))⟫_ℂ) l
          (𝓝 ⟪M.starProjection (u X), V t (M.starProjection (u Y))⟫_ℂ) := by
  set g := min lam (γ - lam) with hg
  have hglam : g ≤ lam := min_le_left _ _
  have hgγ : g ≤ γ - lam := min_le_right _ _
  have hρ : 0 < g / 2 := by positivity
  have hW' : ∀ᶠ i in l, (N i).Preserves (F i ⊓ (B i)ᗮ) ∧
      IsClosed ((F i ⊓ (B i)ᗮ : Submodule ℂ ℓ²(X, ℂ)) : Set ℓ²(X, ℂ)) := by
    filter_upwards [hB] with i ⟨h1, h2, h3⟩
    exact ⟨fun t x hx ↦ ⟨h1 t x hx.1, h3.preserves.orthogonal t x hx.2⟩,
      h2.inter (B i).isClosed_orthogonal⟩
  have hc : ∀ i, IsClosed (B i : Set ℓ²(X, ℂ)) := fun i ↦ (B i).isClosed_of_finiteDimensional
  have hW := (hB.and hW').mono fun i ⟨⟨_, _, h3⟩, h4, h5⟩ ↦
    flowBump_bounds (N i) lam hρ hδ (by linarith) (by linarith : 2 * (g / 2) ≤ g) h3.preserves
      (hc i) h4 h5 h3.apply fun x y hxy hx ↦ h3.rest hlam.le (hglam.trans (le_abs_self lam))
        (by linarith) hxy hx.1 hx.2
  have hv' : ∀ X, ∀ᶠ i in l, v i X - (B i).starProjection (v i X) ∈ F i ⊓ (B i)ᗮ := fun X ↦ by
    filter_upwards [hB, hv X] with i ⟨_, _, h3⟩ h4
    exact ⟨(F i).sub_mem h4 (h3.le ((B i).starProjection_apply_mem _)),
      (B i).sub_starProjection_mem_orthogonal _⟩
  obtain ⟨P, h1, h2, h3, h4, h5⟩ := h.exists_projection hu hρ hW hv'
  set M : Submodule ℂ K := LinearMap.ker ((P - 1 : K →L[ℂ] K) : K →ₗ[ℂ] K) with hMdef
  have hM : ∀ {x}, x ∈ M ↔ P x = x := sub_eq_zero
  have hMc : IsClosed (M : Set K) := (P - 1).isClosed_ker
  have hMV : V.Preserves M := fun t x hx ↦ hM.2 (by
    change P ((V t).toContinuousLinearMap x) = _
    rw [h3 _ fun s y ↦ by
      change V t (V s y) = V s (V t y)
      rw [← UnitaryFlow.map_add, ← UnitaryFlow.map_add, add_comm], hM.1 hx]
    rfl)
  have : CompleteSpace M := hMc.completeSpace_coe
  have hMo : ∀ {x}, x ∈ Mᗮ ↔ P x = 0 := fun {x} ↦ by
    rw [Submodule.mem_orthogonal]
    constructor
    · intro hx
      have h6 := hx (P x) (hM.2 (h2 x))
      refine inner_self_eq_zero (𝕜 := ℂ).1 ?_
      rw [h1, h2, ← h1]
      exact h6
    · intro hx y hy
      rw [← hM.1 hy, h1, hx, inner_zero_right]
  have hP : ∀ x, M.starProjection x = P x := fun x ↦
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hM.2 (h2 x)) fun w hw ↦ by
      rw [inner_sub_left, h1, hM.1 hw, sub_self]
  refine ⟨M, inferInstance, ⟨hMc, hMV, fun T hT x hx ↦ hM.2 (by rw [h3 T hT, hM.1 hx]),
    fun μ hμ ↦ ?_, fun μ hμ ↦ ?_⟩, fun t X Y ↦ ?_⟩
  · by_contra hcon
    rw [not_le] at hcon
    refine notMem_spectrumSet_restrict_of_le hMc hMV (sub_pos.2 hcon) (fun x y hxy hx hy ↦ ?_) hμ
    refine h.mul_norm_le h4 (G := B) (sub_pos.2 hcon).le (hB.mono fun i ⟨_, _, h6⟩ ↦
      ⟨h6.preserves, hc i, fun p w hpw hp ↦ ?_⟩)
      (fun X ↦ .of_forall fun i ↦ (B i).starProjection_apply_mem _) (M := M) (fun x hx ↦ ?_) hxy hx
        hy
    · obtain ⟨w', -, hw', hn⟩ := h6.apply p hp
      obtain rfl : w = w' := LinearPMap.mem_graph_snd_inj' _ hpw hw' rfl
      have h7 : ((μ - lam : ℝ) : ℂ) • p = (w - (lam : ℂ) • p) - (w - (μ : ℂ) • p) := by
        push_cast
        module
      have h8 := norm_sub_le (w - (lam : ℂ) • p) (w - (μ : ℂ) • p)
      rw [← h7, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h8
      linarith
    · rw [← hM.1 hx]
      refine map_mem_closure P.continuous (hu x) ?_
      rintro _ ⟨X, rfl⟩
      exact ⟨X, rfl⟩
  · by_contra hcon
    simp only [not_or, not_le] at hcon
    have hs : 0 < min |μ| (γ - μ) := lt_min (abs_pos.2 hcon.1) (sub_pos.2 hcon.2)
    refine notMem_spectrumSet_restrict_of_le M.isClosed_orthogonal hMV.orthogonal hs
      (fun x y hxy hx hy ↦ ?_) hμ
    refine h.mul_norm_le h5 (G := fun i ↦ F i ⊓ (B i)ᗮ) hs.le ((hB.and hW').mono
      fun i ⟨⟨_, _, h6⟩, h7, h8⟩ ↦ ⟨h7, h8, fun p w hpw hp ↦ h6.rest hs.le (min_le_left _ _)
        (by linarith [min_le_right |μ| (γ - μ)]) hpw hp.1 hp.2⟩) hv' (M := Mᗮ) (fun x hx ↦ ?_)
          hxy hx hy
    have h9 : (1 - P) x = x := by
      change x - P x = x
      rw [hMo.1 hx, sub_zero]
    rw [← h9]
    refine map_mem_closure (1 - P).continuous (hu x) ?_
    rintro _ ⟨X, rfl⟩
    exact ⟨X, rfl⟩
  · rw [hP, hP]
    refine (h4 X).tendsto_inner h (h4 Y) (G := fun i ↦ N i t) (G' := V t) zero_le_one
      (fun _ _ _ ↦ map_sub _ _ _) (fun _ _ ↦ map_sub _ _ _)
      (fun _ _ ↦ by rw [one_mul, LinearIsometry.norm_map])
      (fun _ ↦ by rw [one_mul, LinearIsometry.norm_map])
      fun x x' hx ↦ ⟨?_, fun X s ↦ ?_⟩
    · obtain ⟨C, hC⟩ := hx.1
      exact ⟨C, hC.mono fun i hi ↦ by rwa [LinearIsometry.norm_map]⟩
    · simpa only [UnitaryFlow.map_add] using hx.2 X (s + t)

omit [CompleteSpace K] [l.IsCountablyGenerated] h hu hB hv in
/-- **The parts of a family of vectors span the band.** Let the scalar products of the parts of the
`v_i X` in the `B_i` converge to those of the parts of the `u X` in `M`. For `X` in a set `𝒟` whose
vectors `u X` have a dense span let the part of `v_i X` be, up to any `ε`, a combination of the
parts of finitely many `v_i (w_j)`, with bounded coefficients. Then the parts of the `u (w_j)` in
`M` have the closed span `M`. -/
theorem eq_closure_span_of_tendsto {M : Submodule ℂ K} [M.HasOrthogonalProjection]
    (hlim : ∀ X Y, Tendsto (fun i ↦ ⟪(B i).starProjection (v i X),
      (B i).starProjection (v i Y)⟫_ℂ) l (𝓝 ⟪M.starProjection (u X), M.starProjection (u Y)⟫_ℂ))
    {J : Type*} {w : J → 𝒜} {𝒟 : Set 𝒜} (h𝒟 : Dense (Submodule.span ℂ (u '' 𝒟) : Set K))
    (h : ∀ X ∈ 𝒟, ∀ ε > 0, ∃ (S : Finset J) (C : ℝ), ∀ᶠ i in l, ∃ c : J → ℂ, (∀ j ∈ S, ‖c j‖ ≤ C) ∧
      ‖(B i).starProjection (v i X) - ∑ j ∈ S, c j • (B i).starProjection (v i (w j))‖ ≤ ε) :
    (Submodule.span ℂ (Set.range fun j ↦ M.starProjection (u (w j)))).topologicalClosure = M := by
  set T := (Submodule.span ℂ (Set.range fun j ↦ M.starProjection (u (w j)))).topologicalClosure
  have hT : IsClosed (T : Set K) := Submodule.isClosed_topologicalClosure _
  have hMc : IsClosed (M : Set K) := by
    rw [← M.orthogonal_orthogonal]
    exact Submodule.isClosed_orthogonal _
  refine le_antisymm (Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hMc)
    fun x hx ↦ ?_
  · rintro _ ⟨j, rfl⟩
    exact M.starProjection_apply_mem _
  have h1 : ∀ y ∈ Submodule.span ℂ (u '' 𝒟), M.starProjection y ∈ T := fun y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨X, hX, rfl⟩ := hy
      exact mem_closure_span_of_tendsto_inner (hlim X X) (fun j ↦ hlim X (w j))
        (fun i j ↦ hlim (w i) (w j)) (h X hX)
    | zero => rw [map_zero]; exact T.zero_mem
    | add y y' _ _ hy hy' => rw [map_add]; exact T.add_mem hy hy'
    | smul a y _ hy => rw [map_smul]; exact T.smul_mem _ hy
  have h2 : M.starProjection x ∈ closure (T : Set K) :=
    map_mem_closure M.starProjection.continuous (h𝒟 x) h1
  rwa [hT.closure_eq, Submodule.starProjection_eq_self_iff.2 hx] at h2

end LGT

end

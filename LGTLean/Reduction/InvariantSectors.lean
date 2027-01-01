/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SectorEntropy
import LGTLean.Net.SymmetrySectors
import LGTLean.Reduction.InvariantEntropy

/-!
# The sectors of the invariant operators of a set of sites

Let `𝒰` be a set of unitary operators on `ℓ²(𝔼 → κ)`, each a product of a unitary operator on the
set `B` of sites and one on the other sites, for example the gauge transformations. Let `𝒜_B` be the
algebra of the operators on `B` that commute with `𝒰` (`ManyBody.invariantAlgebra`). The factors on
`B` of the operators of `𝒰` (`ManyBody.regionFactors`) decompose `ℓ²(B → κ)` into sectors,
`ℓ²(B → κ) = ⨁_k ℂ^{d_k} ⊗ ℓ²(M_k)` (`LGT.IsSymmetrySectors`), and `𝒜_B` consists of the
operators `⨁_k 1 ⊗ T_k`. Its centre is the set of the functions of `k`.

* `ManyBody.algebraEntropy_invariantAlgebra_eq_sectors`: **for every unit vector `Ω`**
  `S(𝒜_B, Ω) = ∑_k η(p_k) + ∑_k p_k S(ρ_k)`, with the probabilities `p_k` of the sectors and the
  normalized density operators `ρ_k` on `ℓ²(M_k)`.
* `ManyBody.configEntropy_eq_algebraEntropy_add`: **if `Ω` is an eigenvector of the operators of
  `𝒰`**, the entropy of the sites of `B` is `S_B(Ω) = S(𝒜_B, Ω) + ∑_k p_k log d_k`.
* `ManyBody.exists_isSymmetrySectors_regionFactors`: the decomposition exists if the operators of
  `𝒰` conserve a function of the configuration of `B` that takes every value finitely often.

The statements mention no gauge theory and belong in QICLean.
-/

open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace ManyBody

open LGT

/-! ### Levels of configurations -/

section Levels

variable {X I : Type*} (f : X → I)

/-- The span of the basis vectors `|a⟩` with `f a = i`. -/
def levelSpace (i : I) : Submodule ℂ ℓ²(X, ℂ) := Submodule.span ℂ (ketL2 '' {a | f a = i})

variable {f}

theorem finiteDimensional_levelSpace (hf : ∀ i, {a | f a = i}.Finite) (i : I) :
    FiniteDimensional ℂ (levelSpace f i) :=
  FiniteDimensional.span_of_finite ℂ ((hf i).image _)

theorem ketL2_mem_levelSpace (a : X) : ketL2 a ∈ levelSpace f (f a) :=
  Submodule.subset_span ⟨a, rfl, rfl⟩

theorem levelSpace_isOrtho {i j : I} (h : i ≠ j) : levelSpace f i ⟂ levelSpace f j := by
  refine Submodule.isOrtho_span.2 ?_
  rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
  exact orthonormal_ketL2.2 fun h' ↦ h (ha.symm.trans ((congrArg f h').trans ha'))

/-- The projection onto a level is multiplication by an indicator function. -/
theorem starProjection_levelSpace_apply [DecidableEq I] (i : I)
    [(levelSpace f i).HasOrthogonalProjection] (g : ℓ²(X, ℂ)) (a : X) :
    (levelSpace f i).starProjection g a = if f a = i then g a else 0 := by
  rw [← inner_ketL2, ← Submodule.inner_starProjection_left_eq_right]
  split_ifs with h
  · subst h
    rw [Submodule.starProjection_eq_self_iff.2 (ketL2_mem_levelSpace a), inner_ketL2]
  · rw [(Submodule.starProjection_apply_eq_zero_iff _).2, inner_zero_left]
    exact (Submodule.isOrtho_iff_le.1 (levelSpace_isOrtho h)) (ketL2_mem_levelSpace a)

end Levels

variable {𝔼 κ : Type*} [DecidableEq 𝔼] {B : Finset 𝔼}
  {𝒰 : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} {K : Type*} {d : K → ℕ} {M : K → Type*}
  {J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] ℓ²({e // e ∈ B} → κ, ℂ)}

/-! ### The entropy -/

/-- **The entropy of the invariant operators of a set of sites is
`S(𝒜_B, Ω) = ∑_k η(p_k) + ∑_k p_k S(ρ_k)`**, for every unit vector `Ω`. -/
theorem algebraEntropy_invariantAlgebra_eq_sectors (h𝒰 : ∀ U ∈ 𝒰, U ∈ productUnitaries B)
    (hJ : IsSymmetrySectors (regionFactors B 𝒰) J) {Ω : ConfigL2 𝔼 κ} (hΩ : ‖Ω‖ = 1) :
    algebraEntropy (invariantAlgebra B 𝒰) Ω =
      ∑' k, ENNReal.ofReal
        (Real.negMulLog (sectorWeight J (fun y ↦ sliceL2 (configSplit κ B) y Ω) k)) +
      ∑' k, ENNReal.ofReal (sectorWeight J (fun y ↦ sliceL2 (configSplit κ B) y Ω) k) *
        sectorEntropy J (fun y ↦ sliceL2 (configSplit κ B) y Ω) k := by
  have hne : Nonempty (𝔼 → κ) := nonempty_of_norm_eq_one hΩ
  refine algebraEntropy_eq_sectors (configSplit κ B) hJ.toIsSectorSum hΩ (fun T hT ↦
    (ampliation_mem_invariantAlgebra_iff h𝒰 T).2 ((hJ.isSectorial_iff T).1 hT)) fun a ha ↦ ?_
  obtain ⟨T, rfl⟩ := exists_ampliation_eq ha.1
  exact ⟨T, (hJ.isSectorial_iff T).2 ((ampliation_mem_invariantAlgebra_iff h𝒰 T).1 ha), rfl⟩

/-- **The entropy of a set of sites is the entropy of its invariant operators and the term
`∑_k p_k log d_k`** with the dimensions of the sectors, for a common eigenvector `Ω` of the
symmetry. -/
theorem configEntropy_eq_algebraEntropy_add (h𝒰 : ∀ U ∈ 𝒰, U ∈ productUnitaries B)
    (hJ : IsSymmetrySectors (regionFactors B 𝒰) J) {Ω : ConfigL2 𝔼 κ} (hΩ : ‖Ω‖ = 1)
    (hfix : ∀ U ∈ 𝒰, ∃ c : ℂ, U Ω = c • Ω) :
    LGT.BoxEntropy.configEntropy Ω B = algebraEntropy (invariantAlgebra B 𝒰) Ω +
      ∑' k, ENNReal.ofReal
        (sectorWeight J (fun y ↦ sliceL2 (configSplit κ B) y Ω) k * Real.log (d k)) := by
  have hne : Nonempty (𝔼 → κ) := nonempty_of_norm_eq_one hΩ
  refine entanglementEntropy_eq_algebraEntropy_add (configSplit κ B) hJ.toIsSectorSum hΩ
    (fun T hT ↦ (ampliation_mem_invariantAlgebra_iff h𝒰 T).2 ((hJ.isSectorial_iff T).1 hT))
    (fun a ha ↦ ?_)
    ((hJ.isSectorial_iff _).2 (commute_densityOperator_of_mem_regionFactors hΩ hfix))
  obtain ⟨T, rfl⟩ := exists_ampliation_eq ha.1
  exact ⟨T, (hJ.isSectorial_iff T).2 ((ampliation_mem_invariantAlgebra_iff h𝒰 T).1 ha), rfl⟩

/-! ### Existence of the sectors -/

/-- **The sectors exist** if the operators of `𝒰` conserve a function `f` of the configuration of
`B` that takes every value finitely often: they have no matrix elements between configurations with
different values of `f`. -/
theorem exists_isSymmetrySectors_regionFactors [Nonempty (𝔼 → κ)]
    (h𝒰 : ∀ U ∈ 𝒰, U ∈ productUnitaries B) {I : Type} (f : ({e // e ∈ B} → κ) → I)
    (hf : ∀ i, {a | f a = i}.Finite)
    (hcons : ∀ U ∈ 𝒰, ∀ x y : 𝔼 → κ, f (fun e ↦ x e) ≠ f (fun e ↦ y e) → U (ketL2 y) x = 0) :
    ∃ (K : Type) (d : K → ℕ) (M : K → Type)
      (J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] ℓ²({e // e ∈ B} → κ, ℂ)),
      IsSymmetrySectors (regionFactors B 𝒰) J := by
  classical
  have := finiteDimensional_levelSpace hf
  have hdiag : ∀ i (g : ConfigL2 𝔼 κ) (x : 𝔼 → κ),
      ampliation (configSplit κ B) (levelSpace f i).starProjection g x =
        if f (fun e ↦ x e) = i then g x else 0 := fun i g x ↦ by
    obtain ⟨⟨c, a⟩, rfl⟩ := (configSplit κ B).symm.surjective x
    have h1 : (fun e : {e // e ∈ B} ↦ (configSplit κ B).symm (c, a) e) = a :=
      funext fun e ↦ by simp [configSplit_symm_apply]
    rw [ampliation_apply, starProjection_levelSpace_apply, sliceL2_apply, h1]
  have hinv : ∀ i, ∀ θ ∈ regionFactors B 𝒰, Commute θ (levelSpace f i).starProjection :=
    fun i ↦ by
    refine (ampliation_mem_invariantAlgebra_iff h𝒰 _).1 ⟨ampliation_mem_region B _,
      (Subalgebra.mem_centralizer_iff ℂ).2 fun U hU ↦ ext_ketL2 fun y ↦ ?_⟩
    have h1 : ampliation (configSplit κ B) (levelSpace f i).starProjection (ketL2 y) =
        if f (fun e ↦ y e) = i then ketL2 y else 0 := by
      ext x
      rw [hdiag, ketL2_apply]
      by_cases hx : x = y
      · subst hx
        rw [ite_eq_left (rfl : x = x)]
        by_cases h : f (fun e ↦ x e) = i <;> simp [h, ketL2_apply]
      · split_ifs <;> simp [ketL2_apply, hx]
    change U (ampliation (configSplit κ B) (levelSpace f i).starProjection (ketL2 y)) =
      ampliation (configSplit κ B) (levelSpace f i).starProjection (U (ketL2 y))
    ext x
    rw [h1, hdiag]
    by_cases hxy : f (fun e ↦ x e) = f (fun e ↦ y e)
    · rw [hxy]
      split_ifs
      · rfl
      · rw [map_zero]
        rfl
    · rw [hcons U hU x y hxy, ite_self]
      split_ifs
      · exact hcons U hU x y hxy
      · rw [map_zero]
        rfl
  refine exists_isSymmetrySectors_of_invariant star_mem_regionFactors (V := levelSpace f)
    (fun i θ hθ x hx ↦ ?_) (fun i j h ↦ levelSpace_isOrtho h) fun x hx ↦ ?_
  · have h1 := congrArg (· x) (hinv i θ hθ).eq
    change θ ((levelSpace f i).starProjection x) = (levelSpace f i).starProjection (θ x) at h1
    rw [Submodule.starProjection_eq_self_iff.2 hx] at h1
    exact Submodule.starProjection_eq_self_iff.1 h1.symm
  · ext a
    rw [← inner_ketL2]
    exact (Submodule.mem_orthogonal _ _).1 (hx (f a)) _ (ketL2_mem_levelSpace a)

end ManyBody

end

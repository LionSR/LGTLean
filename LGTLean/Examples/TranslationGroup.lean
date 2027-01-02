/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkFrameSpectrum
import LGTLean.Examples.TranslationDynamics
import LGTLean.Net.GNSSymmetry

/-!
# The unitary translations in the Hilbert space of the infinite lattice

The translations of `ℤ^d` are automorphisms `α_v` of the C*-algebra of the neutral gauge-invariant
local operators, with `α_{v + w} = α_v α_w`
(`LGT.YangMills.MatterSites.IsQuarkSector.translationEquiv`). Let the couplings be invariant under
the translation by `v`, which preserves the staggering of the mass.

* `LGT.YangMills.MatterSites.IsQuarkSector.IsLimitState.translationUnitary`: the unitary operator
  `U_v A Ω = α_v(A) Ω` on the Hilbert space of the limit state.
* `LGT.YangMills.MatterSites.IsQuarkSector.IsLimitState.translationUnitary_unitaryFlow`: **it
  commutes with the dynamics**.
* `LGT.YangMills.MatterSites.IsQuarkSector.IsLimitState.translationUnitary_starProjection`: **it
  moves the states of one hop**, `U_v P h_l Ω = P h_{l + v} Ω`, for the projection `P` on the band.
-/

open Filter ManyBody LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum Topology
open scoped ComplexOrder lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

open LocalNet UniformTrotter

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem FermionFock

variable {d : ℕ} {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
  {D : G →* Matrix n n ℂ} {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {o : κ} {f : κ → ℕ}
  {e : κ → ℝ} {M J θ gap : ℝ}

namespace IsQuarkSector

/-! ### The group law -/

section Group

variable (H : IsQuarkSector b d f o e M J θ gap) {r : (Fin d → ZMod 0) ↪ ℕ}

/-- The local operators are dense in the C*-algebra. -/
theorem dense_localOperators : Dense (H.localOperators r) := fun A ↦
  Metric.mem_closure_iff.2 fun η hη ↦ by
    obtain ⟨Y, B, hB, hAB⟩ := exists_norm_sub_lt (H.isCommutantNet (r := r)) A.property hη
    exact ⟨⟨B, mem_starQuasiLocal_of_mem_region _ hB⟩, ⟨Y, hB⟩, by rwa [dist_eq_norm]⟩

/-- The translations of a torus form a group. -/
theorem torusTranslation_castVertex_add (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {L : ℕ}
    [NeZero L] (r : (Fin d → ZMod L) ↪ ℕ) (v w : Fin d → ZMod 0) :
    torusTranslation (n := n) b r (castVertex L (v + w)) =
      torusTranslation b r (castVertex L v) * torusTranslation b r (castVertex L w) := by
  have h1 : (Equiv.addRight (castVertex L v) * Equiv.addRight (castVertex L w) :
      Equiv.Perm (Fin d → ZMod L)) = Equiv.addRight (castVertex L (v + w)) := Equiv.ext fun x ↦ by
    change x + castVertex L w + castVertex L v = x + castVertex L (v + w)
    rw [castVertex_add, add_assoc, add_comm (castVertex L w)]
  have h2 : (torusLinkShift (castVertex L v) * torusLinkShift (castVertex L w) :
      Equiv.Perm ((Fin d → ZMod L) × Fin d)) = torusLinkShift (castVertex L (v + w)) :=
    Equiv.ext fun l ↦ Prod.ext (DFunLike.congr_fun h1 l.1) rfl
  have h3 := fockSymmetry_mul (n := n) (b := b) (Λ := hypercubicTorus L d) r hU
    (σV := Equiv.addRight (castVertex L v)) (σE := torusLinkShift (castVertex L v))
    (τV := Equiv.addRight (castVertex L w)) (τE := torusLinkShift (castVertex L w))
  rw [h1, h2] at h3
  exact h3.symm

/-- Two conjugations. -/
private theorem mul_mul_star_mul {R : Type*} [Semigroup R] [StarMul R] (a b A : R) :
    a * b * A * star (a * b) = a * (b * A * star b) * star a := by
  rw [star_mul]
  simp only [mul_assoc]

variable (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w)
include hr

include H in
/-- **The translations of the local operators form a group.** -/
theorem translation_add_conj (v w : Fin d → ZMod 0) {Y : Finset (TorusSite 0 d)}
    {A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite 0 d) (κ × Finset n)}
    (hA : A ∈ (neutralNet b (hypercubicTorus 0 d) (mem_rankStrings_iff_notMem r) o).region Y) :
    translation r (v + w) * A * star (translation r (v + w)) =
      translation r v * (translation r w * A * star (translation r w)) *
        star (translation r v) := by
  classical
  have hA₁ := H.translation_conj_mem (v := v + w) hA
  have hA₂ := H.translation_conj_mem (v := w) hA
  have hA₃ := H.translation_conj_mem (v := v) hA₂
  set S₁ := Y.map (siteShift (v + w)).toEmbedding
  set S₂ := Y.map (siteShift w).toEmbedding
  set S₃ := S₂.map (siteShift v).toEmbedding
  obtain ⟨q, hq⟩ := exists_siteNorm_le ((Y ∪ S₂) ∪ (S₁ ∪ S₃))
  have hY : ∀ s ∈ Y, cubeNorm (siteBase s) ≤ q := fun s hs ↦
    hq s (Finset.mem_union_left _ (Finset.mem_union_left _ hs))
  have hS₂ : ∀ s ∈ S₂, cubeNorm (siteBase s) ≤ q := fun s hs ↦
    hq s (Finset.mem_union_left _ (Finset.mem_union_right _ hs))
  obtain ⟨k, hk⟩ : ∃ k, k = q + 4 * (cubeNorm v + cubeNorm w) + 1 := ⟨_, rfl⟩
  have h : CubeFits k (2 * k + 4) := cubeFits_two_mul_add k
  have hvw := cubeNorm_add_le v w
  have h1 := H.toTorus_translation hr h (v := v + w) (q := q) (by omega) hY hA 0
  have h2 := H.toTorus_translation hr h (v := w) (q := q) (by omega) hY hA 0
  have h3 := H.toTorus_translation hr h (v := v) (q := q) (by omega) hS₂ hA₂ 0
  rw [h2] at h3
  rw [torusTranslation_castVertex_add H.unitary, mul_mul_star_mul, ← h3] at h1
  refine eq_of_compressTo_eq (φ := liftSite d (2 * k + 4))
    (y := staggeredVacuum n _ o (staggering (dvd_zero 2) 0)) (S := S₁ ∪ S₃)
    (stringRegion_mono Finset.subset_union_left ((mem_neutralNet _).1 hA₁).1)
    (stringRegion_mono Finset.subset_union_right ((mem_neutralNet _).1 hA₃).1)
    (fun s hs ↦ ?_) h1
  obtain ⟨s', -, h2⟩ := Finset.mem_map.1
    (map_originSites (q := q) (k := k) (by omega) h ▸
      mem_originSites.2 (hq s (Finset.mem_union_right _ hs)))
  exact ⟨s', h2⟩

/-- **The translations of the algebra form a group.** -/
theorem translationHom_add (v w : Fin d → ZMod 0)
    (A : starQuasiLocal (H.isCommutantNet (r := r))) :
    H.translationHom r (v + w) A = H.translationHom r v (H.translationHom r w A) := by
  refine (H.dense_localOperators (r := r)).induction
    (P := fun A ↦ H.translationHom r (v + w) A = H.translationHom r v (H.translationHom r w A)) ?_
    (isClosed_eq (map_continuous _) ((map_continuous _).comp (map_continuous _))) A
  rintro A ⟨Y, hA⟩
  exact Subtype.ext (H.translation_add_conj hr v w hA)

/-- The translation by zero is the identity. -/
theorem translationHom_zero (A : starQuasiLocal (H.isCommutantNet (r := r))) :
    H.translationHom r 0 A = A := by
  have hP := Unitary.mem_iff.1 (translation_mem_unitary (κ := κ) (n := n) (r := r)
    (v := (0 : Fin d → ZMod 0)))
  have h1 := congrArg Subtype.val (H.translationHom_add hr 0 0 A)
  rw [add_zero] at h1
  change translation r 0 * (A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] _) *
    star (translation r 0) = translation r 0 * (translation r 0 * _ * star (translation r 0)) *
      star (translation r 0) at h1
  refine Subtype.ext ?_
  have h2 := congrArg (fun T ↦ star (translation r 0) * T * translation r 0) h1
  simp only [mul_assoc, hP.1, mul_one] at h2
  simp only [← mul_assoc, hP.1, one_mul] at h2
  exact h2.symm

/-- **The translation by `v` as an automorphism** of the C*-algebra of the neutral gauge-invariant
local operators. -/
def translationEquiv (v : Fin d → ZMod 0) :
    starQuasiLocal (H.isCommutantNet (r := r)) ≃⋆ₐ[ℂ] starQuasiLocal (H.isCommutantNet (r := r)) :=
  StarAlgEquiv.ofStarAlgHom (H.translationHom r v) (H.translationHom r (-v))
    (StarAlgHom.ext fun A ↦ by
      change H.translationHom r (-v) (H.translationHom r v A) = A
      rw [← H.translationHom_add hr, neg_add_cancel, H.translationHom_zero hr])
    (StarAlgHom.ext fun A ↦ by
      change H.translationHom r v (H.translationHom r (-v) A) = A
      rw [← H.translationHom_add hr, add_neg_cancel, H.translationHom_zero hr])

theorem translationEquiv_apply (v : Fin d → ZMod 0)
    (A : starQuasiLocal (H.isCommutantNet (r := r))) :
    H.translationEquiv hr v A = H.translationHom r v A := rfl

/-- **The translation of a hop** is the hop along the translated link. -/
theorem translationHom_hopElement (v : Fin d → ZMod 0) (l : (Fin d → ZMod 0) × Fin d) :
    H.translationHom r v (H.hopElement hr l) = H.hopElement hr (torusLinkShift v l) := by
  have hP := Unitary.mem_iff.1 (translation_mem_unitary (κ := κ) (n := n) (r := r) (v := v))
  refine Subtype.ext ?_
  change translation r v * latticeTerm b 0 d r (fun _ ↦ 0) (fun _ ↦ 1) (.inr l) *
    star (translation r v) = latticeTerm b 0 d r (fun _ ↦ 0) (fun _ ↦ 1) (.inr (torusLinkShift v l))
  rw [H.translation_mul_latticeTerm hr (fun _ ↦ rfl) (fun _ ↦ rfl), mul_assoc, hP.2, mul_one]
  rfl

end Group

/-! ### The unitary operators -/

namespace IsLimitState

variable {H : IsQuarkSector b d f o e M J θ gap} {c : ZMod 2} {r : (Fin d → ZMod 0) ↪ ℕ}
  {hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w} {v w : Fin d → ZMod 0}
  {β : PlaquetteIndex 0 d → ℂ} {t : (Fin d → ZMod 0) × Fin d → ℂ}
  {ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ} {hβ : ∀ p, ‖β p‖ ≤ θ}
  {ht : ∀ l, ‖t l‖ ≤ θ} (h : H.IsLimitState c hr ω hβ ht)
include h

/-- **The unitary operator of the translation by `v`** on the Hilbert space of the limit state,
`U_v A Ω = α_v(A) Ω`. -/
def translationUnitary (hv : hypercubicParity (dvd_zero 2) v = 0)
    (hβv : ∀ p, β (plaquetteShift v p) = β p) (htv : ∀ l, t (torusLinkShift v l) = t l) :
    ω.GNS ≃ₗᵢ[ℂ] ω.GNS :=
  gnsSymmetry (H.translationEquiv hr v) (h.apply_translation hv hβv htv)

variable (hv : hypercubicParity (dvd_zero 2) v = 0) (hβv : ∀ p, β (plaquetteShift v p) = β p)
  (htv : ∀ l, t (torusLinkShift v l) = t l)

theorem translationUnitary_gnsVector (A : starQuasiLocal (H.isCommutantNet (r := r))) :
    h.translationUnitary hv hβv htv (gnsVector ω A) = gnsVector ω (H.translationHom r v A) :=
  gnsSymmetry_gnsVector _ A

/-- The vacuum is invariant. -/
theorem translationUnitary_vacuum :
    h.translationUnitary hv hβv htv (gnsVector ω 1) = gnsVector ω 1 := gnsSymmetry_vacuum _

/-- **The group law.** -/
theorem translationUnitary_add (hw : hypercubicParity (dvd_zero 2) w = 0)
    (hβw : ∀ p, β (plaquetteShift w p) = β p) (htw : ∀ l, t (torusLinkShift w l) = t l)
    (hvw : hypercubicParity (dvd_zero 2) (v + w) = 0)
    (hβvw : ∀ p, β (plaquetteShift (v + w) p) = β p)
    (htvw : ∀ l, t (torusLinkShift (v + w) l) = t l) (x : ω.GNS) :
    h.translationUnitary hvw hβvw htvw x =
      h.translationUnitary hv hβv htv (h.translationUnitary hw hβw htw x) :=
  gnsSymmetry_trans _ _ _ (H.translationHom_add hr v w) x

/-- **The translations commute with the dynamics** in the Hilbert space of the limit state. -/
theorem translationUnitary_unitaryFlow (hω : IsStateFlow ω fun s ↦ (StarAlgHom.ofClass
      (limitDynamics H.isCommutantNet (H.isUniform_infiniteInteraction hr β t hβ ht)
        (H.hasLocalParts c).isOnSite s) :
          starQuasiLocal (H.isCommutantNet (r := r)) →⋆ₐ[ℂ] _).toAlgHom.toLinearMap)
    (s : ℝ) (x : ω.GNS) :
    h.translationUnitary hv hβv htv (hω.unitaryFlow s x) =
      hω.unitaryFlow s (h.translationUnitary hv hβv htv x) :=
  hω.gnsSymmetry_unitaryFlow _ (H.translationHom_limitDynamics c hr hv hβv htv hβ ht) s x

/-- **The translations move the states of one hop in the band**: `U_v P h_l Ω = P h_{l + v} Ω`,
where `P` is the projection on a spectral subspace `M` that the symmetries of the dynamics
preserve. -/
theorem translationUnitary_starProjection {hω : IsStateFlow ω fun s ↦ (StarAlgHom.ofClass
      (limitDynamics H.isCommutantNet (H.isUniform_infiniteInteraction hr β t hβ ht)
        (H.hasLocalParts c).isOnSite s) :
          starQuasiLocal (H.isCommutantNet (r := r)) →⋆ₐ[ℂ] _).toAlgHom.toLinearMap}
    {M : Submodule ℂ ω.GNS} [M.HasOrthogonalProjection] {lam δ γ : ℝ}
    (hM : IsBandSubspace hω.unitaryFlow M lam δ γ) (l : (Fin d → ZMod 0) × Fin d) :
    h.translationUnitary hv hβv htv (M.starProjection (gnsVector ω (H.hopElement hr l))) =
      M.starProjection (gnsVector ω (H.hopElement hr (torusLinkShift v l))) := by
  rw [hM.starProjection_comm _ (h.translationUnitary_unitaryFlow hv hβv htv hω),
    translationUnitary_gnsVector, H.translationHom_hopElement hr]

end IsLimitState

end IsQuarkSector

end MatterSites

end YangMills

end LGT

end

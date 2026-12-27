/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.ChargeLimit

/-!
# Translations of the torus and static charges

The translation by `z` of the states of the links of the torus maps a lowest state with the static
charges `s` to a lowest state with the static charges `v ↦ s (v + z)`
(`LGT.Z2.IsLowestChargeState.translate`), and on a large torus it moves the products of `Z_e` and
`X_e` near the origin to the products near `z` (`LGT.Z2.inner_translate`).
-/

open Filter Finset ManyBody Topology

open scoped InnerProductSpace

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

local notation "𝔼" => (ℤ × ℤ) × Bool

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => ((ZMod L × ZMod L) × Bool → ℤˣ)

/-- The translation of the links by `z`. -/
def linkTranslation (z : ZMod L × ZMod L) : Equiv.Perm ((ZMod L × ZMod L) × Bool) :=
  (Equiv.addRight z).prodCongr (Equiv.refl _)

theorem linkTranslation_apply (z v : ZMod L × ZMod L) (i : Bool) :
    linkTranslation z (v, i) = (v + z, i) := rfl

/-- The translation of the states by `-z`. -/
def translate (z : ZMod L × ZMod L) : 𝓗 →ₗ[ℂ] 𝓗 :=
  (linkEquiv L).symm.toLinearMap ∘ₗ LinearMap.funLeft ℂ ℂ
    (fun g : 𝒞 ↦ g ∘ (linkTranslation z).symm) ∘ₗ (linkEquiv L).toLinearMap

theorem linkFun_translate (z : ZMod L × ZMod L) (φ : 𝓗) (g : 𝒞) :
    linkFun (translate z φ) g = linkFun φ (g ∘ (linkTranslation z).symm) :=
  congrFun ((linkEquiv L).apply_symm_apply _) g

theorem translate_neg_translate (z : ZMod L × ZMod L) (φ : 𝓗) :
    translate (-z) (translate z φ) = φ := by
  refine linkFun_injective (funext fun g ↦ ?_)
  rw [linkFun_translate, linkFun_translate]
  congr 1
  funext ⟨v, i⟩
  change g ((v + -z) + - -z, i) = g (v, i)
  rw [neg_neg, neg_add_cancel_right]

/-- **The products of local operators under translations.** -/
theorem localProduct_translate (z : ZMod L × ZMod L) (G F : Finset ((ZMod L × ZMod L) × Bool))
    (φ : 𝓗) : localProduct G F (translate z φ) = translate z (localProduct
      (G.map (linkTranslation z).toEmbedding) (F.map (linkTranslation z).toEmbedding) φ) := by
  refine linkFun_injective (funext fun g ↦ ?_)
  rw [linkFun_localProduct, linkFun_translate, linkFun_translate, linkFun_localProduct]
  congr 2
  · rw [signProduct, signProduct, prod_map]
    refine prod_congr rfl fun e _ ↦ ?_
    rw [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  · funext e
    rw [Function.comp_apply, Pi.mul_apply, Pi.mul_apply, Function.comp_apply]
    congr 1
    exact if_congr mem_map_equiv.symm rfl rfl

theorem stateInner_translate (z : ZMod L × ZMod L) (φ φ' : 𝓗) :
    stateInner L (translate z φ) (translate z φ') = stateInner L φ φ' := by
  rw [stateInner_eq_sum, stateInner_eq_sum]
  simp only [linkFun_translate]
  exact Equiv.sum_comp ((linkTranslation z).arrowCongr (Equiv.refl ℤˣ))
    fun g : 𝒞 ↦ star (linkFun φ g) * linkFun φ' g

theorem map_starSet_translation (z v : ZMod L × ZMod L) :
    (starSet L v).map (linkTranslation z).toEmbedding = starSet L (v + z) := by
  simp only [starSet, map_eq_image, image_symmDiff _ _ (linkTranslation z).injective,
    image_singleton, Equiv.coe_toEmbedding, linkTranslation_apply]
  have h1 : ((v.1, v.2 - 1) : ZMod L × ZMod L) + z = ((v + z).1, (v + z).2 - 1) :=
    Prod.ext rfl (sub_add_eq_add_sub _ _ _)
  have h2 : ((v.1 - 1, v.2) : ZMod L × ZMod L) + z = ((v + z).1 - 1, (v + z).2) :=
    Prod.ext (sub_add_eq_add_sub _ _ _) rfl
  rw [h1, h2]

theorem map_plaquetteSet_translation (z v : ZMod L × ZMod L) :
    (plaquetteSet L v).map (linkTranslation z).toEmbedding = plaquetteSet L (v + z) := by
  simp only [plaquetteSet, map_eq_image, image_symmDiff _ _ (linkTranslation z).injective,
    image_singleton, Equiv.coe_toEmbedding, linkTranslation_apply]
  have h1 : ((v.1, v.2 + 1) : ZMod L × ZMod L) + z = ((v + z).1, (v + z).2 + 1) :=
    Prod.ext rfl (add_right_comm _ _ _)
  have h2 : ((v.1 + 1, v.2) : ZMod L × ZMod L) + z = ((v + z).1 + 1, (v + z).2) :=
    Prod.ext (add_right_comm _ _ _) rfl
  rw [h1, h2]

theorem starOperator_translate (z v : ZMod L × ZMod L) (φ : 𝓗) :
    starOperator L v (translate z φ) = translate z (starOperator L (v + z) φ) := by
  rw [starOperator_eq_localProduct, localProduct_translate, starOperator_eq_localProduct,
    map_starSet_translation, Finset.map_empty]

theorem translate_mem_chargeSpace {s : ZMod L × ZMod L → ℤˣ} {φ : 𝓗} (hφ : φ ∈ chargeSpace L s)
    (z : ZMod L × ZMod L) : translate z φ ∈ chargeSpace L fun v ↦ s (v + z) :=
  mem_chargeSpace.2 fun v ↦ by
    rw [starOperator_translate, mem_chargeSpace.1 hφ, map_smul]

/-- **The Hamiltonian commutes with the translations.** -/
theorem twoFieldHamiltonian_translate (κ b J h : ℝ) (z : ZMod L × ZMod L) (φ : 𝓗) :
    twoFieldHamiltonian L κ b J h (translate z φ) =
      translate z (twoFieldHamiltonian L κ b J h φ) := by
  refine linkFun_injective (funext fun g ↦ ?_)
  have hflip : ∀ F : Finset ((ZMod L × ZMod L) × Bool),
      (g * ManyBody.flipAt F) ∘ (linkTranslation z).symm =
        (g ∘ (linkTranslation z).symm) *
          ManyBody.flipAt (F.map (linkTranslation z).toEmbedding) := fun F ↦ funext fun e ↦ by
    rw [Function.comp_apply, Pi.mul_apply, Pi.mul_apply, Function.comp_apply]
    congr 1
    exact if_congr mem_map_equiv.symm rfl rfl
  have hsign : ∀ G : Finset ((ZMod L × ZMod L) × Bool), signAt G g =
      signAt (G.map (linkTranslation z).toEmbedding) (g ∘ (linkTranslation z).symm) := fun G ↦ by
    rw [signAt, signAt, prod_map]
    refine prod_congr rfl fun e _ ↦ ?_
    rw [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  rw [linkFun_translate, linkFun_twoFieldHamiltonian_apply, linkFun_twoFieldHamiltonian_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Fintype.sum_equiv (linkTranslation z) _ _ fun e ↦ ?_
    rw [linkFun_translate, linkFun_translate, hflip, hsign, map_singleton, Equiv.coe_toEmbedding]
  · refine Fintype.sum_equiv (Equiv.addRight z) _ _ fun v ↦ ?_
    rw [linkFun_translate, hsign, map_plaquetteSet_translation, Equiv.coe_addRight]
  · refine Fintype.sum_equiv (Equiv.addRight z) _ _ fun v ↦ ?_
    rw [linkFun_translate, hflip, map_starSet_translation, Equiv.coe_addRight]

/-- **The translate of a lowest state** is a lowest state with the translated charges. -/
theorem IsLowestChargeState.translate {κ b J : ℝ} {s : ZMod L × ZMod L → ℤˣ} {ψ : 𝓗}
    (h : IsLowestChargeState L κ b J s ψ) (z : ZMod L × ZMod L) :
    IsLowestChargeState L κ b J (fun v ↦ s (v + z)) (LGT.Z2.translate z ψ) := by
  obtain ⟨E, hE, hψ⟩ := h.energy
  have hE1 : twoFieldHamiltonian L κ b J (0 : ℝ) (LGT.Z2.translate z ψ) =
      (E : ℂ) • LGT.Z2.translate z ψ := by rw [twoFieldHamiltonian_translate, hψ, map_smul]
  refine ⟨translate_mem_chargeSpace h.mem z, ?_, E, ⟨⟨_, translate_mem_chargeSpace h.mem z,
    fun h0 ↦ h.ne_zero ?_, hE1⟩, ?_⟩, hE1⟩
  · have h1 := h.norm_eq
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_torusState] at h1 ⊢
    rw [stateInner_translate, h1]
  · rw [← translate_neg_translate z ψ, h0, map_zero]
  · rintro E' ⟨φ, h1, h2, h3⟩
    refine hE.2 ⟨LGT.Z2.translate (-z) φ, ?_, fun h0 ↦ h2 ?_, ?_⟩
    · have h4 := translate_mem_chargeSpace h1 (-z)
      simp only [neg_add_cancel_right] at h4
      exact h4
    · have h4 := translate_neg_translate (-z) φ
      rw [h0, map_zero] at h4
      exact h4.symm
    · rw [twoFieldHamiltonian_translate, h3, map_smul]

/-- The translation of the links of the plane. -/
def planeTranslation (z : ℤ × ℤ) : 𝔼 ↪ 𝔼 :=
  ((Equiv.addRight z).prodCongr (Equiv.refl Bool)).toEmbedding

theorem planeTranslation_apply (z v : ℤ × ℤ) (i : Bool) :
    planeTranslation z (v, i) = (v + z, i) := rfl

/-- **The translation of the products near the origin.** -/
theorem inner_translate {z : ℤ × ℤ} {r : ℕ} (hL : 2 * (z.1.natAbs + z.2.natAbs + r) < L)
    {G F : Finset 𝔼} (hG : ∀ e ∈ G, e.1 ∈ boxVertices r) (hF : ∀ e ∈ F, e.1 ∈ boxVertices r)
    (ψ : 𝓗) :
    ⟪torusState L (translate ((z.1 : ZMod L), (z.2 : ZMod L)) ψ),
      signFlip G F (torusState L (translate ((z.1 : ZMod L), (z.2 : ZMod L)) ψ))⟫_ℂ =
      ⟪torusState L ψ, signFlip (G.map (planeTranslation z)) (F.map (planeTranslation z))
        (torusState L ψ)⟫_ℂ := by
  have key : ∀ G' : Finset ((ZMod L × ZMod L) × Bool),
      (∀ e ∈ G'.map (torusLink L), e.1 ∈ boxVertices r) →
      (G'.map (torusLink L)).map (planeTranslation z) =
        (G'.map (linkTranslation ((z.1 : ZMod L), (z.2 : ZMod L))).toEmbedding).map
          (torusLink L) := fun G' hG' ↦ by
    simp only [map_eq_image, image_image]
    refine image_congr fun e he ↦ ?_
    have h1 := mem_boxVertices.1 (hG' _ (mem_map_of_mem _ he))
    obtain ⟨⟨a, b⟩, i⟩ := e
    change (centred L a).natAbs ≤ r ∧ (centred L b).natAbs ≤ r at h1
    change ((centred L a + z.1, centred L b + z.2), i) =
      ((centred L (a + (z.1 : ZMod L)), centred L (b + (z.2 : ZMod L))), i)
    have h2 := centred_intCast L (x := centred L a + z.1) (by omega)
    have h3 := centred_intCast L (x := centred L b + z.2) (by omega)
    push_cast at h2 h3
    rw [intCast_centred] at h2 h3
    rw [h2, h3]
  obtain ⟨G', rfl⟩ := exists_map_torusLink (L := L) (by omega) hG
  obtain ⟨F', rfl⟩ := exists_map_torusLink (L := L) (by omega) hF
  rw [key G' hG, key F' hF, signFlip_torusState, signFlip_torusState, inner_torusState,
    inner_torusState, localProduct_translate, stateInner_translate]

end LGT.Z2

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.ChargeLimit

/-!
# Translations of the torus and static charges

Consider the toric code in two fields,
`H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e`, on the states of the links of the
`L × L` torus, where `A_v` is the product of the `X_e` at the vertex `v`, and a distribution `s`
of static charges is a choice of the eigenvalues `A_v = s_v = ±1`. For `z ∈ (ℤ/L)²` let `T_z` be
the operator `LGT.Z2.translate z`, which pulls the wave function back along the translation by
`-z`. Then `T_z` is unitary, commutes with `H`, and

`A_v T_z = T_z A_{v+z}`.

For `h = 0` it therefore maps a state of lowest energy with the static charges `s` to one with the
static charges `v ↦ s (v + z)`. On a large torus it moves the products
`Π_{e ∈ G} Z_e Π_{e ∈ F} X_e` near the origin to the products near `z`.

The states whose means are those of Ising models with signs of the couplings
(`LGT.Z2.HasSignedMeans`) have the same property, since a translation of the links is a
translation of the links of the dual lattice.

## Main definitions

* `LGT.Z2.translate`, `LGT.Z2.planeTranslation`: the translations of the states of the torus and
  of the links of the plane.
* `LGT.Z2.IsLowestClassState`: a state of lowest energy for given charges and values of the 't
  Hooft loops.

## Main results

* `LGT.Z2.twoFieldHamiltonian_translate`: the Hamiltonian commutes with the translations.
* `LGT.Z2.IsLowestChargeState.translate`, `LGT.Z2.HasSignedMeans.translate`.
* `LGT.Z2.inner_translate`: the means of products of `Z_e` and `X_e` in a translated state.
-/

open LGT.SquareTorus (linkTranslation)
open Filter Finset ManyBody Topology

open scoped InnerProductSpace

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open Ising

local notation "𝔼" => (ℤ × ℤ) × Bool

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => ((ZMod L × ZMod L) × Bool → ℤˣ)

theorem linkTranslation_apply (z v : ZMod L × ZMod L) (i : Bool) :
    linkTranslation z (v, i) = (v + z, i) := rfl

/-- The translation of the states by `-z`: the wave function of `translate z φ` at the
configuration `g` is that of `φ` at the configuration `e ↦ g (e - z)`. -/
def translate (z : ZMod L × ZMod L) : 𝓗 →ₗ[ℂ] 𝓗 :=
  (linkEquiv L).symm.toLinearMap ∘ₗ LinearMap.funLeft ℂ ℂ
    (fun g : 𝒞 ↦ g ∘ (linkTranslation z).symm) ∘ₗ (linkEquiv L).toLinearMap

/-- The wave function of a translated state. -/
theorem linkFun_translate (z : ZMod L × ZMod L) (φ : 𝓗) (g : 𝒞) :
    linkFun (translate z φ) g = linkFun φ (g ∘ (linkTranslation z).symm) :=
  congrFun ((linkEquiv L).apply_symm_apply _) g

/-- The translations by `z` and `-z` are inverse to each other. -/
theorem translate_neg_translate (z : ZMod L × ZMod L) (φ : 𝓗) :
    translate (-z) (translate z φ) = φ := by
  refine linkFun_injective (funext fun g ↦ ?_)
  rw [linkFun_translate, linkFun_translate]
  congr 1
  funext ⟨v, i⟩
  change g ((v + -z) + - -z, i) = g (v, i)
  rw [neg_neg, neg_add_cancel_right]

/-- **The products of local operators under translations**: `Π_{e ∈ G} Z_e Π_{e ∈ F} X_e` on the
translated state is the translate of the product for the sets `G + z` and `F + z`. -/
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

/-- The translations preserve the inner product. -/
theorem stateInner_translate (z : ZMod L × ZMod L) (φ φ' : 𝓗) :
    stateInner L (translate z φ) (translate z φ') = stateInner L φ φ' := by
  rw [stateInner_eq_sum, stateInner_eq_sum]
  simp only [linkFun_translate]
  exact Equiv.sum_comp ((linkTranslation z).arrowCongr (Equiv.refl ℤˣ))
    fun g : 𝒞 ↦ star (linkFun φ g) * linkFun φ' g

/-- The translation maps the links at the vertex `v` to those at `v + z`. -/
theorem map_starSet_translation (z v : ZMod L × ZMod L) :
    (starSet L v).map (linkTranslation z).toEmbedding = starSet L (v + z) := by
  simp only [starSet, map_eq_image, image_symmDiff _ _ (linkTranslation z).injective,
    image_singleton, Equiv.coe_toEmbedding, linkTranslation_apply]
  have h1 : ((v.1, v.2 - 1) : ZMod L × ZMod L) + z = ((v + z).1, (v + z).2 - 1) :=
    Prod.ext rfl (sub_add_eq_add_sub _ _ _)
  have h2 : ((v.1 - 1, v.2) : ZMod L × ZMod L) + z = ((v + z).1 - 1, (v + z).2) :=
    Prod.ext (sub_add_eq_add_sub _ _ _) rfl
  rw [h1, h2]

/-- The translation maps the links of the plaquette `v` to those of the plaquette `v + z`. -/
theorem map_plaquetteSet_translation (z v : ZMod L × ZMod L) :
    (plaquetteSet L v).map (linkTranslation z).toEmbedding = plaquetteSet L (v + z) := by
  simp only [plaquetteSet, map_eq_image, image_symmDiff _ _ (linkTranslation z).injective,
    image_singleton, Equiv.coe_toEmbedding, linkTranslation_apply]
  have h1 : ((v.1, v.2 + 1) : ZMod L × ZMod L) + z = ((v + z).1, (v + z).2 + 1) :=
    Prod.ext rfl (add_right_comm _ _ _)
  have h2 : ((v.1 + 1, v.2) : ZMod L × ZMod L) + z = ((v + z).1 + 1, (v + z).2) :=
    Prod.ext (add_right_comm _ _ _) rfl
  rw [h1, h2]

/-- `A_v T_z = T_z A_{v+z}`. -/
theorem starOperator_translate (z v : ZMod L × ZMod L) (φ : 𝓗) :
    starOperator L v (translate z φ) = translate z (starOperator L (v + z) φ) := by
  rw [starOperator_eq_localProduct, localProduct_translate, starOperator_eq_localProduct,
    map_starSet_translation, Finset.map_empty]

/-- The translate of a state with the static charges `s` has the static charges `v ↦ s (v + z)`. -/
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
      (g * Matrix.signOn F) ∘ (linkTranslation z).symm =
        (g ∘ (linkTranslation z).symm) *
          Matrix.signOn (F.map (linkTranslation z).toEmbedding) := fun F ↦ funext fun e ↦ by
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

/-- The product of the signs of the links at a vertex, for a translated configuration. -/
theorem linkCharacter_comp_translation (j : 𝒞) (z v : ZMod L × ZMod L) :
    linkCharacter (j ∘ linkTranslation z) (starConfig v) =
      linkCharacter j (starConfig (v + z)) := by
  have h1 : ((v.1 - 1, v.2) : ZMod L × ZMod L) + z = ((v + z).1 - 1, (v + z).2) :=
    Prod.ext (sub_add_eq_add_sub _ _ _) rfl
  have h2 : ((v.1, v.2 - 1) : ZMod L × ZMod L) + z = ((v + z).1, (v + z).2 - 1) :=
    Prod.ext rfl (sub_add_eq_add_sub _ _ _)
  rw [linkCharacter_starConfig, linkCharacter_starConfig]
  simp only [Function.comp_apply, linkTranslation_apply, h1, h2]

/-- The holonomies of the plaquettes of a translated configuration. -/
theorem plaquetteSign_comp_translation (g : 𝒞) (z p : ZMod L × ZMod L) :
    plaquetteSign (g ∘ linkTranslation z) p = plaquetteSign g (p + z) := by
  have h1 : ((p.1 + 1, p.2) : ZMod L × ZMod L) + z = ((p + z).1 + 1, (p + z).2) :=
    Prod.ext (add_right_comm _ _ _) rfl
  have h2 : ((p.1, p.2 + 1) : ZMod L × ZMod L) + z = ((p + z).1, (p + z).2 + 1) :=
    Prod.ext rfl (add_right_comm _ _ _)
  simp only [plaquetteSign, Function.comp_apply, linkTranslation_apply, h1, h2]

/-- The translation of the links of the dual lattice. -/
def dualTranslation (z : ZMod L × ZMod L) : Equiv.Perm ((Fin 2 → ZMod L) × Fin 2) :=
  (Equiv.addRight (vertexEquiv L z)).prodCongr (Equiv.refl _)

theorem vertexEquiv_add' (p z : ZMod L × ZMod L) :
    vertexEquiv L (p + z) = vertexEquiv L p + vertexEquiv L z := funext fun μ ↦ by
  fin_cases μ <;> rfl

/-- The dual link of a translated link is the translate of the dual link. -/
theorem dualLinkEquiv_translation (z : ZMod L × ZMod L) (e : (ZMod L × ZMod L) × Bool) :
    dualLinkEquiv (linkTranslation z e) = dualTranslation z (dualLinkEquiv e) := by
  obtain ⟨⟨a, b⟩, i⟩ := e
  cases i
  · change (vertexEquiv L (a + z.1, b + z.2 - 1), (1 : Fin 2)) =
      (vertexEquiv L (a, b - 1) + vertexEquiv L z, 1)
    rw [← vertexEquiv_add']
    exact congrArg (fun u ↦ (vertexEquiv L u, (1 : Fin 2)))
      (Prod.ext rfl (sub_add_eq_add_sub _ _ _).symm)
  · change (vertexEquiv L (a + z.1 - 1, b + z.2), (0 : Fin 2)) =
      (vertexEquiv L (a - 1, b) + vertexEquiv L z, 0)
    rw [← vertexEquiv_add']
    exact congrArg (fun u ↦ (vertexEquiv L u, (0 : Fin 2)))
      (Prod.ext (sub_add_eq_add_sub _ _ _).symm rfl)

/-- The signs of the couplings of the dual model for a translated configuration. -/
theorem dualSigns_comp_translation (j : 𝒞) (z : ZMod L × ZMod L) :
    dualSigns (j ∘ linkTranslation z) = dualSigns j ∘ dualTranslation z := funext fun e ↦ by
  obtain ⟨e, rfl⟩ := dualLinkEquiv.surjective e
  rw [Function.comp_apply, ← dualLinkEquiv_translation, dualSigns, dualSigns,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Function.comp_apply]

/-- **The translate of a state whose means are those of Ising models with signs.** -/
theorem HasSignedMeans.translate {κ b : ℝ} (hb : 0 < b) {s : ZMod L × ZMod L → ℤˣ} {ψ : 𝓗}
    (h : HasSignedMeans L κ b s ψ) (z : ZMod L × ZMod L) :
    HasSignedMeans L κ b (fun v ↦ s (v + z)) (LGT.Z2.translate z ψ) := by
  obtain ⟨j, p, hj, hp, hp1, H⟩ := h.means
  refine ⟨translate_mem_chargeSpace h.mem z, ?_, fun w ↦ j w ∘ linkTranslation z, p,
    fun w v ↦ by rw [linkCharacter_comp_translation, hj], hp, hp1, fun G F S hG ↦ ?_⟩
  · have h1 := h.norm_eq
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_torusState] at h1 ⊢
    rw [stateInner_translate, h1]
  · rw [localProduct_translate, stateInner_translate, H _ _ (S.map (Equiv.addRight z).toEmbedding)
      fun g ↦ ?_]
    · refine sum_congr rfl fun w _ ↦ congrArg _ ?_
      have h1 : dualVertices (S.map (Equiv.addRight z).toEmbedding) =
          (dualVertices S).map (Equiv.addRight (vertexEquiv L z)).toEmbedding := by
        rw [dualVertices, dualVertices, Finset.map_map, Finset.map_map]
        exact congrArg (fun f ↦ S.map f) (Function.Embedding.ext fun p ↦ vertexEquiv_add' p z)
      have h2 : dualLinks (F.map (linkTranslation z).toEmbedding) =
          (dualLinks F).map (dualTranslation z).toEmbedding := by
        rw [dualLinks, dualLinks, Finset.map_map, Finset.map_map]
        exact congrArg (fun f ↦ F.map f)
          (Function.Embedding.ext fun e ↦ dualLinkEquiv_translation z e)
      rw [h1, h2, dualSigns_comp_translation]
      exact (signedLoopMean_comp (src := torusSrc) (dst := torusDst)
        (Equiv.addRight (vertexEquiv L z)) (dualTranslation z) (fun e ↦ rfl)
        (fun e ↦ add_right_comm _ _ _) (dualSigns (j w)) κ hb _ _).symm
    · rw [prod_map, prod_map]
      refine (hG (g ∘ linkTranslation z)).trans (prod_congr rfl fun p _ ↦ ?_)
      exact plaquetteSign_comp_translation g z p

variable (L) in
/-- **A lowest state in one class of the states with the static charges `s`**, of norm one, with the
energy `E`. -/
structure IsLowestClassState (κ b J : ℝ) (s : ZMod L × ZMod L → ℤˣ) (w : ℤˣ × ℤˣ) (E : ℝ)
    (ψ : 𝓗) : Prop where
  /-- The charges and the class. -/
  mem : ψ ∈ chargeClass L s w
  /-- The norm. -/
  norm_eq : ‖torusState L ψ‖ = 1
  /-- The energy. -/
  energy : twoFieldHamiltonian L κ b J (0 : ℝ) ψ = (E : ℂ) • ψ
  /-- The energy is the lowest one. -/
  lowest : IsClassLowerBound L κ b J s w E

/-- For `b > 0` the means in a state of lowest energy in one class are those of an Ising model
with signs of the couplings. -/
theorem IsLowestClassState.hasSignedMeans {κ b J E : ℝ} (hb : 0 < b) {s : ZMod L × ZMod L → ℤˣ}
    {w : ℤˣ × ℤˣ} {ψ : 𝓗} (h : IsLowestClassState L κ b J s w E ψ) :
    HasSignedMeans L κ b s ψ := by
  have h0 : ψ ≠ 0 := fun h0 ↦ by
    have h1 := h.norm_eq
    rw [h0, torusState, show linkFun (0 : 𝓗) = 0 from map_zero linkFunHom, map_zero,
      norm_zero] at h1
    exact zero_ne_one h1
  have hmem := (Submodule.mem_inf.1 h.mem).1
  obtain ⟨j, h1, h2⟩ := exists_linkSigns (prod_eq_one_of_mem_chargeSpace hmem h0) w
  refine ⟨hmem, h.norm_eq, fun _ ↦ j, fun u ↦ if u = 1 then 1 else 0, fun _ ↦ h1,
    fun u ↦ by dsimp only; split_ifs <;> norm_num, by simp, fun G F S hG ↦ ?_⟩
  rw [(stateInner_localProduct_of_mem_chargeClass hb h1 h2 h.lowest h.mem h.energy hG).2,
    ← inner_torusState, inner_self_eq_norm_sq_to_K, h.norm_eq, ← sum_mul]
  have h3 : ∑ u : ℤˣ × ℤˣ, (((if u = 1 then 1 else 0 : ℝ)) : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, sum_ite_eq' univ (1 : ℤˣ × ℤˣ), ite_eq_left (mem_univ _),
      Complex.ofReal_one]
  rw [h3]
  simp

/-- The translation of the links of the plane. -/
def planeTranslation (z : ℤ × ℤ) : 𝔼 ↪ 𝔼 :=
  ((Equiv.addRight z).prodCongr (Equiv.refl Bool)).toEmbedding

theorem planeTranslation_apply (z v : ℤ × ℤ) (i : Bool) :
    planeTranslation z (v, i) = (v + z, i) := rfl

/-- **The translation of the products near the origin.** If the sets `G` and `F` of links of the
plane start in the box of size `r` and the torus is large compared with `|z| + r`, the mean of
their product in `T_z ψ` is the mean in `ψ` of the product for the sets translated by `z`. -/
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

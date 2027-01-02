/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Ampliation
import LGTLean.Reduction.ConfigLimitState

/-!
# Operators of a finite system as operators on more sites

Let `η : E ↪ 𝔼` place the sites of a system among the sites `𝔼`, which may be infinite. The states
of a site are indexed by any set `κ`. An operator `T` on `ℓ²(E → κ)` gives the operator `T ⊗ 1` on
`ℓ²(𝔼 → κ)` (`ManyBody.placeOp`), by `ManyBody.ampliation`.

* `ManyBody.placeOp_ketL2_apply`: its matrix elements.
* `ManyBody.placeOp_mem_region`: it is an operator on the sites of the image of `η`.
* `ManyBody.placeOp_trans`: placing in two steps is placing in one step.
* `ManyBody.placeOp_placeState`: on the states of the system, with a fixed state on the other sites,
  it acts as `T`.
* `ManyBody.placeOp_subtype`: for a finite set of sites it is `ManyBody.ampliation`, and every
  operator on these sites is of this form (`ManyBody.exists_placeOp_eq`).
* `ManyBody.relabelOperator_placeOp`: a permutation of the sites `𝔼` changes the place only.
-/

open LGT LGT.FluxTail
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

variable {E E' 𝔼 κ : Type*}

open scoped Classical in
variable (κ) in
/-- A configuration as a pair: the states of the sites that are not in the image of `η`, and the
configuration of the system. -/
def placeSplit (η : E ↪ 𝔼) : (𝔼 → κ) ≃ ({s // s ∉ Set.range η} → κ) × (E → κ) :=
  ((Equiv.piEquivPiSubtypeProd (· ∈ Set.range η) fun _ ↦ κ).trans (Equiv.prodComm _ _)).trans
    (.prodCongr (.refl _) ((Equiv.ofInjective η η.injective).arrowCongr (.refl κ)).symm)

theorem placeSplit_apply (η : E ↪ 𝔼) (x : 𝔼 → κ) :
    placeSplit κ η x = (fun s : {s // s ∉ Set.range η} ↦ x s, x ∘ η) := rfl

/-- **The operator `T ⊗ 1`** for a system placed by `η`. -/
def placeOp (η : E ↪ 𝔼) :
    (ConfigL2 E κ →L[ℂ] ConfigL2 E κ) →⋆ₐ[ℂ] (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :=
  ampliation (placeSplit κ η)

open scoped Classical in
/-- **The matrix elements** of a placed operator. -/
theorem placeOp_ketL2_apply (η : E ↪ 𝔼) (T : ConfigL2 E κ →L[ℂ] ConfigL2 E κ) (x y : 𝔼 → κ) :
    placeOp η T (ketL2 y) x =
      if ∀ s ∉ Set.range η, x s = y s then T (ketL2 (y ∘ η)) (x ∘ η) else 0 := by
  have h1 : placeOp η T (ketL2 y) x =
      T (sliceL2 (placeSplit κ η) (fun s ↦ x s) (ketL2 y)) (x ∘ η) := by
    have h2 := ampliation_apply (placeSplit κ η) T (ketL2 y) (x ∘ η) fun s ↦ x s
    rw [← placeSplit_apply, Equiv.symm_apply_apply] at h2
    exact h2
  have h3 : y = (placeSplit κ η).symm (fun s : {s // s ∉ Set.range η} ↦ y s, y ∘ η) := by
    rw [← placeSplit_apply, Equiv.symm_apply_apply]
  rw [h1]
  conv_lhs => rw [h3]
  split_ifs with h
  · have h4 : (fun s : {s // s ∉ Set.range η} ↦ x s) =
        fun s : {s // s ∉ Set.range η} ↦ y s := funext fun s ↦ h s s.property
    rw [h4, sliceL2_ketL2_self]
  · rw [sliceL2_ketL2_of_ne, map_zero]
    · rfl
    · intro h4
      refine h fun s hs ↦ ?_
      exact congrFun h4 ⟨s, hs⟩

theorem placeOp_ketL2_of_ne (η : E ↪ 𝔼) (T : ConfigL2 E κ →L[ℂ] ConfigL2 E κ) {x y : 𝔼 → κ} {s : 𝔼}
    (hs : s ∉ Set.range η) (h : x s ≠ y s) : placeOp η T (ketL2 y) x = 0 := by
  classical
  rw [placeOp_ketL2_apply]
  exact ite_eq_right fun h1 ↦ h (h1 s hs)

/-- An operator with the same matrix elements is the placed operator. -/
theorem eq_placeOp {η : E ↪ 𝔼} {T : ConfigL2 E κ →L[ℂ] ConfigL2 E κ}
    {T' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (h1 : ∀ x y, (∀ s ∉ Set.range η, x s = y s) → T' (ketL2 y) x = T (ketL2 (y ∘ η)) (x ∘ η))
    (h2 : ∀ x y, ∀ s ∉ Set.range η, x s ≠ y s → T' (ketL2 y) x = 0) : T' = placeOp η T := by
  classical
  refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
  rw [placeOp_ketL2_apply]
  split_ifs with h
  · exact h1 x y h
  · push Not at h
    obtain ⟨s, hs, hne⟩ := h
    exact h2 x y s hs hne

theorem norm_placeOp_le (η : E ↪ 𝔼) (T : ConfigL2 E κ →L[ℂ] ConfigL2 E κ) :
    ‖placeOp η T‖ ≤ ‖T‖ := NonUnitalStarAlgHom.norm_apply_le (placeOp η) T

/-- **A placed operator is local.** -/
theorem placeOp_mem_region [Fintype E] (η : E ↪ 𝔼) (T : ConfigL2 E κ →L[ℂ] ConfigL2 E κ) :
    placeOp η T ∈ (configNet 𝔼 κ).region (Finset.univ.map η) := by
  have hη : ∀ s, s ∈ Finset.univ.map η ↔ s ∈ Set.range η := by simp
  refine mem_configNet_region_iff.2 ⟨fun x y ⟨s, hs, hne⟩ ↦
    placeOp_ketL2_of_ne η T (by rwa [← hη]) hne, fun x y x' y' hx hy hxy hxy' ↦ ?_⟩
  classical
  rw [placeOp_ketL2_apply, placeOp_ketL2_apply,
    ite_eq_left fun s hs ↦ hxy s (by rwa [hη]), ite_eq_left fun s hs ↦ hxy' s (by rwa [hη])]
  have h1 : ∀ e, η e ∈ Finset.univ.map η := fun e ↦ (hη _).2 ⟨e, rfl⟩
  rw [show y ∘ η = y' ∘ η from funext fun e ↦ hy _ (h1 e),
    show x ∘ η = x' ∘ η from funext fun e ↦ hx _ (h1 e)]

/-- **Placing in two steps.** -/
theorem placeOp_trans (η : E ↪ E') (η' : E' ↪ 𝔼) (T : ConfigL2 E κ →L[ℂ] ConfigL2 E κ) :
    placeOp (η.trans η') T = placeOp η' (placeOp η T) := by
  refine (eq_placeOp (fun x y h ↦ ?_) fun x y s hs hne ↦ ?_).symm
  · rw [placeOp_ketL2_apply, ite_eq_left fun s hs ↦ h s fun ⟨e, he⟩ ↦ hs ⟨η e, he⟩,
      placeOp_ketL2_apply, ite_eq_left]
    · rfl
    · exact fun e he ↦ h _ fun ⟨e', he'⟩ ↦ he ⟨e', η'.injective he'⟩
  · by_cases hs' : s ∈ Set.range η'
    · obtain ⟨e, rfl⟩ := hs'
      classical
      rw [placeOp_ketL2_apply]
      split_ifs
      · exact placeOp_ketL2_of_ne η T (fun ⟨e', he'⟩ ↦ hs ⟨e', congrArg η' he'⟩) hne
      · rfl
    · exact placeOp_ketL2_of_ne η' _ hs' hne

/-- **The action on the states of the system**, with the state `o` on the other sites. -/
theorem placeOp_placeState (o : κ) (η : E ↪ 𝔼) (T : ConfigL2 E κ →L[ℂ] ConfigL2 E κ)
    (ψ : ConfigL2 E κ) : placeOp η T (placeState o η ψ) = placeState o η (T ψ) := by
  have h1 : placeOp η T ∘L (placeState o η).toContinuousLinearMap =
      (placeState o η).toContinuousLinearMap ∘L T := by
    refine ext_ketL2 fun z ↦ lp.ext (funext fun x ↦ ?_)
    change placeOp η T (embedL2 _ (ketL2 z)) x = embedL2 (placeConfig o η) (T (ketL2 z)) x
    have hz : placeConfig o η z ∘ η = z := funext fun e ↦ placeConfig_apply o η z e
    rw [embedL2_ketL2]
    by_cases hx : ∃ a, placeConfig o η a = x
    · obtain ⟨a, rfl⟩ := hx
      classical
      rw [embedL2_apply_map, placeOp_ketL2_apply, ite_eq_left fun s hs ↦ by
        rw [placeConfig_of_notMem o η _ hs, placeConfig_of_notMem o η _ hs], hz,
        show placeConfig o η a ∘ η = a from funext fun e ↦ placeConfig_apply o η a e]
    · push Not at hx
      rw [embedL2_apply_of_notMem _ _ hx]
      have h2 : ∃ s ∉ Set.range η, x s ≠ o := by
        by_contra! h3
        refine hx (x ∘ η) (funext fun s ↦ ?_)
        by_cases hs : s ∈ Set.range η
        · obtain ⟨e, rfl⟩ := hs
          exact placeConfig_apply o η _ e
        · rw [placeConfig_of_notMem o η _ hs, h3 s hs]
      obtain ⟨s, hs, hne⟩ := h2
      exact placeOp_ketL2_of_ne η T hs (by rwa [placeConfig_of_notMem o η _ hs])
  exact congrArg (fun S : ConfigL2 E κ →L[ℂ] ConfigL2 𝔼 κ ↦ S ψ) h1

/-- **The mean of a placed operator** in a state of the system. -/
theorem inner_placeOp_placeState (o : κ) (η : E ↪ 𝔼) (T : ConfigL2 E κ →L[ℂ] ConfigL2 E κ)
    (ψ : ConfigL2 E κ) :
    ⟪placeState o η ψ, placeOp η T (placeState o η ψ)⟫_ℂ = ⟪ψ, T ψ⟫_ℂ := by
  rw [placeOp_placeState, LinearIsometry.inner_map_map]

/-- Placing a state in two steps. -/
theorem placeState_trans (o : κ) (η : E ↪ E') (η' : E' ↪ 𝔼) (ψ : ConfigL2 E κ) :
    placeState o (η.trans η') ψ = placeState o η' (placeState o η ψ) := by
  have h1 : placeConfig o (η.trans η') = (placeConfig o η).trans (placeConfig o η') :=
    Function.Embedding.ext fun x ↦ funext fun s ↦ by
      change placeConfig o (η.trans η') x s = placeConfig o η' (placeConfig o η x) s
      by_cases hs : s ∈ Set.range η'
      · obtain ⟨e, rfl⟩ := hs
        rw [placeConfig_apply]
        by_cases he : e ∈ Set.range η
        · obtain ⟨e, rfl⟩ := he
          rw [placeConfig_apply]
          exact placeConfig_apply o (η.trans η') x e
        · rw [placeConfig_of_notMem o η _ he, placeConfig_of_notMem]
          exact fun ⟨e', he'⟩ ↦ he ⟨e', η'.injective he'⟩
      · rw [placeConfig_of_notMem o η' _ hs, placeConfig_of_notMem]
        exact fun ⟨e', he'⟩ ↦ hs ⟨η e', he'⟩
  rw [placeState, h1]
  exact (embedL2_trans _ _ ψ).symm

/-- A placed operator after a permutation of the sites. -/
theorem relabelOperator_placeOp (σ : Equiv.Perm 𝔼) (η : E ↪ 𝔼)
    (T : ConfigL2 E κ →L[ℂ] ConfigL2 E κ) :
    relabelOperator σ (placeOp η T) = placeOp (η.trans σ.toEmbedding) T := by
  refine eq_placeOp (fun x y h ↦ ?_) fun x y s hs hne ↦ ?_
  · classical
    rw [relabelOperator_ketL2_apply, placeOp_ketL2_apply, ite_eq_left]
    · rfl
    · exact fun s hs ↦ h _ fun ⟨e, he⟩ ↦ hs ⟨e, σ.injective he⟩
  · rw [relabelOperator_ketL2_apply]
    refine placeOp_ketL2_of_ne η T (s := σ.symm s) (fun ⟨e, he⟩ ↦ hs ⟨e, ?_⟩) (by simpa using hne)
    change σ (η e) = s
    rw [he, Equiv.apply_symm_apply]

/-- For a finite set of sites this is the operator `T ⊗ 1` of `ManyBody.configSplit`. -/
theorem placeOp_subtype [DecidableEq 𝔼] (B : Finset 𝔼)
    (T : ConfigL2 {e // e ∈ B} κ →L[ℂ] ConfigL2 {e // e ∈ B} κ) :
    placeOp (.subtype (· ∈ B)) T = ampliation (configSplit κ B) T := by
  have hr : ∀ s, s ∉ Set.range (Function.Embedding.subtype (· ∈ B)) ↔ s ∉ B := by simp
  have hm := mem_configNet_region_iff.1 (ampliation_mem_region B T)
  refine (eq_placeOp (fun x y h ↦ ?_) fun x y s hs hne ↦ hm.1 x y ⟨s, (hr s).1 hs, hne⟩).symm
  have h1 : ∀ z : 𝔼 → κ, z =
      (configSplit κ B).symm (fun s : {e // e ∉ B} ↦ z s, fun s : {e // e ∈ B} ↦ z s) := fun z ↦
    ((configSplit κ B).symm_apply_apply z).symm
  have h2 : (fun s : {e // e ∉ B} ↦ x s) = fun s : {e // e ∉ B} ↦ y s :=
    funext fun s ↦ h s ((hr s).2 s.property)
  conv_lhs => rw [h1 x, h1 y, h2]
  rw [ampliation_apply, sliceL2_ketL2_self]
  rfl

/-- **Every operator on the sites of a finite set is a placed one.** -/
theorem exists_placeOp_eq [DecidableEq 𝔼] [Nonempty κ] {B : Finset 𝔼}
    {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hX : X ∈ (configNet 𝔼 κ).region B) :
    ∃ T, placeOp (.subtype (· ∈ B)) T = X := by
  obtain ⟨T, hT⟩ := exists_ampliation_eq hX
  exact ⟨T, (placeOp_subtype B T).trans hT⟩

end ManyBody

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PartSymmetry
import LGTLean.Net.SeparatorThermal
import LGTLean.Reduction.InvariantSectors
import LGTLean.Reduction.ThermalAreaLaw

/-!
# The thermal area law on the invariant states of a finite set of sites

The sites `s` of a finite system have any set `κ` of states, and `H = ∑_s u_s + ∑_p T_p` with
energies `u_s ≥ 0` of the sites, not bounded, and bounded operators `T_p`. Let `𝒰` be a set of
unitary operators, for example the gauge transformations, and let `ρ` be the Gibbs state of `H` on
the vectors `Φ` with `U Φ = Φ` for all `U ∈ 𝒰`.

**Theorem** (`LGT.IsThermalFamily.siteEntropy_add_le_of_symmetry`). Let `B` be a set of sites and
`F ⊆ B`. Let every `U ∈ 𝒰` be an operator on `B`, or a product of a unitary operator on `F` and one
on `Bᶜ`. Then

`S(ρ_B) + S(ρ_{Bᶜ}) ≤ S(ρ) + 2 β ∑_{p ∈ C} ‖T_p‖ + 2 S(ρ_F)`,

where `C` contains every `p` for which `T_p` is not an operator on `B` or on `Bᶜ`. For a gauge
theory `B` consists of the vertices of a region and all links that touch it, and `F` of the links
from the region to the other vertices. A gauge transformation at another vertex acts on `B` only
through the links of `F`.

It is assumed that every `U` conserves the energies `u_s` of the sites, and that a site has finitely
many states below every energy.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody
open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace LGT

/-! ### Operators on products -/

section Product

variable {X Y Z X₀ F : Type*} (e : Z ≃ Y × X)

theorem ampliation_tensorL2 (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (v : ℓ²(Y, ℂ)) (u : ℓ²(X, ℂ)) :
    ampliation e O (tensorL2 e v u) = tensorL2 e v (O u) := by
  refine ext_sliceL2 e fun y ↦ ?_
  rw [sliceL2_ampliation, sliceL2_tensorL2, sliceL2_tensorL2, map_smul]

theorem ampliation_swap_tensorL2 (O : ℓ²(Y, ℂ) →L[ℂ] ℓ²(Y, ℂ)) (v : ℓ²(Y, ℂ)) (u : ℓ²(X, ℂ)) :
    ampliation (e.trans (Equiv.prodComm Y X)) O (tensorL2 e v u) = tensorL2 e (O v) u := by
  rw [tensorL2_swap, ampliation_tensorL2, ← tensorL2_swap]

theorem tensorL2_ketL2 (y : Y) (x : X) :
    tensorL2 e (ketL2 y) (ketL2 x) = ketL2 (e.symm (y, x)) := by
  classical
  refine ext_sliceL2 e fun y' ↦ ?_
  rw [sliceL2_tensorL2, ketL2_apply]
  by_cases h : y' = y
  · subst h
    rw [ite_eq_left rfl, one_smul, sliceL2_ketL2_self]
  · rw [ite_eq_right h, zero_smul, sliceL2_ketL2_of_ne e x h]

/-- The matrix elements of a product of an operator on `X` and one on `Y`. -/
theorem ampliation_mul_ampliation_ketL2 (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))
    (O' : ℓ²(Y, ℂ) →L[ℂ] ℓ²(Y, ℂ)) (y y' : Y) (x x' : X) :
    (ampliation e O * ampliation (e.trans (Equiv.prodComm Y X)) O') (ketL2 (e.symm (y', x')))
      (e.symm (y, x)) = O' (ketL2 y') y * O (ketL2 x') x := by
  rw [mul_apply_eq_comp, ← tensorL2_ketL2, ampliation_swap_tensorL2, ampliation_tensorL2,
    tensorL2_apply, e.apply_symm_apply]

theorem commute_ampliation_swap (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (O' : ℓ²(Y, ℂ) →L[ℂ] ℓ²(Y, ℂ)) :
    Commute (ampliation e O) (ampliation (e.trans (Equiv.prodComm Y X)) O') := by
  refine ext_ketL2 fun z ↦ ?_
  obtain ⟨⟨y, x⟩, rfl⟩ := e.symm.surjective z
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← tensorL2_ketL2, ampliation_swap_tensorL2,
    ampliation_tensorL2, ampliation_tensorL2, ampliation_swap_tensorL2]

/-- An operator on a part of a part. -/
theorem ampliation_separatorSplit (eF : X ≃ X₀ × F) (h : ℓ²(F, ℂ) →L[ℂ] ℓ²(F, ℂ)) :
    ampliation (separatorSplit e eF) h = ampliation e (ampliation eF h) := by
  refine ContinuousLinearMap.ext fun f ↦ ext_sliceL2 (separatorSplit e eF) fun ⟨y, x⟩ ↦ ?_
  have h1 : ∀ f : ℓ²(Z, ℂ), sliceL2 (separatorSplit e eF) (y, x) f =
      sliceL2 eF x (sliceL2 e y f) := fun f ↦ rfl
  rw [sliceL2_ampliation, h1, h1, sliceL2_ampliation, sliceL2_ampliation]

/-- An operator on `F` acts on the functions with a fixed configuration of `X₀`. -/
theorem ampliation_embedL2_slice (eF : X ≃ X₀ × F) (h : ℓ²(F, ℂ) →L[ℂ] ℓ²(F, ℂ)) (x : X₀)
    (j : F ↪ X) (hj : ∀ f, j f = eF.symm (x, f)) (f : ℓ²(F, ℂ)) :
    ampliation eF h (embedL2 j f) = embedL2 j (h f) := by
  classical
  have h1 : ∀ (f : ℓ²(F, ℂ)) x', sliceL2 eF x' (embedL2 j f) = if x' = x then f else 0 := by
    intro f x'
    ext w
    rw [sliceL2_apply]
    split_ifs with hx
    · subst hx
      rw [← hj, embedL2_apply_map]
    · refine embedL2_apply_of_notMem j f fun w' hw ↦ hx ?_
      rw [hj] at hw
      exact (congrArg Prod.fst (eF.symm.injective hw)).symm
  refine ext_sliceL2 eF fun x' ↦ ?_
  rw [sliceL2_ampliation, h1, h1]
  split_ifs
  · rfl
  · exact map_zero h

/-- `U ⊕ V̄` acts through `F` on the configurations of `X₀ × F` if `U` does. -/
theorem partSymmetry_separatorEmb (eF : X ≃ X₀ × F) (U : ℓ²(F, ℂ) →L[ℂ] ℓ²(F, ℂ))
    (V : ℓ²(Y, ℂ) →L[ℂ] ℓ²(Y, ℂ)) (x : X₀) (f : ℓ²(F, ℂ)) :
    partSymmetry (ampliation eF U) V (embedL2 (separatorEmb eF x) f) =
      embedL2 (separatorEmb eF x) (U f) := by
  set j : F ↪ X := ⟨fun f ↦ eF.symm (x, f), fun f f' h ↦ by simpa using h⟩ with hj
  have h1 : separatorEmb (Y := Y) eF x = j.trans Function.Embedding.inl := rfl
  have h2 : ∀ f, embedL2 (separatorEmb (Y := Y) eF x) f = inlL2 (embedL2 j f) := fun f ↦ by
    rw [h1, embedL2_trans]
  rw [h2, h2, ← ampliation_embedL2_slice eF U x j (fun _ ↦ rfl)]
  ext (x' | y')
  · have h4 : ∀ w : ℓ²(X, ℂ), fstL2 (inlL2 (Y := Y) w) = w :=
      adjoint_isometry_apply_self (inlL2 (X := X) (Y := Y))
    rw [partSymmetry_apply_inl, h4, inlL2_apply_inl]
  · have h3 : ∀ w, sndL2 (inlL2 w : ℓ²(X ⊕ Y, ℂ)) = 0 := fun w ↦ by
      ext y
      rw [sndL2_apply, inlL2_apply_inr]
      rfl
    rw [partSymmetry_apply_inr, inlL2_apply_inr, h3, map_zero]
    rfl

/-- A factor of a unitary operator that comes with the identity is unitary. -/
theorem mem_unitary_of_ampliation [Nonempty Y] {O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (h : ampliation e O ∈ unitary (ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ))) :
    O ∈ unitary (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) := by
  rw [Unitary.mem_iff] at h ⊢
  rw [← map_star, ← map_mul, ← map_mul] at h
  exact ⟨ampliation_injective e (h.1.trans (map_one _).symm),
    ampliation_injective e (h.2.trans (map_one _).symm)⟩

/-- A unitary operator has a matrix element that is not zero. -/
theorem exists_matrix_ne_zero [Nonempty X] {O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (h : O ∈ unitary (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) : ∃ x x', O (ketL2 x') x ≠ 0 := by
  by_contra! h0
  obtain ⟨x⟩ := ‹Nonempty X›
  have h1 : O (ketL2 x) = 0 := lp.ext (funext fun y ↦ h0 y x)
  have h2 := ContinuousLinearMap.norm_map_of_mem_unitary h (ketL2 x)
  rw [h1, norm_zero, orthonormal_ketL2.1 x] at h2
  exact zero_ne_one h2

end Product

/-! ### Existence of the sectors -/

/-- **The sectors exist if the symmetry conserves a function that takes every value finitely
often.** -/
theorem exists_isSymmetrySectors_of_levels {X : Type*} {I : Type}
    {𝒢 : Set (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} (h𝒢 : ∀ g ∈ 𝒢, star g ∈ 𝒢) (f : X → I)
    (hf : ∀ i, {a | f a = i}.Finite)
    (hcons : ∀ g ∈ 𝒢, ∀ x y, f x ≠ f y → g (ketL2 y) x = 0) :
    ∃ (K : Type) (d : K → ℕ) (M : K → Type)
      (J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] ℓ²(X, ℂ)), IsSymmetrySectors 𝒢 J := by
  classical
  have := finiteDimensional_levelSpace hf
  refine exists_isSymmetrySectors_of_invariant h𝒢 (V := levelSpace f)
    (fun i g hg x hx ↦ ?_) (fun i j h ↦ levelSpace_isOrtho h) fun x hx ↦ ?_
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      refine Submodule.starProjection_eq_self_iff.1 ?_
      ext x
      rw [starProjection_levelSpace_apply]
      split_ifs with h
      · rfl
      · exact (hcons g hg x y fun h' ↦ h (h'.trans hy)).symm
    | zero => rw [map_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu
  · ext a
    rw [← inner_ketL2]
    exact (Submodule.mem_orthogonal _ _).1 (hx (f a)) _ (ketL2_mem_levelSpace a)

/-- **The sectors of a symmetry of two parts exist** if it conserves a function on each part that
takes every value finitely often. -/
theorem exists_isSymmetrySectors_of_parts {X Y : Type*}
    {𝒢 : Set (ℓ²(X ⊕ Y, ℂ) →L[ℂ] ℓ²(X ⊕ Y, ℂ))} (h𝒢 : ∀ g ∈ 𝒢, star g ∈ 𝒢) (f : X → ℝ) (f' : Y → ℝ)
    (hf : ∀ r, {x | f x = r}.Finite) (hf' : ∀ r, {y | f' y = r}.Finite)
    (hcons : ∀ g ∈ 𝒢, ∃ U V, g = partSymmetry U V ∧
      (∀ x x', f x ≠ f x' → U (ketL2 x') x = 0) ∧ ∀ y y', f' y ≠ f' y' → V (ketL2 y') y = 0) :
    ∃ (K : Type) (d : K → ℕ) (M : K → Type)
      (J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] ℓ²(X ⊕ Y, ℂ)), IsSymmetrySectors 𝒢 J := by
  classical
  refine exists_isSymmetrySectors_of_levels h𝒢 (Sum.map f f') ?_ ?_
  · rintro (r | r)
    · refine ((hf r).image Sum.inl).subset ?_
      rintro (x | y) hx
      · exact ⟨x, Sum.inl_injective hx, rfl⟩
      · exact (Sum.inr_ne_inl hx).elim
    · refine ((hf' r).image Sum.inr).subset ?_
      rintro (x | y) hx
      · exact (Sum.inl_ne_inr hx).elim
      · exact ⟨y, Sum.inr_injective hx, rfl⟩
  · intro g hg a b hab
    obtain ⟨U, V, rfl, hU, hV⟩ := hcons g hg
    rcases a with x | y <;> rcases b with x' | y'
    · have h1 : fstL2 (ketL2 (Sum.inl x' : X ⊕ Y)) = ketL2 x' := by
        ext w
        rw [fstL2_apply, ketL2_apply, ketL2_apply]
        simp
      rw [partSymmetry_apply_inl, h1]
      exact hU x x' fun h ↦ hab (congrArg Sum.inl h)
    · have h1 : fstL2 (ketL2 (Sum.inr y' : X ⊕ Y)) = 0 := by
        ext w
        rw [fstL2_apply, ketL2_apply]
        simp
      rw [partSymmetry_apply_inl, h1, map_zero]
      rfl
    · rw [partSymmetry_apply_inr, sndL2_ketL2_inl, map_zero]
      rfl
    · have h5 : star (ketL2 y' : ℓ²(Y, ℂ)) = ketL2 y' := by
        ext w
        change star (ketL2 y' w) = _
        rw [ketL2_apply]
        split_ifs <;> simp
      rw [partSymmetry_apply_inr, sndL2_ketL2_inr, conjOp_apply, h5]
      change star (V (ketL2 y') y) = 0
      rw [hV y y' fun h ↦ hab (congrArg Sum.inr h), star_zero]

/-! ### The statement for sites -/

section Sites

variable {E κ η P : Type*} [Fintype E] [DecidableEq E]

/-- The configurations of `B`, with those of `F` split off. -/
abbrev innerSplit (κ : Type*) (B F : Finset E) : ({e // e ∈ B} → κ) ≃
    ({e : {e // e ∈ B} // e ∉ F.subtype (· ∈ B)} → κ) × ({e // e ∈ F.subtype (· ∈ B)} → κ) :=
  configSplit κ (F.subtype (· ∈ B))

/-- Splitting off `F` from the whole system or from `B` is the same up to the names of the sites. -/
theorem exists_separatorSplit_eq {B F : Finset E} (hF : F ⊆ B) :
    ∃ h g, separatorSplit (configSplit κ B) (innerSplit κ B F) =
      (configSplit κ F).trans (Equiv.prodCongr h g) := by
  have hm : ∀ e : {e // e ∈ B}, e ∈ F.subtype (· ∈ B) ↔ e.val ∈ F := fun _ ↦ Finset.mem_subtype
  let g : ({e // e ∈ F} → κ) ≃ ({e // e ∈ F.subtype (· ∈ B)} → κ) :=
    { toFun := fun x e ↦ x ⟨e.val.val, (hm _).1 e.property⟩
      invFun := fun x e ↦ x ⟨⟨e.val, hF e.property⟩, (hm _).2 e.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let inv (y : ({e // e ∉ B} → κ) × ({e : {e // e ∈ B} // e ∉ F.subtype (· ∈ B)} → κ))
      (e : {e // e ∉ F}) : κ :=
    if h : e.val ∈ B then y.2 ⟨⟨e.val, h⟩, fun h' ↦ e.property ((hm _).1 h')⟩ else y.1 ⟨e.val, h⟩
  let h : ({e // e ∉ F} → κ) ≃
      ({e // e ∉ B} → κ) × ({e : {e // e ∈ B} // e ∉ F.subtype (· ∈ B)} → κ) :=
    { toFun := fun x ↦ (fun e ↦ x ⟨e.val, fun h ↦ e.property (hF h)⟩,
        fun e ↦ x ⟨e.val.val, fun h ↦ e.property ((hm _).2 h)⟩)
      invFun := inv
      left_inv := fun x ↦ by
        funext e
        change dite _ _ _ = _
        by_cases h : e.val ∈ B
        · rw [dite_eq_left h]
        · rw [dite_eq_right h]
      right_inv := fun ⟨y, y'⟩ ↦ by
        refine Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_)
        · exact dite_eq_right e.property
        · exact dite_eq_left e.val.property }
  refine ⟨h, g, Equiv.ext fun k ↦ Prod.ext (Prod.ext ?_ ?_) ?_⟩
  · exact funext fun _ ↦ rfl
  · exact funext fun _ ↦ rfl
  · exact funext fun _ ↦ rfl

theorem exists_ampliation_inner [Nonempty (E → κ)] {B F : Finset E} (hF : F ⊆ B)
    {U : ConfigL2 E κ →L[ℂ] ConfigL2 E κ} (hU : U ∈ (configNet E κ).region F)
    (hU' : U ∈ unitary (ConfigL2 E κ →L[ℂ] ConfigL2 E κ)) :
    ∃ O, ampliation (innerSplit κ B F) O ∈ unitary _ ∧
      ampliation (configSplit κ B) (ampliation (innerSplit κ B F) O) = U := by
  have hneY : Nonempty ({e // e ∉ B} → κ) := ‹Nonempty (E → κ)›.map fun x e ↦ x e
  obtain ⟨O, rfl⟩ := exists_ampliation_eq hU
  obtain ⟨h, g, hg⟩ := exists_separatorSplit_eq (κ := κ) hF
  have h3 : ampliation (configSplit κ B) (ampliation (innerSplit κ B F) (relabelOp g O)) =
      ampliation (configSplit κ F) O := by
    rw [← ampliation_separatorSplit, hg, ampliation_relabelOp]
  rw [← h3] at hU'
  exact ⟨_, mem_unitary_of_ampliation _ hU', h3⟩

theorem exists_ampliation_outer [Nonempty (E → κ)] {B : Finset E}
    {U : ConfigL2 E κ →L[ℂ] ConfigL2 E κ} (hU : U ∈ (configNet E κ).region Bᶜ)
    (hU' : U ∈ unitary (ConfigL2 E κ →L[ℂ] ConfigL2 E κ)) :
    ∃ O, O ∈ unitary _ ∧
      ampliation ((configSplit κ B).trans (Equiv.prodComm _ _)) O = U := by
  have hneY : Nonempty ({e // e ∈ B} → κ) := ‹Nonempty (E → κ)›.map fun x e ↦ x e
  obtain ⟨O, rfl⟩ := exists_ampliation_eq hU
  obtain ⟨f, g, hfg⟩ := configSplit_swap (κ := κ) B
  have h3 : ampliation ((configSplit κ B).trans (Equiv.prodComm _ _)) (relabelOp g O) =
      ampliation (configSplit κ Bᶜ) O := by
    rw [hfg, ampliation_relabelOp]
  rw [← h3] at hU'
  exact ⟨_, mem_unitary_of_ampliation _ hU', h3⟩

variable [Fintype P] [DecidableEq P] {u : E → κ → ℝ} {T : P → ConfigL2 E κ →L[ℂ] ConfigL2 E κ}
  {β : ℝ} {ψ : η → ConfigL2 E κ} {lam p : η → ℝ} {z : ℝ}
  {𝒰 : Set (ConfigL2 E κ →L[ℂ] ConfigL2 E κ)}

/-- **The thermal area law on the invariant states of a finite set of sites.** -/
theorem IsThermalFamily.siteEntropy_add_le_of_symmetry
    (h : IsThermalFamily (fun k ↦ ∑ e, u e (k e)) (∑ i, T i) β ψ lam p z)
    (hψ𝒰 : ∀ k, ∀ U ∈ 𝒰, U (ψ k) = ψ k)
    (hψ : ∀ Φ, (∀ U ∈ 𝒰, U Φ = Φ) → HasSum (fun k ↦ ‖⟪ψ k, Φ⟫_ℂ‖ ^ 2) (‖Φ‖ ^ 2))
    (hu : ∀ e k, 0 ≤ u e k) (hfin : ∀ e r, {k | u e k ≤ r}.Finite)
    (hcons : ∀ U ∈ 𝒰, ∀ x y e, u e (x e) ≠ u e (y e) → U (ketL2 y) x = 0)
    (hT : ∀ i, IsSelfAdjoint (T i)) (hβ : 0 < β) {B F : Finset E} (hFB : F ⊆ B)
    (hstar : ∀ U ∈ 𝒰, star U ∈ 𝒰)
    (hdec : ∀ U ∈ 𝒰, U ∈ (configNet E κ).region B ∨
      ∃ U₁ ∈ (configNet E κ).region F, U₁ ∈ unitary (ConfigL2 E κ →L[ℂ] ConfigL2 E κ) ∧
        ∃ U₂ ∈ (configNet E κ).region Bᶜ, U₂ ∈ unitary (ConfigL2 E κ →L[ℂ] ConfigL2 E κ) ∧
          U = U₁ * U₂)
    {C : Finset P}
    (hC : ∀ i ∉ C, T i ∈ (configNet E κ).region B ∨ T i ∈ (configNet E κ).region Bᶜ) :
    siteEntropy ψ p B + siteEntropy ψ p Bᶜ ≤
      ∑' k, ENNReal.ofReal (Real.negMulLog (p k)) +
        ENNReal.ofReal (2 * β * ∑ i ∈ C, ‖T i‖) + 2 * siteEntropy ψ p F := by
  classical
  have hne : Nonempty (E → κ) := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    have h1 : IsEmpty η := ⟨fun k ↦ by
      have h2 := h.orthonormal.1 k
      rw [show ψ k = 0 from lp.ext (funext fun x ↦ h0.elim x), norm_zero] at h2
      exact zero_ne_one h2⟩
    exact zero_ne_one (hasSum_empty.unique h.hasSum)
  have hneX : Nonempty ({e // e ∈ B} → κ) := hne.map fun x e ↦ x e
  have hneY : Nonempty ({e // e ∉ B} → κ) := hne.map fun x e ↦ x e
  have hneF : Nonempty ({e // e ∉ F} → κ) := hne.map fun x e ↦ x e
  obtain ⟨SX, SY, hTs⟩ := exists_split_terms B hC
  obtain ⟨f, g, hfg⟩ := configSplit_swap (κ := κ) B
  obtain ⟨h₂, g₂, hF⟩ := exists_separatorSplit_eq (κ := κ) hFB
  have hsa : IsSelfAdjoint (∑ i, T i) := isSelfAdjoint_sum _ fun i _ ↦ hT i
  rw [sum_energy_configSplit u B, hTs] at h
  rw [hTs] at hsa
  set e := configSplit κ B with he
  set e' := e.trans (Equiv.prodComm _ _) with he'
  set eF := innerSplit κ B F with heF
  -- the symmetry of the sum of the two parts
  let 𝒢 : Set (ℓ²(({e // e ∈ B} → κ) ⊕ ({e // e ∉ B} → κ), ℂ) →L[ℂ]
      ℓ²(({e // e ∈ B} → κ) ⊕ ({e // e ∉ B} → κ), ℂ)) :=
    {S | ∃ U V, ampliation eF U ∈ unitary _ ∧ V ∈ unitary _ ∧
      ampliation e (ampliation eF U) * ampliation e' V ∈ 𝒰 ∧ S = partSymmetry (ampliation eF U) V}
  let 𝓡 : Set (ℓ²({e // e ∈ B} → κ, ℂ) →L[ℂ] ℓ²({e // e ∈ B} → κ, ℂ)) :=
    {W | ampliation e W ∈ 𝒰}
  have h𝒢 : ∀ S ∈ 𝒢, star S ∈ 𝒢 := by
    rintro _ ⟨U, V, hU, hV, hUV, rfl⟩
    refine ⟨star U, star V, ?_, Unitary.star_mem hV, ?_, ?_⟩
    · rw [map_star]
      exact Unitary.star_mem hU
    · have h1 := hstar _ hUV
      rw [star_mul, ← map_star, ← map_star, ← (commute_ampliation_swap e _ _).eq,
        ← map_star (ampliation eF)] at h1
      exact h1
    · rw [star_partSymmetry, map_star]
  have hdec' : ∀ U ∈ 𝒰, (∃ W ∈ 𝓡, U = ampliation e W) ∨ ∃ U₁ V,
      ampliation eF U₁ ∈ unitary _ ∧ V ∈ unitary _ ∧
        U = ampliation e (ampliation eF U₁) * ampliation e' V := fun U hU ↦ by
    rcases hdec U hU with h1 | ⟨U₁, h1, h1', U₂, h2, h2', rfl⟩
    · obtain ⟨W, hW⟩ := exists_ampliation_eq h1
      exact .inl ⟨W, by change ampliation e W ∈ 𝒰; rwa [hW], hW.symm⟩
    · obtain ⟨O₁, h3, rfl⟩ := exists_ampliation_inner hFB h1 h1'
      obtain ⟨O₂, h4, rfl⟩ := exists_ampliation_outer h2 h2'
      exact .inr ⟨_, _, h3, h4, rfl⟩
  -- the invariant vectors
  have hiff : ∀ Φ, (∀ U ∈ 𝒰, U Φ = Φ) ↔ (∀ S ∈ 𝒢, Commute S (kernelOp e Φ)) ∧
      ∀ W ∈ 𝓡, ampliation e W Φ = Φ := fun Φ ↦ by
    refine ⟨fun h1 ↦ ⟨?_, fun W hW ↦ h1 _ hW⟩, fun ⟨h1, h2⟩ U hU ↦ ?_⟩
    · rintro _ ⟨U, V, hU, hV, hUV, rfl⟩
      exact (commute_partSymmetry_iff e hU hV Φ).2 (h1 _ hUV)
    · rcases hdec' U hU with ⟨W, hW, rfl⟩ | ⟨U₁, V, h3, h4, rfl⟩
      · exact h2 W hW
      · exact (commute_partSymmetry_iff e h3 h4 Φ).1 (h1 _ ⟨U₁, V, h3, h4, hU, rfl⟩)
  -- the sectors
  have key : ∀ {q : E → Prop} [Fintype {e // q e}] (r : ℝ),
      {x : {e // q e} → κ | ∑ i, u i.val (x i) = r}.Finite := fun {q} _ r ↦ by
    refine (Set.Finite.pi' fun i : {e // q e} ↦ hfin i.val r).subset fun x hx i ↦ ?_
    exact (Finset.single_le_sum (f := fun i : {e // q e} ↦ u i.val (x i))
      (fun i _ ↦ hu _ _) (Finset.mem_univ i)).trans_eq hx
  have hlevc : ∀ S ∈ 𝒢, ∃ U V, S = partSymmetry U V ∧
      (∀ x x', ∑ i, u i.val (x i) ≠ ∑ i, u i.val (x' i) → U (ketL2 x') x = 0) ∧
      ∀ y y', ∑ i, u i.val (y i) ≠ ∑ i, u i.val (y' i) → V (ketL2 y') y = 0 := by
    rintro _ ⟨U, V, hU, hV, hUV, rfl⟩
    refine ⟨_, V, rfl, fun x x' hx ↦ ?_, fun y y' hy ↦ ?_⟩
    · obtain ⟨y, y', h1⟩ := exists_matrix_ne_zero hV
      obtain ⟨i, hi⟩ : ∃ i, u i.val (x i) ≠ u i.val (x' i) := by
        by_contra! h1
        exact hx (Finset.sum_congr rfl fun i _ ↦ h1 i)
      have h3 := hcons _ hUV (e.symm (y, x)) (e.symm (y', x')) i.val (by
        rw [he, configSplit_symm_apply, configSplit_symm_apply]
        simpa [i.property] using hi)
      rw [ampliation_mul_ampliation_ketL2] at h3
      exact (mul_eq_zero.1 h3).resolve_left h1
    · obtain ⟨x, x', h1⟩ := exists_matrix_ne_zero hU
      obtain ⟨i, hi⟩ : ∃ i, u i.val (y i) ≠ u i.val (y' i) := by
        by_contra! h1
        exact hy (Finset.sum_congr rfl fun i _ ↦ h1 i)
      have h3 := hcons _ hUV (e.symm (y, x)) (e.symm (y', x')) i.val (by
        rw [he, configSplit_symm_apply, configSplit_symm_apply]
        simpa [i.property] using hi)
      rw [ampliation_mul_ampliation_ketL2] at h3
      exact (mul_eq_zero.1 h3).resolve_right h1
  obtain ⟨K, d, M, J, hJ⟩ := exists_isSymmetrySectors_of_parts h𝒢 _ _ key key hlevc
  have h1 := h.marginalEntropy_add_le_of_separator e eF (𝓡 := 𝓡)
    (uX := fun x ↦ ∑ i, u i.val (x i)) (uY := fun y ↦ ∑ i, u i.val (y i))
    (fun x ↦ Finset.sum_nonneg fun i _ ↦ hu _ _) (fun y ↦ Finset.sum_nonneg fun i _ ↦ hu _ _)
    hsa hβ h𝒢 hJ (fun k ↦ ((hiff _).1 (hψ𝒰 k)).1) (fun k ↦ ((hiff _).1 (hψ𝒰 k)).2)
    (fun Φ h1 h2 ↦ hψ Φ ((hiff Φ).2 ⟨h1, h2⟩)) (by
      rintro _ ⟨U, V, hU, hV, hUV, rfl⟩
      exact ⟨U, partSymmetry_separatorEmb eF U V⟩)
  rw [hF, marginalEntropy_relabel, ← he', hfg, marginalEntropy_relabel] at h1
  refine h1.trans (add_le_add (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)) le_rfl)
  gcongr
  exact norm_sum_le _ _

end Sites

end LGT

end

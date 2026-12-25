/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.InfiniteVolumeHamiltonian
import LGTLean.Reduction.ProductVacuum.SiteBasisChange

/-!
# The quasi-local algebra does not depend on the basis of a site

Let `W_B : ℓ²(𝔼 → κ) → ℓ²(𝔼 → κ')` change the basis of the states at the sites of the finite set `B`
(`ManyBody.siteBasisChange`). For an operator `X` on finitely many sites `W_B X W_B*` does not
depend on `B` for large `B`. Hence the limit in the norm

`Θ(X) = lim_B W_B X W_B*`

exists for every quasi-local `X` (`ManyBody.tendsto_quasiLocalBasisChange`), and `Θ` is an
isomorphism of the C*-algebras of the quasi-local operators (`ManyBody.quasiLocalBasisChange`),
which maps the operators on `A` onto the operators on `A`
(`ManyBody.quasiLocalBasisChange_mem_region_iff`). For an infinite set of sites `Θ` is not given by
a unitary.

This file mentions no gauge theory and belongs in QICLean, with `ManyBody.quasiLocalStarAlgebra`.
-/

open Filter LGT LGT.ProductVacuum Topology
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

/-- The operators on finitely many sites are dense in the quasi-local operators. -/
theorem dense_local_quasiLocalStarAlgebra {𝔼 κ : Type*} :
    Dense {X : quasiLocalStarAlgebra 𝔼 κ | ∃ A, X.val ∈ (configNet 𝔼 κ).region A} := fun X ↦ by
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  have h := X.property
  rw [mem_quasiLocalStarAlgebra, ← SetLike.mem_coe, LocalNet.coe_quasiLocal] at h
  obtain ⟨Y, hY, hXY⟩ := Metric.mem_closure_iff.1 h ε hε
  obtain ⟨B, hB⟩ := Set.mem_iUnion.1 hY
  exact ⟨⟨Y, LocalNet.region_le_quasiLocal _ B hB⟩, ⟨B, hB⟩, hXY⟩

variable {𝔼 κ κ' S : Type*} [AddCommGroup S] [Module ℂ S] {b : Module.Basis κ ℂ S}
  {b' : Module.Basis κ' ℂ S} (h : ∀ f f', basisInner b f f' = basisInner b' f f') (σ : κ ≃ κ')

theorem norm_conj_siteBasisChange (B : Finset 𝔼) (X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    ‖(siteBasisChange h σ B).conjStarAlgEquiv X‖ = ‖X‖ :=
  (StarAlgEquiv.isometry (siteBasisChange h σ B).conjStarAlgEquiv).norm_map_of_map_zero
    (map_zero _) X

/-- The limit of the conjugations with the changes of the basis. -/
theorem exists_tendsto_conj_siteBasisChange (X : quasiLocalStarAlgebra 𝔼 κ) :
    ∃ Y : quasiLocalStarAlgebra 𝔼 κ',
      Tendsto (fun B ↦ (siteBasisChange h σ B).conjStarAlgEquiv X.val) atTop (𝓝 Y.val) := by
  classical
  have hn := norm_conj_siteBasisChange (𝔼 := 𝔼) h σ
  have key : ∀ ε > 0, ∃ A, ∃ O ∈ (configNet 𝔼 κ).region A, ‖X.val - O‖ < ε := fun ε hε ↦ by
    have hX := X.property
    rw [mem_quasiLocalStarAlgebra, ← SetLike.mem_coe, LocalNet.coe_quasiLocal] at hX
    obtain ⟨O, hO, hXO⟩ := Metric.mem_closure_iff.1 hX ε hε
    obtain ⟨A, hA⟩ := Set.mem_iUnion.1 hO
    exact ⟨A, O, hA, by rwa [← dist_eq_norm]⟩
  have hcau : CauchySeq fun B ↦ (siteBasisChange h σ B).conjStarAlgEquiv X.val := by
    refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
    obtain ⟨A, O, hO, hXO⟩ := key (ε / 2) (by positivity)
    refine ⟨A, fun B hB ↦ ?_⟩
    have h1 : (siteBasisChange h σ B).conjStarAlgEquiv X.val -
        (siteBasisChange h σ A).conjStarAlgEquiv X.val =
        (siteBasisChange h σ B).conjStarAlgEquiv (X.val - O) -
          (siteBasisChange h σ A).conjStarAlgEquiv (X.val - O) := by
      rw [map_sub, map_sub, conj_siteBasisChange_eq h σ hB hO, sub_sub_sub_cancel_right]
    rw [dist_eq_norm, h1]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [hn, hn]
    linarith
  obtain ⟨Y, hY⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨⟨Y, ?_⟩, hY⟩
  rw [mem_quasiLocalStarAlgebra, ← SetLike.mem_coe, LocalNet.coe_quasiLocal]
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨A, O, hO, hXO⟩ := key (ε / 2) (by positivity)
  refine ⟨_, Set.mem_iUnion.2 ⟨A, conj_siteBasisChange_mem h σ hO⟩, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (le_of_tendsto (hY.sub_const _).norm ?_) (half_lt_self hε)
  filter_upwards [eventually_ge_atTop A] with B hB
  rw [← conj_siteBasisChange_eq h σ hB hO, ← map_sub, hn]
  exact hXO.le

/-- The limit of the conjugations, as a homomorphism. -/
def quasiLocalBasisChangeHom : quasiLocalStarAlgebra 𝔼 κ →⋆ₐ[ℂ] quasiLocalStarAlgebra 𝔼 κ' :=
  have key (X : quasiLocalStarAlgebra 𝔼 κ) :=
    (exists_tendsto_conj_siteBasisChange (𝔼 := 𝔼) h σ X).choose_spec
  { toFun := fun X ↦ (exists_tendsto_conj_siteBasisChange h σ X).choose
    map_one' := Subtype.ext (tendsto_nhds_unique (key 1) (tendsto_const_nhds.congr fun B ↦
      (map_one (siteBasisChange h σ B).conjStarAlgEquiv).symm))
    map_mul' := fun X Y ↦ Subtype.ext (tendsto_nhds_unique (key (X * Y))
      (((key X).mul (key Y)).congr fun B ↦
        (map_mul (siteBasisChange h σ B).conjStarAlgEquiv X.val Y.val).symm))
    map_zero' := Subtype.ext (tendsto_nhds_unique (key 0) (tendsto_const_nhds.congr fun B ↦
      (map_zero (siteBasisChange h σ B).conjStarAlgEquiv).symm))
    map_add' := fun X Y ↦ Subtype.ext (tendsto_nhds_unique (key (X + Y))
      (((key X).add (key Y)).congr fun B ↦
        (map_add (siteBasisChange h σ B).conjStarAlgEquiv X.val Y.val).symm))
    commutes' := fun r ↦ Subtype.ext (tendsto_nhds_unique (key (algebraMap ℂ _ r))
      (tendsto_const_nhds.congr fun B ↦
        (AlgHomClass.commutes (siteBasisChange h σ B).conjStarAlgEquiv r).symm))
    map_star' := fun X ↦ Subtype.ext (tendsto_nhds_unique (key (star X))
      ((key X).star.congr fun B ↦
        (map_star (siteBasisChange h σ B).conjStarAlgEquiv X.val).symm)) }

theorem tendsto_quasiLocalBasisChangeHom (X : quasiLocalStarAlgebra 𝔼 κ) :
    Tendsto (fun B ↦ (siteBasisChange h σ B).conjStarAlgEquiv X.val) atTop
      (𝓝 (quasiLocalBasisChangeHom h σ X).val) :=
  (exists_tendsto_conj_siteBasisChange h σ X).choose_spec

theorem quasiLocalBasisChangeHom_symm_apply (X : quasiLocalStarAlgebra 𝔼 κ) :
    quasiLocalBasisChangeHom (fun f f' ↦ (h f f').symm) σ.symm (quasiLocalBasisChangeHom h σ X) =
      X := by
  refine Subtype.ext (tendsto_nhds_unique (tendsto_quasiLocalBasisChangeHom _ _ _) ?_)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_quasiLocalBasisChangeHom h σ X))
  refine h1.congr fun B ↦ ?_
  rw [← siteBasisChange_symm h σ B, ← LinearIsometryEquiv.symm_conjStarAlgEquiv,
    ← norm_conj_siteBasisChange h σ B, map_sub, StarAlgEquiv.apply_symm_apply,
    norm_sub_rev]

/-- **The change of the basis on the C*-algebra of the quasi-local operators**,
`Θ(X) = lim_B W_B X W_B*`. -/
def quasiLocalBasisChange : quasiLocalStarAlgebra 𝔼 κ ≃⋆ₐ[ℂ] quasiLocalStarAlgebra 𝔼 κ' :=
  .ofStarAlgHom (quasiLocalBasisChangeHom h σ)
    (quasiLocalBasisChangeHom (fun f f' ↦ (h f f').symm) σ.symm)
    (StarAlgHom.ext (quasiLocalBasisChangeHom_symm_apply h σ))
    (StarAlgHom.ext (quasiLocalBasisChangeHom_symm_apply (fun f f' ↦ (h f f').symm) σ.symm))

theorem tendsto_quasiLocalBasisChange (X : quasiLocalStarAlgebra 𝔼 κ) :
    Tendsto (fun B ↦ (siteBasisChange h σ B).conjStarAlgEquiv X.val) atTop
      (𝓝 (quasiLocalBasisChange h σ X).val) :=
  tendsto_quasiLocalBasisChangeHom h σ X

/-- For an operator on `A` the change of the basis at the sites of `B ⊇ A` is enough. -/
theorem quasiLocalBasisChange_apply_of_mem {A B : Finset 𝔼} (hAB : A ⊆ B)
    {X : quasiLocalStarAlgebra 𝔼 κ} (hX : X.val ∈ (configNet 𝔼 κ).region A) :
    (quasiLocalBasisChange h σ X).val = (siteBasisChange h σ B).conjStarAlgEquiv X.val := by
  refine tendsto_nhds_unique (tendsto_quasiLocalBasisChange h σ X) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop A] with B' hB'
  rw [conj_siteBasisChange_eq h σ hAB hX, conj_siteBasisChange_eq h σ hB' hX]

/-- **The change of the basis preserves the local algebras.** -/
theorem quasiLocalBasisChange_mem_region_iff {A : Finset 𝔼} {X : quasiLocalStarAlgebra 𝔼 κ} :
    (quasiLocalBasisChange h σ X).val ∈ (configNet 𝔼 κ').region A ↔
      X.val ∈ (configNet 𝔼 κ).region A := by
  refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
  · have h1 := quasiLocalBasisChange_apply_of_mem (fun f f' ↦ (h f f').symm) σ.symm
      Finset.Subset.rfl hX
    have h2 : quasiLocalBasisChange (fun f f' ↦ (h f f').symm) σ.symm
        (quasiLocalBasisChange h σ X) = X := quasiLocalBasisChangeHom_symm_apply h σ X
    rw [h2] at h1
    rw [h1]
    exact conj_siteBasisChange_mem _ _ hX
  · rw [quasiLocalBasisChange_apply_of_mem h σ Finset.Subset.rfl hX]
    exact conj_siteBasisChange_mem _ _ hX

end ManyBody

end

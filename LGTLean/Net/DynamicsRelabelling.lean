/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ChargeTransport
import LGTLean.Net.QuasiLocalStar
import LGTLean.Net.SiteRelabelling
import LGTLean.Net.SpectrumAddition

/-!
# Permutations of the sites and the dynamics in infinite volume

A permutation `σ` of the sites acts on the C*-algebra of the quasi-local operators by the
automorphism `X ↦ U X U*` with the unitary `U` of `σ` (`ManyBody.relabelHom`).

* `ManyBody.IsDecayingPotential.relabelHom_starDynamics`: **if `σ` leaves the on-site energies and
  the potential invariant, it commutes with the dynamics in infinite volume.**
* `ManyBody.tendsto_commutator_relabelHom`: if the permutations `σ_i` move every finite set away
  from every other finite set, the commutators `[σ_i(X), Y]` tend to zero in the norm.
-/

open Filter Topology
open scoped lp

noncomputable section

namespace ManyBody

variable {𝔼 κ : Type*} (σ : Equiv.Perm 𝔼)

theorem relabelL2_symm_apply (x : ConfigL2 𝔼 κ) : relabelL2 σ (relabelL2 σ.symm x) = x := by
  refine lp.ext (funext fun k ↦ ?_)
  rw [relabelL2_apply, relabelL2_apply]
  exact congrArg _ (funext fun s ↦ congrArg k (σ.apply_symm_apply s))

theorem relabelOperator_relabelL2 (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (x : ConfigL2 𝔼 κ) :
    relabelOperator σ O (relabelL2 σ x) = relabelL2 σ (O x) := relabelOperator_embedL2 σ O x

/-- The operator after a relabelling is determined by its action on the relabelled vectors. -/
theorem relabelOperator_eq {O O' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (h : ∀ x, O' (relabelL2 σ x) = relabelL2 σ (O x)) : relabelOperator σ O = O' :=
  ContinuousLinearMap.ext fun y ↦ by
    rw [← relabelL2_symm_apply σ y, relabelOperator_relabelL2, h]

theorem relabelOperator_one : relabelOperator σ (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) = 1 :=
  relabelOperator_eq σ fun _ ↦ rfl

theorem relabelOperator_mul (O O' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    relabelOperator σ (O * O') = relabelOperator σ O * relabelOperator σ O' :=
  relabelOperator_eq σ fun x ↦ by
    rw [mul_apply_eq_comp, relabelOperator_relabelL2, relabelOperator_relabelL2, mul_apply_eq_comp]

theorem relabelOperator_add (O O' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    relabelOperator σ (O + O') = relabelOperator σ O + relabelOperator σ O' :=
  relabelOperator_eq σ fun x ↦ by
    rw [_root_.add_apply, relabelOperator_relabelL2, relabelOperator_relabelL2, _root_.add_apply,
      map_add]

theorem relabelOperator_smul (r : ℂ) (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    relabelOperator σ (r • O) = r • relabelOperator σ O :=
  relabelOperator_eq σ fun x ↦ by
    rw [_root_.smul_apply, relabelOperator_relabelL2, _root_.smul_apply, map_smul]

theorem relabelOperator_star (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    relabelOperator σ (star O) = star (relabelOperator σ O) := by
  rw [relabelOperator, relabelOperator, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]

/-- The relabelling as a map of the C*-algebra. -/
private def relabelAux (X : quasiLocalStarAlgebra 𝔼 κ) : quasiLocalStarAlgebra 𝔼 κ :=
  ⟨relabelOperator σ X.val, relabelOperator_mem_quasiLocal σ X.property⟩

/-- **The automorphism of a permutation of the sites.** -/
def relabelHom : quasiLocalStarAlgebra 𝔼 κ →⋆ₐ[ℂ] quasiLocalStarAlgebra 𝔼 κ where
  toFun := relabelAux σ
  map_one' := Subtype.ext (relabelOperator_one σ)
  map_mul' X Y := Subtype.ext (relabelOperator_mul σ X.val Y.val)
  map_zero' := Subtype.ext (by
    have h := relabelOperator_smul σ 0 (0 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
    rwa [zero_smul, zero_smul] at h)
  map_add' X Y := Subtype.ext (relabelOperator_add σ X.val Y.val)
  commutes' r := Subtype.ext (by
    have h := relabelOperator_smul σ r (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
    rwa [relabelOperator_one, ← Algebra.algebraMap_eq_smul_one] at h)
  map_star' X := Subtype.ext (relabelOperator_star σ X.val)

theorem coe_relabelHom (X : quasiLocalStarAlgebra 𝔼 κ) :
    (relabelHom σ X).val = relabelOperator σ X.val := rfl

/-! ### The dynamics -/

section Dynamics

variable {σ} {Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {E : 𝔼 → κ → ℝ}
  (hE : ∀ x, E (σ x) = E x)
  (hΦσ : ∀ Z, relabelOperator σ (Φ Z) = Φ (Z.map σ.toEmbedding))
include hE hΦσ

/-- **The evolution of a region and of the moved region.** -/
theorem relabelL2_onSiteFlow (hΦs : star Φ = Φ) (Λ : Finset 𝔼) (t : ℝ) (x : ConfigL2 𝔼 κ) :
    relabelL2 σ (onSiteFlow E hΦs Λ t x) =
      onSiteFlow E hΦs (Λ.map σ.toEmbedding) t (relabelL2 σ x) := by
  refine UnitaryFlow.intertwine_perturb _ _ _ _ (fun t x ↦ ?_) (fun x ↦ ?_) t x
  · refine lp.ext (funext fun k ↦ ?_)
    rw [relabelL2_apply, diagonalFlow_apply, diagonalFlow_apply, relabelL2_apply, Finset.sum_map]
    simp only [Equiv.coe_toEmbedding, hE, Function.comp_apply]
  · have h1 : Potential.totalOn (Λ.map σ.toEmbedding) Φ =
        relabelOperator σ (Potential.totalOn Λ Φ) := by
      refine (relabelOperator_eq σ fun x ↦ ?_).symm
      rw [Potential.totalOn, Potential.totalOn, sum_apply,
        sum_apply, map_sum]
      refine (Finset.sum_bij (fun Z _ ↦ Z.map σ.toEmbedding) (fun Z hZ ↦ ?_) (fun Z _ Z' _ h ↦
        Finset.map_injective _ h) (fun Z hZ ↦ ?_) fun Z _ ↦ ?_).symm
      · rw [Finset.mem_powerset] at hZ ⊢
        exact Finset.map_subset_map.2 hZ
      · obtain ⟨Z', hZ', rfl⟩ := Finset.subset_map_iff.1 (Finset.mem_powerset.1 hZ)
        exact ⟨Z', Finset.mem_powerset.2 hZ', rfl⟩
      · rw [← hΦσ, relabelOperator_relabelL2]
    rw [h1, relabelOperator_relabelL2]

theorem relabelOperator_conj_onSiteFlow (hΦs : star Φ = Φ) (Λ : Finset 𝔼) (t : ℝ)
    (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : relabelOperator σ ((onSiteFlow E hΦs Λ).conj t O) =
      (onSiteFlow E hΦs (Λ.map σ.toEmbedding)).conj t (relabelOperator σ O) :=
  relabelOperator_eq σ fun x ↦ by
    rw [UnitaryFlow.conj_apply, UnitaryFlow.conj_apply, ← relabelL2_onSiteFlow hE hΦσ,
      relabelOperator_relabelL2, relabelL2_onSiteFlow hE hΦσ]

/-- **A permutation of the sites that leaves the on-site energies and the potential invariant
commutes with the dynamics in infinite volume.** -/
theorem IsDecayingPotential.relabelHom_starDynamics [DecidableEq 𝔼]
    (h : IsDecayingPotential Φ) (t : ℝ) (X : quasiLocalStarAlgebra 𝔼 κ) :
    relabelHom σ (h.starDynamics E t X) = h.starDynamics E t (relabelHom σ X) := by
  have h1 := h.tendsto_dynamics E t ⟨X.val, X.property⟩
  have h2 := h.tendsto_dynamics E t ⟨(relabelHom σ X).val, (relabelHom σ X).property⟩
  have hcont : Continuous fun Y : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ relabelOperator σ Y :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  have hmap : Tendsto (fun Λ : Finset 𝔼 ↦ Λ.map σ.toEmbedding) atTop atTop := by
    refine tendsto_atTop.2 fun Λ₀ ↦ ?_
    filter_upwards [eventually_ge_atTop (Λ₀.map σ.symm.toEmbedding)] with Λ hΛ x hx
    refine Finset.mem_map.2 ⟨σ.symm x, hΛ (Finset.mem_map_of_mem _ hx), ?_⟩
    exact σ.apply_symm_apply x
  refine Subtype.ext (tendsto_nhds_unique ((hcont.tendsto _).comp h1)
    ((h2.comp hmap).congr fun Λ ↦ ?_))
  exact (relabelOperator_conj_onSiteFlow hE hΦσ h.star_eq Λ t X.val).symm

end Dynamics

/-! ### Distant permutations -/

/-- **The commutators with the moved operators tend to zero**, if the permutations move every finite
set of sites away from every other one. -/
theorem tendsto_commutator_relabelHom {I : Type*} {l : Filter I} {σ : I → Equiv.Perm 𝔼}
    (hσ : ∀ A B : Finset 𝔼, ∀ᶠ i in l, Disjoint (A.map (σ i).toEmbedding) B)
    (X Y : quasiLocalStarAlgebra 𝔼 κ) :
    Tendsto (fun i ↦ ‖relabelHom (σ i) X * Y - Y * relabelHom (σ i) X‖) l (𝓝 0) := by
  have hd : Dense {X : quasiLocalStarAlgebra 𝔼 κ | ∃ A, X.val ∈ (configNet 𝔼 κ).region A} := by
    intro X
    have hX := X.property
    change X.val ∈ (configNet 𝔼 κ).quasiLocal at hX
    rw [← SetLike.mem_coe, LocalNet.coe_quasiLocal] at hX
    refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    obtain ⟨Z, hZ, hXZ⟩ := Metric.mem_closure_iff.1 hX ε hε
    obtain ⟨A, hA⟩ := Set.mem_iUnion.1 hZ
    exact ⟨⟨Z, LocalNet.region_le_quasiLocal _ _ hA⟩, ⟨A, hA⟩, hXZ⟩
  refine tendsto_commutator_of_dense hd ?_ X Y
  rintro X ⟨A, hA⟩ Y ⟨B, hB⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hσ A B] with i hi
  have h1 := (configNet 𝔼 κ).commute_of_disjoint hi (relabelOperator_mem (σ i) hA) hB
  have h2 : relabelHom (σ i) X * Y = Y * relabelHom (σ i) X := Subtype.ext h1.eq
  rw [h2, sub_self, norm_zero]

end ManyBody

end

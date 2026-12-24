/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConfigurationSpace
import LGTLean.Net.Leakage.Window

/-!
# Adjoints of local operators, and projections to finitely many states of some sites

For the net of the operators on finitely many sites on `ℓ²(𝔼 → κ)`:

* the adjoint of a local operator is an operator on the same sites
  (`ManyBody.star_mem_configNet_region`), and the adjoint of a quasi-local operator is quasi-local
  (`ManyBody.star_mem_configNet_quasiLocal`);
* the projection `P_s` to the configurations with states in the finite set `s` on the sites in `B`
  (`ManyBody.statesProjection`) is an operator on `B`, and converges strongly to the identity as `s`
  exhausts the states of a site (`ManyBody.tendsto_statesProjection`).
-/

open Filter Topology
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

open LGT

variable {𝔼 κ : Type*} {B : Finset 𝔼}

/-- **The adjoint of an operator on finitely many sites** is an operator on the same sites. -/
theorem star_mem_configNet_region {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hX : X ∈ (configNet 𝔼 κ).region B) : star X ∈ (configNet 𝔼 κ).region B := by
  have h1 : ∀ x y, star X (ketL2 y) x = (starRingEnd ℂ) (X (ketL2 x) y) := fun x y ↦ by
    rw [ContinuousLinearMap.star_eq_adjoint, ← inner_ketL2,
      ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_ketL2]
  rw [mem_configNet_region_iff] at hX ⊢
  refine ⟨fun x y ⟨t, ht, hxy⟩ ↦ ?_, fun x y x' y' hx hy hxy hxy' ↦ ?_⟩
  · rw [h1, hX.1 y x ⟨t, ht, hxy.symm⟩, map_zero]
  · rw [h1, h1, hX.2 y x y' x' hy hx (fun t ht ↦ (hxy t ht).symm) fun t ht ↦ (hxy' t ht).symm]

/-- **The adjoint of a quasi-local operator** is quasi-local. -/
theorem star_mem_configNet_quasiLocal {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hX : X ∈ (configNet 𝔼 κ).quasiLocal) : star X ∈ (configNet 𝔼 κ).quasiLocal := by
  rw [← SetLike.mem_coe, LocalNet.coe_quasiLocal] at hX ⊢
  have hcont : Continuous fun Y : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ star Y := continuous_star
  refine map_mem_closure hcont hX fun O hO ↦ ?_
  obtain ⟨A, hA⟩ := Set.mem_iUnion.1 hO
  have h1 : star O ∈ (configNet 𝔼 κ).region A := star_mem_configNet_region hA
  exact Set.mem_iUnion.2 ⟨A, h1⟩

open Classical in
/-- The projection to the configurations with states in `s` on the sites in `B`. -/
def statesProjection (B : Finset 𝔼) (s : Finset κ) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  diagonalL2 fun x ↦ if ∀ t ∈ B, x t ∈ s then 1 else 0

private theorem norm_ite_le (p : Prop) [Decidable p] : ‖(if p then 1 else 0 : ℂ)‖ ≤ 1 := by
  split_ifs <;> simp

open Classical in
theorem statesProjection_apply (s : Finset κ) (f : ConfigL2 𝔼 κ) (x : 𝔼 → κ) :
    statesProjection B s f x = if ∀ t ∈ B, x t ∈ s then f x else 0 := by
  have h1 : ∀ x : 𝔼 → κ, ‖(if ∀ t ∈ B, x t ∈ s then 1 else 0 : ℂ)‖ ≤ 1 := fun x ↦ norm_ite_le _
  refine (diagonalL2_apply h1 f x).trans ?_
  split_ifs
  · exact one_mul _
  · exact zero_mul _

theorem norm_statesProjection_le (s : Finset κ) : ‖statesProjection B s‖ ≤ 1 := by
  classical exact norm_diagonalL2_le zero_le_one fun x ↦ norm_ite_le (∀ t ∈ B, x t ∈ s)

theorem statesProjection_mem (s : Finset κ) :
    statesProjection B s ∈ (configNet 𝔼 κ).region B := by
  classical
  rw [mem_configNet_region_iff]
  refine ⟨fun x y ⟨t, _, hxy⟩ ↦ ?_, fun x y x' y' hx hy hxy hxy' ↦ ?_⟩
  · rw [statesProjection_apply, ketL2_apply, ite_eq_right fun h ↦ hxy (congrFun h t), ite_self]
  · have h1 : (∀ t ∈ B, x t ∈ s) ↔ ∀ t ∈ B, x' t ∈ s :=
      forall₂_congr fun t ht ↦ by rw [hx t ht]
    have h2 : x = y ↔ x' = y' := by
      constructor <;> intro h <;> refine funext fun t ↦ ?_
      · by_cases ht : t ∈ B
        · rw [← hx t ht, ← hy t ht, h]
        · exact hxy' t ht
      · by_cases ht : t ∈ B
        · rw [hx t ht, hy t ht, h]
        · exact hxy t ht
    simp only [statesProjection_apply, ketL2_apply, h1, h2]

/-- **The projections to finitely many states converge strongly to the identity.** -/
theorem tendsto_statesProjection (B : Finset 𝔼) (f : ConfigL2 𝔼 κ) :
    Tendsto (fun s : Finset κ ↦ statesProjection B s f) atTop (𝓝 f) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  let b : Module.Basis (𝔼 → κ) ℂ ((𝔼 → κ) →₀ ℂ) := Finsupp.basisSingleOne
  obtain ⟨v, hv⟩ := (LGT.denseRange_toL2 b).exists_dist_lt f (half_pos hε)
  filter_upwards [eventually_ge_atTop ((b.repr v).support.biUnion fun x ↦ B.image x)] with s hs
  have h1 : statesProjection B s (toL2 b v) = toL2 b v := by
    ext x
    rw [statesProjection_apply]
    split_ifs with h
    · rfl
    · rw [toL2_apply]
      by_contra h0
      exact h fun t ht ↦ hs (Finset.mem_biUnion.2 ⟨x, Finsupp.mem_support_iff.2 (Ne.symm h0),
        Finset.mem_image_of_mem x ht⟩)
  have h2 : statesProjection B s f - f =
      statesProjection B s (f - toL2 b v) + (toL2 b v - f) := by
    rw [map_sub, h1]
    abel
  rw [dist_eq_norm] at hv ⊢
  rw [h2]
  refine (norm_add_le _ _).trans_lt ?_
  have h3 := (statesProjection B s).le_of_opNorm_le (norm_statesProjection_le s) (f - toL2 b v)
  rw [norm_sub_rev (toL2 b v)]
  linarith

/-- The matrix elements of an operator between finitely many states of the sites in `B`. -/
theorem statesProjection_mul_mul_apply (s : Finset κ) (X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
    {x y : 𝔼 → κ} (h : (statesProjection B s * X * statesProjection B s) (ketL2 y) x ≠ 0) :
    ∀ t ∈ B, x t ∈ s ∧ y t ∈ s := by
  classical
  rw [mul_apply_eq_comp, mul_apply_eq_comp, statesProjection_apply] at h
  have h1 := (ite_ne_right_iff.1 h).1
  refine fun t ht ↦ ⟨h1 t ht, ?_⟩
  by_contra hy
  refine (ite_ne_right_iff.1 h).2 ?_
  have h2 : statesProjection B s (ketL2 y) = 0 := by
    ext z
    rw [statesProjection_apply, ketL2_apply]
    by_cases hz : z = y
    · subst hz
      exact ite_eq_right fun h ↦ hy (h t ht)
    · rw [ite_eq_right hz, ite_self]
      rfl
  rw [h2, map_zero]
  rfl

end ManyBody

end

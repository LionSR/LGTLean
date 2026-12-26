/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Adjoint
import LGTLean.Reduction.ProductVacuum.ProductIsometry

/-!
# The commutator of a local operator with a product of isometries

Let `W_D = ∏_{t ∈ D} w_t` for isometries `w_t` of the sites (`ManyBody.productIsometry`), and let
`X` be an operator on the sites of `B`. For finite sets `D ⊇ B` the norm `‖[W_D, X] ψ‖` depends only
on the `w_t` with `t ∈ B` (`ManyBody.norm_commutator_productIsometry`), since `W_D` is the product
of `W_{D \ B}`, which is an isometry and commutes with `X`, and of `W_B`
(`ManyBody.productIsometry_union`).

This file mentions no gauge theory and belongs in QICLean.
-/

open LGT LGT.ProductVacuum
open scoped InnerProductSpace TensorProduct lp

noncomputable section

namespace ManyBody

variable {𝔼 S κ : Type*} [AddCommGroup S] [Module ℂ S] {b : Module.Basis κ ℂ S}
  {w w' : 𝔼 → Module.End ℂ S} (hw : ∀ t f f', basisInner b (w t f) (w t f') = basisInner b f f')
  (hw' : ∀ t f f', basisInner b (w' t f) (w' t f') = basisInner b f f')

/-- The product depends only on the factors. -/
theorem productIsometry_congr {B : Finset 𝔼} (h : ∀ t ∈ B, w t = w' t) (ψ : ConfigL2 𝔼 κ) :
    productIsometry B hw ψ = productIsometry B hw' ψ := by
  classical
  have key : (productIsometry B hw).toContinuousLinearMap =
      (productIsometry B hw').toContinuousLinearMap := by
    refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
    change productIsometry B hw (ketL2 y) x = productIsometry B hw' (ketL2 y) x
    rw [productIsometry_ketL2_apply, productIsometry_ketL2_apply]
    split_ifs
    · exact Finset.prod_congr rfl fun t ht ↦ by rw [h t ht]
    · rfl
  exact DFunLike.congr_fun key ψ

/-- **The product over a disjoint union.** -/
theorem productIsometry_union [DecidableEq 𝔼] {B C : Finset 𝔼} (h : Disjoint B C)
    (ψ : ConfigL2 𝔼 κ) :
    productIsometry (B ∪ C) hw ψ = productIsometry B hw (productIsometry C hw ψ) := by
  classical
  have key : (productIsometry (B ∪ C) hw).toContinuousLinearMap =
      (productIsometry B hw).toContinuousLinearMap ∘L
        (productIsometry C hw).toContinuousLinearMap := by
    refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
    change productIsometry (B ∪ C) hw (ketL2 y) x =
      productIsometry B hw (productIsometry C hw (ketL2 y)) x
    set W := (productIsometry B hw).toContinuousLinearMap with hW
    have h1 : ∀ z, ContinuousLinearMap.adjoint W (ketL2 x) z =
        starRingEnd ℂ (productIsometry B hw (ketL2 z) x) := fun z ↦ by
      rw [← inner_ketL2 z, ContinuousLinearMap.adjoint_inner_right, ← inner_ketL2 x]
      exact (inner_conj_symm _ _).symm
    have h2 : productIsometry B hw (productIsometry C hw (ketL2 y)) x =
        ∑' z, productIsometry B hw (ketL2 z) x * productIsometry C hw (ketL2 y) z := by
      rw [← inner_ketL2 x]
      change ⟪ketL2 x, W _⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum]
      refine tsum_congr fun z ↦ ?_
      rw [h1, RCLike.inner_apply, Complex.conj_conj, mul_comm]
    set z₀ : 𝔼 → κ := fun t ↦ if t ∈ B then y t else x t with hz₀
    rw [h2, tsum_eq_single z₀]
    · rw [productIsometry_ketL2_apply, productIsometry_ketL2_apply, productIsometry_ketL2_apply,
        ite_eq_left (fun t ht ↦ by simp [hz₀, ht] : ∀ t ∉ B, x t = z₀ t)]
      by_cases h3 : ∀ t ∉ B ∪ C, x t = y t
      · rw [ite_eq_left h3, ite_eq_left, Finset.prod_union h]
        · congr 1
          · exact Finset.prod_congr rfl fun t ht ↦ by simp [hz₀, ht]
          · refine Finset.prod_congr rfl fun t ht ↦ ?_
            have h4 : t ∉ B := Finset.disjoint_right.1 h ht
            simp [hz₀, h4]
        · intro t ht
          by_cases h4 : t ∈ B
          · simp [hz₀, h4]
          · rw [hz₀]
            simp only [h4, ite_false]
            exact h3 t (by simp [h4, ht])
      · rw [ite_eq_right h3, ite_eq_right, mul_zero]
        intro h4
        refine h3 fun t ht ↦ ?_
        rw [Finset.mem_union, not_or] at ht
        have h5 := h4 t ht.2
        simpa [hz₀, ht.1] using h5
    · intro z hz
      rw [productIsometry_ketL2_apply, productIsometry_ketL2_apply]
      by_cases h3 : ∀ t ∉ B, x t = z t
      · rw [ite_eq_right (c := ∀ t ∉ C, z t = y t), mul_zero]
        intro h4
        refine hz (funext fun t ↦ ?_)
        by_cases ht : t ∈ B
        · simp only [hz₀, ht, ite_true]
          exact h4 t (Finset.disjoint_left.1 h ht)
        · simp only [hz₀, ht, ite_false]
          exact (h3 t ht).symm
      · rw [ite_eq_right h3, zero_mul]
  exact DFunLike.congr_fun key ψ

/-- The commutator with a product over a larger set of sites. -/
private theorem norm_commutator_of_subset {B D : Finset 𝔼} (hBD : B ⊆ D)
    {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hX : X ∈ (configNet 𝔼 κ).region B)
    (ψ : ConfigL2 𝔼 κ) :
    ‖productIsometry D hw (X ψ) - X (productIsometry D hw ψ)‖ =
      ‖productIsometry B hw (X ψ) - X (productIsometry B hw ψ)‖ := by
  classical
  have h1 : ∀ φ, productIsometry D hw φ =
      productIsometry (D \ B) hw (productIsometry B hw φ) := fun φ ↦ by
    have h2 := productIsometry_union hw (Finset.sdiff_disjoint (s := B) (t := D)) φ
    rwa [Finset.sdiff_union_of_subset hBD] at h2
  have h3 : ∀ φ, X (productIsometry (D \ B) hw φ) = productIsometry (D \ B) hw (X φ) := fun φ ↦
    DFunLike.congr_fun ((configNet 𝔼 κ).commute_of_disjoint
      (Finset.disjoint_sdiff (s := B) (t := D)) hX (productIsometry_mem hw)).eq φ
  rw [h1, h1, h3, ← map_sub, LinearIsometry.norm_map]

/-- **The commutator of a local operator with a product of isometries** depends only on the factors
at the sites of the operator. -/
theorem norm_commutator_productIsometry {B D D' : Finset 𝔼} (hD : B ⊆ D) (hD' : B ⊆ D')
    (hww : ∀ t ∈ B, w t = w' t) {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hX : X ∈ (configNet 𝔼 κ).region B) (ψ : ConfigL2 𝔼 κ) :
    ‖productIsometry D hw (X ψ) - X (productIsometry D hw ψ)‖ =
      ‖productIsometry D' hw' (X ψ) - X (productIsometry D' hw' ψ)‖ := by
  rw [norm_commutator_of_subset hw hD hX, norm_commutator_of_subset hw' hD' hX,
    productIsometry_congr hw hw' hww, productIsometry_congr hw hw' hww]

end ManyBody

end

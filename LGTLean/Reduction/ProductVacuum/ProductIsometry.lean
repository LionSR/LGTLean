/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConfigurationSpace
import LGTLean.Net.SquareSummable
import LGTLean.Reduction.ProductVacuum.Subsystem
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Products of isometries of finitely many sites

Let every site of a set `𝔼`, finite or infinite, have the state space `S` with a basis `b k`,
`k ∈ κ`, which defines the inner product. Let `w_t`, `t ∈ 𝔼`, be linear maps of `S` that preserve
the inner product, and `B` a finite set of sites. The operator `∏_{t ∈ B} w_t` on the
square-summable functions of the configuration (`ManyBody.productIsometry`) has the matrix elements
`∏_{t ∈ B} ⟨b (x_t), w_t b (y_t)⟩` for configurations `x`, `y` that agree outside `B`, and zero
otherwise (`ManyBody.productIsometry_ketL2_apply`). It is an isometry and an operator on the sites of
`B` (`ManyBody.productIsometry_mem`). Gauge transformations of a lattice gauge theory that differ
from the identity at finitely many vertices are of this form.

The adjoint of an operator on the sites of `B` is one as well (`ManyBody.star_mem_configNet`).

This file mentions no gauge theory and belongs in QICLean.
-/

open LGT LGT.ProductVacuum
open scoped InnerProductSpace TensorProduct lp

noncomputable section

namespace ManyBody

section Tprod

variable {B S κ : Type*} [Fintype B] [AddCommGroup S] [Module ℂ S] (b : Module.Basis κ ℂ S)

/-- The inner product of product vectors is the product of the inner products. -/
theorem basisInner_tprod (f f' : B → S) :
    basisInner (Basis.piTensorProduct fun _ : B ↦ b) (PiTensorProduct.tprod ℂ f)
      (PiTensorProduct.tprod ℂ f') = ∏ t, basisInner b (f t) (f' t) := by
  classical
  rw [basisInner_eq_sum _ (s := Fintype.piFinset fun t ↦ (b.repr (f t)).support) fun x hx ↦ ?_]
  · have h : ∀ t, basisInner b (f t) (f' t) =
        ∑ k ∈ (b.repr (f t)).support, star (b.repr (f t) k) * b.repr (f' t) k := fun t ↦
      basisInner_eq_sum b (Finset.Subset.refl _) _
    rw [Finset.prod_congr rfl fun t _ ↦ h t, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Basis.piTensorProduct_repr_tprod_apply, Basis.piTensorProduct_repr_tprod_apply, star_prod,
      Finset.prod_mul_distrib]
  · rw [Finsupp.mem_support_iff, Basis.piTensorProduct_repr_tprod_apply] at hx
    exact Fintype.mem_piFinset.2 fun t ↦
      Finsupp.mem_support_iff.2 (Finset.prod_ne_zero_iff.1 hx t (Finset.mem_univ t))

end Tprod

variable {𝔼 S κ : Type*} [AddCommGroup S] [Module ℂ S] (b : Module.Basis κ ℂ S)
  {w : 𝔼 → Module.End ℂ S} (B : Finset 𝔼)

/-- The configurations that agree with `y` outside `B`. -/
def fillConfig (y : 𝔼 → κ) : (B → κ) ↪ (𝔼 → κ) :=
  ⟨extend (X := fun _ ↦ κ) y (.subtype (· ∈ B)), extend_injective (X := fun _ ↦ κ) y _⟩

variable {B}

theorem fillConfig_apply_of_mem (y : 𝔼 → κ) (x : B → κ) (t : B) : fillConfig B y x t = x t :=
  extend_apply (X := fun _ ↦ κ) y (.subtype (· ∈ B)) x t

theorem fillConfig_apply_of_notMem (y : 𝔼 → κ) (x : B → κ) {t : 𝔼} (ht : t ∉ B) :
    fillConfig B y x t = y t :=
  extend_of_notMem (X := fun _ ↦ κ) y (.subtype (· ∈ B)) x fun f hf ↦ ht (hf ▸ f.property)

theorem fillConfig_restrict {x y : 𝔼 → κ} (h : ∀ t ∉ B, x t = y t) :
    fillConfig B y (fun t ↦ x t) = x := funext fun t ↦ by
  by_cases ht : t ∈ B
  · exact fillConfig_apply_of_mem y _ ⟨t, ht⟩
  · rw [fillConfig_apply_of_notMem y _ ht, h t ht]

variable (w B) in
/-- The image of a basis vector: the product vector of `w_t b (y_t)`, `t ∈ B`, with the states `y_t`
of the other sites. -/
def productVector (y : 𝔼 → κ) : ConfigL2 𝔼 κ :=
  embedL2 (fillConfig B y) (toL2 (Basis.piTensorProduct fun _ : B ↦ b)
    (PiTensorProduct.tprod ℂ fun t : B ↦ w t (b (y t))))

variable {b}

/-- The coefficients of the image of a basis vector. -/
theorem productVector_apply {x y : 𝔼 → κ} (h : ∀ t ∉ B, x t = y t) :
    productVector b w B y x = ∏ t ∈ B, b.repr (w t (b (y t))) (x t) := by
  rw [productVector]
  conv_lhs => rw [← fillConfig_restrict h]
  rw [embedL2_apply_map, toL2_apply, Basis.piTensorProduct_repr_tprod_apply]
  exact Finset.prod_coe_sort B fun t ↦ b.repr (w t (b (y t))) (x t)

theorem productVector_apply_of_ne {x y : 𝔼 → κ} (h : ∃ t ∉ B, x t ≠ y t) :
    productVector b w B y x = 0 := by
  obtain ⟨t, ht, hxy⟩ := h
  refine embedL2_apply_of_notMem _ _ fun z hz ↦ hxy ?_
  rw [← hz, fillConfig_apply_of_notMem y z ht]

open Classical in
/-- The inner products of the images of two basis vectors. -/
theorem inner_productVector (w w' : 𝔼 → Module.End ℂ S) (y y' : 𝔼 → κ) :
    ⟪productVector b w B y, productVector b w' B y'⟫_ℂ = if ∀ t ∉ B, y t = y' t then
      ∏ t ∈ B, basisInner b (w t (b (y t))) (w' t (b (y' t))) else 0 := by
  split_ifs with h
  · have h1 : fillConfig B y = fillConfig B y' := by
      refine Function.Embedding.ext fun z ↦ funext fun t ↦ ?_
      by_cases ht : t ∈ B
      · rw [fillConfig_apply_of_mem y z ⟨t, ht⟩, fillConfig_apply_of_mem y' z ⟨t, ht⟩]
      · rw [fillConfig_apply_of_notMem y z ht, fillConfig_apply_of_notMem y' z ht, h t ht]
    rw [productVector, productVector, h1, LinearIsometry.inner_map_map, inner_toL2,
      basisInner_tprod]
    exact Finset.prod_coe_sort B fun t ↦ basisInner b (w t (b (y t))) (w' t (b (y' t)))
  · push Not at h
    obtain ⟨t, ht, hne⟩ := h
    rw [lp.inner_eq_tsum]
    refine (tsum_congr fun x ↦ ?_).trans tsum_zero
    by_cases hx : x t = y t
    · rw [productVector_apply_of_ne (x := x) (y := y') ⟨t, ht, hx ▸ hne⟩, inner_zero_right]
    · rw [productVector_apply_of_ne (x := x) (y := y) ⟨t, ht, hx⟩, inner_zero_left]

theorem orthonormal_productVector
    (hw : ∀ t f f', basisInner b (w t f) (w t f') = basisInner b f f') :
    Orthonormal ℂ (productVector b w B) := by
  classical
  rw [orthonormal_iff_ite]
  intro y y'
  simp only [inner_productVector, hw, basisInner_basis]
  by_cases hy : y = y'
  · simp [hy]
  · rw [ite_eq_right hy]
    refine ite_eq_right_iff.2 fun h ↦ ?_
    obtain ⟨t, ht⟩ := Function.ne_iff.1 hy
    exact Finset.prod_eq_zero (by_contra fun htB ↦ ht (h t htB)) (ite_eq_right ht)

variable (B) in
/-- **The product `∏_{t ∈ B} w_t`** on the square-summable functions of the configuration, for maps
`w_t` that preserve the inner product. -/
def productIsometry (hw : ∀ t f f', basisInner b (w t f) (w t f') = basisInner b f f') :
    ConfigL2 𝔼 κ →ₗᵢ[ℂ] ConfigL2 𝔼 κ :=
  (orthonormal_productVector (B := B) hw).orthogonalFamily.linearIsometry

variable (hw : ∀ t f f', basisInner b (w t f) (w t f') = basisInner b f f')

theorem productIsometry_ketL2 (y : 𝔼 → κ) :
    productIsometry B hw (ketL2 y) = productVector b w B y := by
  classical
  rw [ketL2]
  exact (OrthogonalFamily.linearIsometry_apply_single _ _).trans (by simp)

open Classical in
/-- **The matrix elements of the product.** -/
theorem productIsometry_ketL2_apply (x y : 𝔼 → κ) : productIsometry B hw (ketL2 y) x =
    if ∀ t ∉ B, x t = y t then ∏ t ∈ B, b.repr (w t (b (y t))) (x t) else 0 := by
  rw [productIsometry_ketL2]
  split_ifs with h
  · exact productVector_apply h
  · push Not at h
    exact productVector_apply_of_ne h

/-- **The product is an operator on the sites of `B`.** -/
theorem productIsometry_mem :
    (productIsometry B hw).toContinuousLinearMap ∈ (configNet 𝔼 κ).region B := by
  classical
  refine mem_configNet_region_iff.2 ⟨fun x y h ↦ ?_, fun x y x' y' hx hy hxy hxy' ↦ ?_⟩
  · rw [LinearIsometry.coe_toContinuousLinearMap, productIsometry_ketL2]
    exact productVector_apply_of_ne h
  · rw [LinearIsometry.coe_toContinuousLinearMap, productIsometry_ketL2, productIsometry_ketL2,
      productVector_apply hxy, productVector_apply hxy']
    exact Finset.prod_congr rfl fun t ht ↦ by rw [hx t ht, hy t ht]

/-- **The adjoint of an operator on the sites of `A`** is an operator on the sites of `A`. -/
theorem star_mem_configNet {A : Finset 𝔼} {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : O ∈ (configNet 𝔼 κ).region A) : star O ∈ (configNet 𝔼 κ).region A := by
  have key : ∀ x y : 𝔼 → κ, star O (ketL2 y) x = star (O (ketL2 x) y) := fun x y ↦ by
    rw [← inner_ketL2, ← inner_ketL2, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    exact (inner_conj_symm _ _).symm
  rw [mem_configNet_region_iff] at hO ⊢
  refine ⟨fun x y ⟨t, ht, hxy⟩ ↦ ?_, fun x y x' y' hx hy hxy hxy' ↦ ?_⟩
  · rw [key, hO.1 y x ⟨t, ht, hxy.symm⟩, star_zero]
  · rw [key, key, hO.2 y x y' x' hy hx (fun t ht ↦ (hxy t ht).symm) fun t ht ↦ (hxy' t ht).symm]

end ManyBody

end

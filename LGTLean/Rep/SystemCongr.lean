/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.WilsonColumnSum
import LGTLean.Rep.Basic

/-!
# Gauge systems in two pictures of the link space

The link of a gauge theory is realized on different spaces: wave functions of the flux, functions on
the group, the representation basis. A **link equivalence** (`LGT.GaugeLink.IsEquiv`) is a linear
equivalence `w : N ≃ N'` of two link spaces that intertwines the left and right translations and
the link variables. This file proves that link equivalences on the links, with equivalences of the
matter spaces on the vertices, give one equivalence `LGT.tensorCongr` of the state spaces of the
lattice that intertwines everything that is built from them:

* link and matter operators (`LGT.tensorCongr_linkEmb`, `LGT.tensorCongr_matterEmb`);
* gauge transformations (`LGT.tensorCongr_gauge`), so that the physical states correspond
  (`LGT.map_tensorCongr_physical`);
* Wilson lines and Wilson loops (`LGT.tensorCongr_wilsonLine`, `LGT.tensorCongr_wilsonLoop`);
* product bases (`LGT.map_productBasis`), so that an equivalence that carries orthonormal bases of
  the links into orthonormal bases is an isometry.

The reverse link variables need not be compared when both links are invertible
(`LGT.GaugeLink.IsEquiv.of_isInvertible`).

The equivalence of the pictures of a link is used by the sources without a lattice statement:
arXiv:1409.3085v2, lines 92–110 and 694–697; arXiv:1511.08426, lines 188–193.
-/

open Matrix ManyBody
open scoped TensorProduct

noncomputable section

namespace LGT

section Link

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜} {N N' : Type*} [AddCommGroup N] [Module 𝕜 N] [AddCommGroup N']
  [Module 𝕜 N']

/-- **A link equivalence**: a linear equivalence of two link spaces that intertwines the
translations and the link variables. -/
structure GaugeLink.IsEquiv (ℓ : GaugeLink D (Module.End 𝕜 N)) (ℓ' : GaugeLink D (Module.End 𝕜 N'))
    (w : N ≃ₗ[𝕜] N') : Prop where
  left : ∀ g x, w ((ℓ.left g : Module.End 𝕜 N) x) = (ℓ'.left g : Module.End 𝕜 N') (w x)
  right : ∀ g x, w ((ℓ.right g : Module.End 𝕜 N) x) = (ℓ'.right g : Module.End 𝕜 N') (w x)
  U : ∀ i j x, w (ℓ.U i j x) = ℓ'.U i j (w x)
  Urev : ∀ i j x, w (ℓ.Urev i j x) = ℓ'.Urev i j (w x)

/-- If `w` intertwines two matrices of operators, it intertwines their inverses. -/
theorem intertwines_inverse {U R : Matrix n n (Module.End 𝕜 N)}
    {U' R' : Matrix n n (Module.End 𝕜 N')}
    (hUR : U * R = 1) (hRU' : R' * U' = 1) {w : N →ₗ[𝕜] N'}
    (h : ∀ i j x, w (U i j x) = U' i j (w x)) (i j : n) (x : N) : w (R i j x) = R' i j (w x) := by
  have h1 : ∀ k, ∑ l, U k l (R l j x) = if k = j then x else 0 := fun k ↦ by
    have := LinearMap.congr_fun (congrFun (congrFun hUR k) j) x
    simp only [Matrix.mul_apply, LinearMap.sum_apply, mul_apply_eq_comp, Matrix.one_apply] at this
    rw [this]
    split_ifs <;> rfl
  have h2 : ∀ l y, ∑ k, R' i k (U' k l y) = if i = l then y else 0 := fun l y ↦ by
    have := LinearMap.congr_fun (congrFun (congrFun hRU' i) l) y
    simp only [Matrix.mul_apply, LinearMap.sum_apply, mul_apply_eq_comp, Matrix.one_apply] at this
    rw [this]
    split_ifs <;> rfl
  calc w (R i j x) = ∑ l, if i = l then w (R l j x) else 0 := by simp
    _ = ∑ l, ∑ k, R' i k (U' k l (w (R l j x))) := Finset.sum_congr rfl fun l _ ↦ (h2 l _).symm
    _ = ∑ k, R' i k (w (∑ l, U k l (R l j x))) := by
        rw [Finset.sum_comm]
        simp only [map_sum, h]
    _ = R' i j (w x) := by simp [h1, apply_ite w, apply_ite (R' i _)]

/-- For invertible links the reverse link variables need not be compared. -/
theorem GaugeLink.IsEquiv.of_isInvertible {ℓ : GaugeLink D (Module.End 𝕜 N)}
    {ℓ' : GaugeLink D (Module.End 𝕜 N')} (h : ℓ.IsInvertible) (h' : ℓ'.IsInvertible)
    {w : N ≃ₗ[𝕜] N'}
    (left : ∀ g x, w ((ℓ.left g : Module.End 𝕜 N) x) = (ℓ'.left g : Module.End 𝕜 N') (w x))
    (right : ∀ g x, w ((ℓ.right g : Module.End 𝕜 N) x) = (ℓ'.right g : Module.End 𝕜 N') (w x))
    (U : ∀ i j x, w (ℓ.U i j x) = ℓ'.U i j (w x)) : ℓ.IsEquiv ℓ' w :=
  ⟨left, right, U, fun i j x ↦ intertwines_inverse (w := (w : N →ₗ[𝕜] N')) h.1 h'.2 U i j x⟩

end Link

section Lattice

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜} {V E : Type*} [DecidableEq V] [DecidableEq E]
  {ML ML' : E → Type*} {MM MM' : V → Type*} [∀ e, AddCommGroup (ML e)] [∀ e, Module 𝕜 (ML e)]
  [∀ e, AddCommGroup (ML' e)] [∀ e, Module 𝕜 (ML' e)]
  [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)]
  [∀ v, AddCommGroup (MM' v)] [∀ v, Module 𝕜 (MM' v)]
  (z : ∀ v, MM v ≃ₗ[𝕜] MM' v) (w : ∀ e, ML e ≃ₗ[𝕜] ML' e)

/-- **The equivalence of the state spaces of the lattice** built from equivalences of the matter
spaces and of the link spaces. -/
def tensorCongr : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] e, ML e) ≃ₗ[𝕜] (⨂[𝕜] v, MM' v) ⊗[𝕜] (⨂[𝕜] e, ML' e) :=
  TensorProduct.congr (PiTensorProduct.congr z) (PiTensorProduct.congr w)

omit [DecidableEq V] [DecidableEq E] in
@[simp]
theorem tensorCongr_tprod (m : ∀ v, MM v) (l : ∀ e, ML e) :
    tensorCongr z w (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l) =
      PiTensorProduct.tprod 𝕜 (fun v ↦ z v (m v)) ⊗ₜ[𝕜]
        PiTensorProduct.tprod 𝕜 fun e ↦ w e (l e) := by
  simp [tensorCongr]

omit [DecidableEq V] [DecidableEq E] in
/-- Two linear maps that agree on the product states agree. -/
theorem lattice_hom_ext {X : Type*} [AddCommGroup X] [Module 𝕜 X]
    {f f' : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] e, ML e) →ₗ[𝕜] X}
    (h : ∀ m l, f (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l) =
      f' (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l)) : f = f' :=
  TensorProduct.ext <| PiTensorProduct.ext <| MultilinearMap.ext fun m ↦
    PiTensorProduct.ext <| MultilinearMap.ext fun l ↦ h m l

variable {z w} {Λ : Lattice V E} {link : ∀ e, GaugeLink D (Module.End 𝕜 (ML e))}
  {link' : ∀ e, GaugeLink D (Module.End 𝕜 (ML' e))} {matter : ∀ v, Matter D (Module.End 𝕜 (MM v))}
  {matter' : ∀ v, Matter D (Module.End 𝕜 (MM' v))}

/-- Link operators correspond when the operators on their link do. -/
theorem tensorCongr_linkEmb (e : E) {K : Module.End 𝕜 (ML e)} {K' : Module.End 𝕜 (ML' e)}
    (h : ∀ x, w e (K x) = K' (w e x)) (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] e, ML e)) :
    tensorCongr z w ((GaugeSystem.tensor Λ link matter).linkEmb e K ψ) =
      (GaugeSystem.tensor Λ link' matter').linkEmb e K' (tensorCongr z w ψ) := by
  refine LinearMap.congr_fun (f := (tensorCongr z w).toLinearMap ∘ₗ
    (GaugeSystem.tensor Λ link matter).linkEmb e K)
    (g := (GaugeSystem.tensor Λ link' matter').linkEmb e K' ∘ₗ (tensorCongr z w).toLinearMap)
    (lattice_hom_ext fun m l ↦ ?_) ψ
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, GaugeSystem.tensor_linkEmb_tprod,
    tensorCongr_tprod]
  congr 2
  funext e'
  by_cases he : e' = e
  · subst he
    simp [h]
  · simp [he]

/-- Matter operators correspond when the operators on their vertex do. -/
theorem tensorCongr_matterEmb (v : V) {K : Module.End 𝕜 (MM v)} {K' : Module.End 𝕜 (MM' v)}
    (h : ∀ x, z v (K x) = K' (z v x)) (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] e, ML e)) :
    tensorCongr z w ((GaugeSystem.tensor Λ link matter).matterEmb v K ψ) =
      (GaugeSystem.tensor Λ link' matter').matterEmb v K' (tensorCongr z w ψ) := by
  refine LinearMap.congr_fun (f := (tensorCongr z w).toLinearMap ∘ₗ
    (GaugeSystem.tensor Λ link matter).matterEmb v K)
    (g := (GaugeSystem.tensor Λ link' matter').matterEmb v K' ∘ₗ (tensorCongr z w).toLinearMap)
    (lattice_hom_ext fun m l ↦ ?_) ψ
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, GaugeSystem.tensor_matterEmb_tprod,
    tensorCongr_tprod]
  congr 2
  funext v'
  by_cases hv : v' = v
  · subst hv
    simp [h]
  · simp [hv]

section Wilson

variable (hw : ∀ e, (link e).IsEquiv (link' e) (w e))

include hw

/-- **Wilson lines correspond.** -/
theorem tensorCongr_wilsonLine {x y : V} (p : Λ.Path x y) (i j : n)
    (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] e, ML e)) :
    tensorCongr z w ((GaugeSystem.tensor Λ link matter).wilsonLine p i j ψ) =
      (GaugeSystem.tensor Λ link' matter').wilsonLine p i j (tensorCongr z w ψ) := by
  induction p generalizing i ψ with
  | nil v =>
    simp only [GaugeSystem.wilsonLine_nil, Matrix.one_apply]
    split_ifs <;> simp
  | forward e p ih =>
    simp only [GaugeSystem.wilsonLine_forward, Matrix.mul_apply, LinearMap.sum_apply, map_sum,
      mul_apply_eq_comp, ← ih]
    exact Finset.sum_congr rfl fun k _ ↦ tensorCongr_linkEmb (Λ := Λ) (link := link)
      (link' := link') (matter := matter) (matter' := matter') (K := (link e).U i k)
      (K' := (link' e).U i k) e ((hw e).U i k) _
  | backward e p ih =>
    simp only [GaugeSystem.wilsonLine_backward, Matrix.mul_apply, LinearMap.sum_apply, map_sum,
      mul_apply_eq_comp, ← ih]
    exact Finset.sum_congr rfl fun k _ ↦ tensorCongr_linkEmb (Λ := Λ) (link := link)
      (link' := link') (matter := matter) (matter' := matter') (K := (link e).Urev i k)
      (K' := (link' e).Urev i k) e ((hw e).Urev i k) _

/-- **Wilson loops correspond.** -/
theorem tensorCongr_wilsonLoop {x : V} (p : Λ.Path x x)
    (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] e, ML e)) :
    tensorCongr z w ((GaugeSystem.tensor Λ link matter).wilsonLoop p ψ) =
      (GaugeSystem.tensor Λ link' matter').wilsonLoop p (tensorCongr z w ψ) := by
  simp only [GaugeSystem.wilsonLoop, Matrix.trace, Matrix.diag_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ tensorCongr_wilsonLine hw p i i ψ

variable [Fintype V] [Fintype E]
  (hz : ∀ v g x, z v (((matter v).charge g : Module.End 𝕜 (MM v)) x) =
    ((matter' v).charge g : Module.End 𝕜 (MM' v)) (z v x))

include hz

/-- **Gauge transformations correspond.** -/
theorem tensorCongr_gauge (g : V → G) (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] e, ML e)) :
    tensorCongr z w (((GaugeSystem.tensor Λ link matter).gauge g : Module.End 𝕜 _) ψ) =
      ((GaugeSystem.tensor Λ link' matter').gauge g : Module.End 𝕜 _) (tensorCongr z w ψ) := by
  refine LinearMap.congr_fun (f := (tensorCongr z w).toLinearMap ∘ₗ
    ((GaugeSystem.tensor Λ link matter).gauge g : Module.End 𝕜 _))
    (g := ((GaugeSystem.tensor Λ link' matter').gauge g : Module.End 𝕜 _) ∘ₗ
      (tensorCongr z w).toLinearMap) (lattice_hom_ext fun m l ↦ ?_) ψ
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, GaugeSystem.tensor_gauge_tprod,
    tensorCongr_tprod, hz]
  congr 2
  funext e
  change w e (((link e).left _ : Module.End 𝕜 (ML e)) (((link e).right _ : Module.End 𝕜 (ML e)) _))
    = ((link' e).left _ : Module.End 𝕜 (ML' e)) (((link' e).right _ : Module.End 𝕜 (ML' e)) _)
  rw [(hw e).left, (hw e).right]

/-- **The physical states correspond.** -/
theorem map_tensorCongr_physical :
    (GaugeSystem.tensor Λ link matter).physical.map (tensorCongr z w).toLinearMap =
      (GaugeSystem.tensor Λ link' matter').physical := by
  ext φ
  obtain ⟨ψ, rfl⟩ := (tensorCongr z w).surjective φ
  rw [GaugeSystem.mem_physical_iff]
  constructor
  · rintro ⟨ψ', hψ, h⟩ g
    obtain rfl := (tensorCongr z w).injective h
    rw [← tensorCongr_gauge hw hz, (GaugeSystem.mem_physical_iff _ _).1 hψ g]
  · intro h
    refine ⟨ψ, (GaugeSystem.mem_physical_iff _ _).2 fun g ↦ (tensorCongr z w).injective ?_, rfl⟩
    rw [tensorCongr_gauge hw hz, h g]

end Wilson

end Lattice

section Basis

variable {V E : Type*} [Finite V] [Finite E]
  {ML ML' : E → Type*} {MM MM' : V → Type*} [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)]
  [∀ e, AddCommGroup (ML' e)] [∀ e, Module ℂ (ML' e)]
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  [∀ v, AddCommGroup (MM' v)] [∀ v, Module ℂ (MM' v)]
  {κM : V → Type*} {κL : E → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
  (bL : ∀ e, Module.Basis (κL e) ℂ (ML e))

/-- **Product bases correspond.** -/
theorem map_productBasis (z : ∀ v, MM v ≃ₗ[ℂ] MM' v) (w : ∀ e, ML e ≃ₗ[ℂ] ML' e) :
    (productBasis bM bL).map (tensorCongr z w) =
      productBasis (fun v ↦ (bM v).map (z v)) fun e ↦ (bL e).map (w e) :=
  Module.Basis.eq_of_apply_eq fun p ↦ by
    rw [Module.Basis.map_apply, productBasis_apply, productBasis_apply, tensorCongr_tprod]
    rfl

end Basis

end LGT

end

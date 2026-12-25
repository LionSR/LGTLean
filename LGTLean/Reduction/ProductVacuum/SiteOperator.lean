/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.ProductIsometry

/-!
# The operators of one site on the square-summable functions of the configuration

Let `S` be a complex vector space with an orthonormal basis `b`, the finite combinations of the
states of a site, and let `A_{ij}` be a finite matrix of operators on `S` with

  `Σ_i ⟨A_{ij} f, A_{ij'} f'⟩ = δ_{jj'} ⟨f, f'⟩`,

for example the multiplications by the matrix elements of a unitary representation. Then `A_{ij}`
extends to a contraction of the Hilbert space of the site, and acts as a bounded operator
`A_{ij}(t)` on `ℓ²(𝔼 → κ)` at the site `t` (`ManyBody.siteOperator`), with the matrix elements
`⟨x|A_{ij}(t)|y⟩ = ⟨x_t|A_{ij}|y_t⟩` for `x = y` outside `t`, an operator on the site `t`
(`ManyBody.siteOperator_mem`).

This file mentions no gauge theory and belongs in QICLean.
-/

open LGT
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

variable {𝔼 S κ I : Type*} [AddCommGroup S] [Module ℂ S] [Fintype I] [DecidableEq I]
  {b : Module.Basis κ ℂ S} {A : I → I → Module.End ℂ S}

variable (b A) in
/-- **A matrix of operators whose columns are orthonormal**:
`Σ_i ⟨A_{ij} f, A_{ij'} f'⟩ = δ_{jj'} ⟨f, f'⟩`. -/
def IsIsometricMatrix : Prop :=
  ∀ j j' f f', ∑ i, basisInner b (A i j f) (A i j' f') = if j = j' then basisInner b f f' else 0

/-- The images of the basis vectors under the columns of the matrix are orthonormal. -/
theorem IsIsometricMatrix.orthonormal (hA : IsIsometricMatrix b A) (t : 𝔼) :
    Orthonormal ℂ fun p : I × (𝔼 → κ) ↦
      (WithLp.toLp 2 fun i ↦ productVector b (fun _ ↦ A i p.1) {t} p.2 :
        PiLp 2 fun _ : I ↦ ConfigL2 𝔼 κ) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨j, y⟩ ⟨j', y'⟩
  rw [PiLp.inner_apply]
  simp only [inner_productVector, Finset.prod_singleton, Finset.mem_singleton]
  by_cases h : ∀ s, ¬s = t → y s = y' s
  · rw [Finset.sum_congr rfl fun i _ ↦ ite_eq_left h, hA j j', basisInner_basis]
    have hiff : y t = y' t ↔ y = y' :=
      ⟨fun h' ↦ funext fun s ↦ by by_cases hs : s = t <;> [rw [hs, h']; exact h s hs],
        fun h' ↦ h' ▸ rfl⟩
    simp only [hiff, Prod.mk.injEq]
    split_ifs <;> simp_all
  · rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right h, ite_eq_right]
    exact fun he ↦ h fun s _ ↦ congrFun (Prod.ext_iff.1 he).2 s

/-- **The operator `A_{ij}` at the site `t`** on the square-summable functions of the
configuration. -/
def siteOperator (hA : IsIsometricMatrix b A) (t : 𝔼) (i j : I) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  PiLp.proj 2 (fun _ : I ↦ ConfigL2 𝔼 κ) i ∘L
    (hA.orthonormal t).orthogonalFamily.linearIsometry.toContinuousLinearMap ∘L
    (embedL2 ⟨fun y ↦ (j, y), fun _ _ h ↦ (Prod.ext_iff.1 h).2⟩).toContinuousLinearMap

variable (hA : IsIsometricMatrix b A)

/-- The isometry of an orthonormal family on the basis vectors. -/
private theorem linearIsometry_ketL2 {P 𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    [CompleteSpace 𝓗] {v : P → 𝓗} (hv : Orthonormal ℂ v) (p : P) :
    hv.orthogonalFamily.linearIsometry (ketL2 p) = v p := by
  classical
  rw [ketL2]
  exact (OrthogonalFamily.linearIsometry_apply_single _ _).trans (by simp)

theorem siteOperator_ketL2 (t : 𝔼) (i j : I) (y : 𝔼 → κ) :
    siteOperator hA t i j (ketL2 y) = productVector b (fun _ ↦ A i j) {t} y := by
  rw [siteOperator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_toContinuousLinearMap,
    embedL2_ketL2, linearIsometry_ketL2 (hA.orthonormal t)]
  rfl

/-- The image of a basis vector as a finite sum of basis vectors. -/
theorem siteOperator_ketL2_eq_sum [DecidableEq 𝔼] (t : 𝔼) (i j : I) (y : 𝔼 → κ) :
    siteOperator hA t i j (ketL2 y) =
      (b.repr (A i j (b (y t)))).sum fun m z ↦ z • ketL2 (Function.update y t m) := by
  rw [siteOperator_ketL2]
  ext x
  rw [← inner_ketL2 x (Finsupp.sum _ _), Finsupp.sum, inner_sum]
  simp only [inner_smul_right, inner_ketL2, ketL2_apply]
  by_cases h : ∀ s, ¬s = t → x s = y s
  · rw [productVector_apply fun s hs ↦ h s fun h' ↦ hs (by simp [h']), Finset.prod_singleton]
    have h1 : ∀ m, x = Function.update y t m ↔ m = x t := fun m ↦ by
      constructor
      · intro hx
        rw [hx, Function.update_self]
      · rintro rfl
        funext s
        by_cases hs : s = t
        · rw [hs, Function.update_self]
        · rw [Function.update_of_ne hs, h s hs]
    refine (Eq.trans (Finset.sum_eq_single (x t) (fun m _ hm ↦ ?_) fun hm ↦ ?_) ?_).symm
    · rw [ite_eq_right fun hx ↦ hm ((h1 m).1 hx), mul_zero]
    · rw [Finsupp.notMem_support_iff.1 hm, zero_mul]
    · rw [ite_eq_left ((h1 _).2 rfl), mul_one]
  · push Not at h
    obtain ⟨s, hs, hne⟩ := h
    rw [productVector_apply_of_ne ⟨s, by simpa using hs, hne⟩]
    refine (Finset.sum_eq_zero fun m _ ↦ ?_).symm
    rw [ite_eq_right, mul_zero]
    exact fun hx ↦ hne (by rw [hx, Function.update_of_ne hs])

/-- **The matrix elements of the operator.** -/
theorem siteOperator_apply (t : 𝔼) (i j : I) {x y : 𝔼 → κ} (h : ∀ s ≠ t, x s = y s) :
    siteOperator hA t i j (ketL2 y) x = b.repr (A i j (b (y t))) (x t) := by
  rw [siteOperator_ketL2, productVector_apply fun s hs ↦ h s fun h' ↦ hs (by simp [h']),
    Finset.prod_singleton]

theorem siteOperator_apply_of_ne (t : 𝔼) (i j : I) {x y : 𝔼 → κ} (h : ∃ s ≠ t, x s ≠ y s) :
    siteOperator hA t i j (ketL2 y) x = 0 := by
  obtain ⟨s, hs, hne⟩ := h
  rw [siteOperator_ketL2, productVector_apply_of_ne ⟨s, by simpa using hs, hne⟩]

/-- **The operator is an operator on the site `t`.** -/
theorem siteOperator_mem (t : 𝔼) (i j : I) :
    siteOperator hA t i j ∈ (configNet 𝔼 κ).region {t} := by
  refine mem_configNet_region_iff.2 ⟨fun x y ⟨s, hs, h⟩ ↦
    siteOperator_apply_of_ne hA t i j ⟨s, by simpa using hs, h⟩, fun x y x' y' hx hy hxy hxy' ↦ ?_⟩
  rw [siteOperator_apply hA t i j fun s hs ↦ hxy s (by simpa using hs),
    siteOperator_apply hA t i j fun s hs ↦ hxy' s (by simpa using hs), hx t (by simp),
    hy t (by simp)]

end ManyBody

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SiteRelabelling
import LGTLean.Reduction.SiteProductSymmetry

/-!
# Product states that are fixed by a product of unitary operators

Let every site carry the space `M` with the basis `B`, and let `v_s` be a vector of `M` for every
site. The product state of the `v_s` is a finitely supported function of the configurations
(`LGT.LocalCutoff.productState`). **If every `A_s` is unitary and fixes `v_s`, the product of the
`A_s` fixes the product state** (`LGT.LocalCutoff.IsSiteProduct.extendL2_productState`).

For a gauge theory the `A_s` are the factors of a gauge transformation, and the product state is a
gauge-invariant trial state: no flux on the links, and an invariant state of the matter at every
vertex.

A permutation of the sites permutes the factors of a product of operators
(`LGT.LocalCutoff.IsSiteProduct.relabel`).

The statements mention no gauge theory; the file moves to QICLean with
`LGTLean.Reduction.SiteProductSymmetry`.
-/

open ManyBody LGT.FluxTail
open scoped lp

noncomputable section

namespace LGT

namespace LocalCutoff

variable {𝔼 κ M : Type*} [Fintype 𝔼] [AddCommGroup M] [Module ℂ M] (B : Module.Basis κ ℂ M)

theorem finite_support_productState (v : 𝔼 → M) :
    (Function.support fun k : 𝔼 → κ ↦ ∏ s, B.repr (v s) (k s)).Finite := by
  refine (Set.Finite.pi' (t := fun s ↦ {l | B.repr (v s) l ≠ 0}) fun s ↦ ?_).subset
    fun k hk s ↦ Finset.prod_ne_zero_iff.1 hk s (Finset.mem_univ s)
  exact (B.repr (v s)).support.finite_toSet.subset fun l hl ↦ Finsupp.mem_support_iff.2 hl

/-- **The product state** `k ↦ ∏_s v_s(k_s)`. -/
def productState (v : 𝔼 → M) : ConfigL2 𝔼 κ :=
  ⟨fun k ↦ ∏ s, B.repr (v s) (k s), memℓp_two_of_finite (finite_support_productState B v)⟩

theorem productState_apply (v : 𝔼 → M) (k : 𝔼 → κ) :
    productState B v k = ∏ s, B.repr (v s) (k s) := rfl

theorem finite_support_coe_productState (v : 𝔼 → M) :
    (Function.support (productState B v)).Finite :=
  finite_support_productState B v

theorem productState_ne_zero {v : 𝔼 → M} (hv : ∀ s, v s ≠ 0) : productState B v ≠ 0 := by
  have h1 (s) : ∃ l, B.repr (v s) l ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv s (B.repr.injective (by rw [map_zero]; exact Finsupp.ext hcon))
  choose k hk using h1
  intro h0
  have h2 := productState_apply B v k
  rw [h0] at h2
  exact Finset.prod_ne_zero_iff.2 (fun s _ ↦ hk s) h2.symm

variable {B}

/-- **A permutation `τ` of the sites and a product of operators**: the factor at `τ s` is the one at
`s` before. -/
theorem IsSiteProduct.relabel {X : Module.End ℂ ((𝔼 → κ) →₀ ℂ)} {A A' : 𝔼 → Module.End ℂ M}
    (h : IsSiteProduct B X A) (τ : Equiv.Perm 𝔼) (hA : ∀ s, A' (τ s) = A s) :
    IsSiteProduct B ((relabelEquiv κ τ).conjAlgEquiv ℂ X) A' := fun x y ↦ by
  have h2 : (relabelEquiv κ τ).symm (configBasisL2 𝔼 κ y) = configBasisL2 𝔼 κ (y ∘ τ) := by
    rw [LinearEquiv.symm_apply_eq, relabelEquiv_basis]
    exact congrArg _ (funext fun s ↦ congrArg y (τ.apply_symm_apply s).symm)
  have h3 (z : (𝔼 → κ) →₀ ℂ) : (configBasisL2 𝔼 κ).repr (relabelEquiv κ τ z) x =
      (configBasisL2 𝔼 κ).repr z (x ∘ τ) := by
    have h4 := congrArg (fun φ : ConfigL2 𝔼 κ ↦ φ x) (relabelL2_toL2 τ z)
    simp only [relabelL2_apply, toL2_apply] at h4
    exact h4.symm
  rw [LinearEquiv.conjAlgEquiv_apply]
  change (configBasisL2 𝔼 κ).repr (relabelEquiv κ τ (X ((relabelEquiv κ τ).symm
    (configBasisL2 𝔼 κ y)))) x = _
  rw [h2, h3, h, ← Equiv.prod_comp τ fun s ↦ B.repr (A' s (B (y s))) (x s)]
  exact Finset.prod_congr rfl fun s _ ↦ by rw [hA]; rfl


/-- **A product of unitary operators that fix the factors fixes the product state.** -/
theorem IsSiteProduct.extendL2_productState {X X' : Module.End ℂ ((𝔼 → κ) →₀ ℂ)}
    {A A' : 𝔼 → Module.End ℂ M} (h : IsSiteProduct B X A) (h' : IsSiteProduct B X' A')
    (hA : ∀ s, IsAdjoint B (A s) (A' s)) (hA1 : ∀ s, A' s * A s = 1) (hA2 : ∀ s, A s * A' s = 1)
    {v : 𝔼 → M} (hv : ∀ s, A s (v s) = v s) :
    extendL2 (configBasisL2 𝔼 κ) X (productState B v) = productState B v := by
  classical
  refine lp.ext (funext fun x ↦ ?_)
  rw [h.extendL2_apply h' hA hA1 hA2 x (t := fun s ↦ (B.repr (v s)).support ∪
    (B.repr (A' s (B (x s)))).support) fun s l hl ↦ Finset.mem_union_right _
      (Finsupp.mem_support_iff.2 fun h0 ↦ hl ?_)]
  · simp only [productState_apply, ← Finset.prod_mul_distrib]
    rw [← Finset.prod_univ_sum (f := fun s l ↦ B.repr (A s (B l)) (x s) * B.repr (v s) l)]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    have h1 : v s = ∑ l ∈ (B.repr (v s)).support ∪ (B.repr (A' s (B (x s)))).support,
        B.repr (v s) l • B l := by
      conv_lhs => rw [← B.linearCombination_repr (v s)]
      rw [Finsupp.linearCombination_apply]
      exact Finsupp.sum_of_support_subset _ Finset.subset_union_left _ fun l _ ↦ zero_smul ℂ _
    conv_rhs => rw [← hv s, h1]
    rw [map_sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  · rw [← star_eq_zero, isAdjoint_iff.1 (hA s), h0]

end LocalCutoff

end LGT

end

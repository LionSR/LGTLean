/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConfigurationSpace

/-!
# Relabelling the sites of a local operator

For a bijection `e : E ≃ E'` of sets of sites, possibly infinite, `ManyBody.relabelOperator e` maps
a bounded operator `O` on `ℓ²(E → κ)` to the operator on `ℓ²(E' → κ)` that acts in the same way
after the relabelling. If `O` is an operator on the finite region `A ⊆ E`, that is, `O` belongs to
the region `A` of the net `ManyBody.configNet E κ`, then the result depends only on the restriction
of `e` to `A`. Hence a translation of an infinite lattice and one of a finite box with periodic
boundary conditions give the same operator whenever they agree on `A`.

## Main results

* `ManyBody.relabelOperator_eq_of_eqOn`: the dependence on the restriction to `A` only.
* `ManyBody.relabelOperator_trans`, `ManyBody.relabelOperator_refl`: functoriality.
-/

open scoped lp

noncomputable section

namespace ManyBody

variable {E E' E'' κ : Type*} {A : Finset E} {O : ConfigL2 E κ →L[ℂ] ConfigL2 E κ}

/-- If `O` is an operator on the region `A` and the bijections `e` and `f` agree on `A`, then
relabelling by `e` and by `f` gives the same operator. -/
theorem relabelOperator_eq_of_eqOn {e f : E ≃ E'} (h : ∀ a ∈ A, e a = f a)
    (hO : O ∈ (configNet E κ).region A) : relabelOperator e O = relabelOperator f O := by
  rw [mem_configNet_region_iff] at hO
  refine ext_ketL2 fun y ↦ ?_
  ext x
  rw [relabelOperator_ketL2_apply, relabelOperator_ketL2_apply]
  have hm : ∀ t, e t ∈ e '' (A : Set E) ↔ t ∈ A := fun t ↦
    e.injective.mem_set_image
  have hm' : ∀ t, f t ∈ e '' (A : Set E) ↔ t ∈ A := by
    rw [Set.image_congr (show Set.EqOn e f (A : Set E) from h)]
    exact fun t ↦ f.injective.mem_set_image
  by_cases ha : ∀ t ∉ e '' (A : Set E), x t = y t
  · exact hO.2 _ _ _ _ (fun a ha ↦ congrArg x (h a ha)) (fun a ha ↦ congrArg y (h a ha))
      (fun t ht ↦ ha _ (mt (hm t).1 ht)) (fun t ht ↦ ha _ (mt (hm' t).1 ht))
  · push Not at ha
    obtain ⟨t, ht, hxy⟩ := ha
    have hn : e.symm t ∉ A := fun h₁ ↦ ht ⟨_, h₁, e.apply_symm_apply _⟩
    have hn' : f.symm t ∉ A := fun h₁ ↦ ht ⟨_, h₁, (h _ h₁).trans (f.apply_symm_apply _)⟩
    rw [hO.1 _ _ ⟨e.symm t, hn, by simpa using hxy⟩,
      hO.1 _ _ ⟨f.symm t, hn', by simpa using hxy⟩]

/-- Relabelling by a composition is the composition of the relabellings. -/
theorem relabelOperator_trans (e : E ≃ E') (f : E' ≃ E'') (O : ConfigL2 E κ →L[ℂ] ConfigL2 E κ) :
    relabelOperator (e.trans f) O = relabelOperator f (relabelOperator e O) := by
  refine ext_ketL2 fun y ↦ ?_
  ext x
  rw [relabelOperator_ketL2_apply, relabelOperator_ketL2_apply, relabelOperator_ketL2_apply]
  rfl

/-- Relabelling by the identity changes nothing. -/
theorem relabelOperator_refl (O : ConfigL2 E κ →L[ℂ] ConfigL2 E κ) :
    relabelOperator (Equiv.refl E) O = O := by
  refine ext_ketL2 fun y ↦ ?_
  ext x
  rw [relabelOperator_ketL2_apply]
  rfl

end ManyBody

end

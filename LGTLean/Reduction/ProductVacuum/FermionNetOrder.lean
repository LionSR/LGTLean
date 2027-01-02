/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.FermionNet

/-!
# The net of the even operators and the direction of the strings

The strings of the fermion operators at a site run through the sites before it, or through the
sites after it. `LGT.ProductVacuum.fermionRegion_swap`: **the algebras of the even operators of a
region are the same for both choices.**
-/

open ManyBody
open scoped lp

noncomputable section

namespace LGT

namespace ProductVacuum

variable {𝔼 κ : Type*} [Fintype 𝔼] [DecidableEq 𝔼] {p : 𝔼 → κ → ZMod 2} {r r' : 𝔼 → 𝔼 → Prop}
  [DecidableRel r] [DecidableRel r']

theorem cutExponent_swap (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r) (h : ∀ e e', r' e e' ↔ r e' e)
    (S : Finset 𝔼) (x : 𝔼 → κ) : cutExponent p r' S x =
      cutExponent p r S x + (∑ e ∈ Sᶜ, p e (x e)) * ∑ e ∈ S, p e (x e) := by
  have h1 : cutExponent p r' S x = pairExponent p r S Sᶜ x := by
    rw [cutExponent, pairExponent, pairExponent, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e' _ ↦ ?_
    simp only [h, mul_comm]
  rw [h1, ← pairExponent_add_pairExponent hr (disjoint_compl_right (a := S)) x, cutExponent]
  linear_combination -(CharTwo.add_self_eq_zero (pairExponent p r Sᶜ S x))

/-- One of the two inclusions. -/
theorem fermionRegion_le_of_swap (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r)
    (h : ∀ e e', r' e e' ↔ r e' e) (S : Finset 𝔼) : fermionRegion p r S ≤ fermionRegion p r' S := by
  intro O hO
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_fermionRegion_iff.1 hO
  have key : ∀ x y : 𝔼 → κ, (∀ e ∉ S, x e = y e) →
      paritySign (cutExponent p r' S x + cutExponent p r' S y) * O (ketL2 y) x =
        paritySign (cutExponent p r S x + cutExponent p r S y) * O (ketL2 y) x := fun x y hxy ↦ by
    by_cases h0 : O (ketL2 y) x = 0
    · rw [h0, mul_zero, mul_zero]
    have h4 : ∑ e ∈ Sᶜ, p e (x e) = ∑ e ∈ Sᶜ, p e (y e) :=
      Finset.sum_congr rfl fun e he ↦ by rw [hxy e (Finset.mem_compl.1 he)]
    have h5 : ∑ e ∈ S, p e (x e) = ∑ e ∈ S, p e (y e) := by
      have h6 : ∑ e, p e (x e) = ∑ e, p e (y e) := h3 x y h0
      rw [← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S, h4] at h6
      exact add_right_cancel h6
    congr 2
    rw [cutExponent_swap hr h, cutExponent_swap hr h, h4, h5]
    linear_combination CharTwo.add_self_eq_zero ((∑ e ∈ Sᶜ, p e (y e)) * ∑ e ∈ S, p e (y e))
  refine mem_fermionRegion_iff.2 ⟨⟨h1, fun x y x' y' hx hy hxy hxy' ↦ ?_⟩, h3⟩
  rw [key x y hxy, key x' y' hxy']
  exact h2 x y x' y' hx hy hxy hxy'

/-- **The even operators of a region do not depend on the direction of the strings.** -/
theorem fermionRegion_swap (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r)
    (hr' : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r') (h : ∀ e e', r' e e' ↔ r e' e) (S : Finset 𝔼) :
    fermionRegion p r S = fermionRegion p r' S :=
  le_antisymm (fermionRegion_le_of_swap hr h S)
    (fermionRegion_le_of_swap hr' (fun e e' ↦ (h e' e).symm) S)

end ProductVacuum

end LGT

end

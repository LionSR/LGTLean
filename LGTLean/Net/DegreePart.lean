/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpinFlipSum
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# The part of a spin wave function with a given number of spins up as a polynomial

A function of the configurations of finitely many spins, restricted to the configurations with `d`
spins up, is a polynomial of degree `d`, linear in one variable for each spin
(`ManyBody.degreePart`). If the function has no component of maximal total spin on a cell
(`ManyBody.cellSum_eq_zero`), the polynomial vanishes where the variables of the cell are equal
(`ManyBody.sum_powersetCard_eq_zero`).

The file also has the compatibility of the reversal of all spins with the sum of the spin flips and
with the vanishing on constant configurations.
-/

open Finset

noncomputable section

namespace ManyBody

variable {A : Type*} [DecidableEq A] [Fintype A]

/-- The reversal of all spins commutes with the sum of the spin flips. -/
theorem flipSum_flipAll (ψ : Finset A → ℂ) : flipSum (flipAll ψ) = flipAll (flipSum ψ) := by
  funext σ
  simp only [flipSum_apply, flipAll_apply]
  refine sum_congr rfl fun a _ ↦ congrArg ψ ?_
  ext b
  simp only [mem_compl, mem_symmDiff, mem_singleton]
  tauto

/-- The reversal of all spins preserves the vanishing on the constant configurations. -/
theorem VanishesOnConstant.flipAll {ι : Type*} {cell : ι → Finset A} {ψ : Finset A → ℂ}
    (h : VanishesOnConstant cell ψ) : VanishesOnConstant cell (flipAll ψ) := fun b σ hσ ↦ by
  refine h b σᶜ ?_
  rcases hσ with hσ | hσ
  · exact .inr fun a ha ↦ mem_compl.mpr (disjoint_left.mp hσ ha)
  · exact .inl (disjoint_left.mpr fun a ha h ↦ mem_compl.mp h (hσ ha))

/-- **The part of a wave function with `d` spins up as a polynomial.** -/
def degreePart (ψ : Finset A → ℂ) (d : ℕ) : MvPolynomial (A ⊕ Empty) ℂ :=
  ∑ τ ∈ univ.powersetCard d, MvPolynomial.C (ψ τ) * ∏ a ∈ τ, MvPolynomial.X (Sum.inl a)

omit [DecidableEq A] in
theorem eval_degreePart (ψ : Finset A → ℂ) (d : ℕ) (x : A ⊕ Empty → ℂ) :
    MvPolynomial.eval x (degreePart ψ d) =
      ∑ τ ∈ univ.powersetCard d, ψ τ * ∏ a ∈ τ, x (Sum.inl a) := by
  simp [degreePart, map_sum, map_prod]

omit [DecidableEq A] in
theorem totalDegree_degreePart_le (ψ : Finset A → ℂ) (d : ℕ) :
    (degreePart ψ d).totalDegree ≤ d := by
  refine MvPolynomial.totalDegree_finsetSum_le fun τ hτ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  simp [(mem_powersetCard.mp hτ).2]

omit [DecidableEq A] in
theorem degreePart_ne_zero {ψ : Finset A → ℂ} {σ : Finset A} (h : ψ σ ≠ 0) :
    degreePart ψ #σ ≠ 0 := fun h0 ↦ by
  classical
  have h1 := eval_degreePart ψ #σ (Sum.elim (fun a ↦ if a ∈ σ then 1 else 0) fun _ ↦ 0)
  rw [h0, map_zero, sum_eq_single σ (fun τ hτ hne ↦ ?_) (by simp)] at h1
  · have h2 : ∏ a ∈ σ, (Sum.elim (fun a ↦ if a ∈ σ then (1 : ℂ) else 0) (fun _ ↦ 0) :
        A ⊕ Empty → ℂ) (Sum.inl a) = 1 := prod_eq_one fun a ha ↦ by simp [ha]
    rw [h2, mul_one] at h1
    exact h h1.symm
  · obtain ⟨a, haτ, haσ⟩ : ∃ a ∈ τ, a ∉ σ := by
      by_contra hc
      push Not at hc
      exact hne (eq_of_subset_of_card_le hc (mem_powersetCard.mp hτ).2.ge)
    rw [prod_eq_zero haτ (by simp [haσ]), mul_zero]

/-- If the sums over a cell vanish, the polynomial vanishes where the variables of the cell are
equal. -/
theorem sum_powersetCard_eq_zero {ψ : Finset A → ℂ} {c : Finset A}
    (h : ∀ k ρ, Disjoint c ρ → cellSum c ρ k ψ = 0) (d : ℕ) {x : A → ℂ} {t : ℂ}
    (hx : ∀ a ∈ c, x a = t) : ∑ τ ∈ univ.powersetCard d, ψ τ * ∏ a ∈ τ, x a = 0 := by
  rw [← sum_fiberwise_of_maps_to (t := univ) (g := fun τ ↦ τ \ c) fun _ _ ↦ mem_univ _]
  refine sum_eq_zero fun ρ _ ↦ ?_
  by_cases hρ : Disjoint c ρ ∧ #ρ ≤ d
  · have h1 := h (d - #ρ) ρ hρ.1
    rw [← mul_zero ((∏ a ∈ ρ, x a) * t ^ (d - #ρ)), ← h1, cellSum, mul_sum]
    symm
    refine sum_nbij' (fun κ ↦ ρ ∪ κ) (fun τ ↦ τ ∩ c) ?_ ?_ ?_ ?_ ?_
    · intro κ hκ
      rw [mem_powersetCard] at hκ
      have h2 : Disjoint ρ κ := (hρ.1.mono_left hκ.1).symm
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, card_union_of_disjoint h2,
        hκ.2]
      refine ⟨by omega, ?_⟩
      rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hκ.1, union_empty,
        sdiff_eq_self_of_disjoint hρ.1.symm]
    · intro τ hτ
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hτ ⊢
      have h2 := card_sdiff_add_card_inter τ c
      rw [hτ.2, hτ.1] at h2
      exact ⟨inter_subset_right, by omega⟩
    · intro κ hκ
      rw [mem_powersetCard] at hκ
      rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hρ.1.symm, empty_union,
        inter_eq_left.mpr hκ.1]
    · intro τ hτ
      simp only [mem_filter] at hτ
      rw [← hτ.2, sdiff_union_inter]
    · intro κ hκ
      rw [mem_powersetCard] at hκ
      rw [prod_union (hρ.1.mono_left hκ.1).symm, prod_congr rfl fun a ha ↦ hx a (hκ.1 ha),
        prod_const, hκ.2]
      ring
  · refine sum_eq_zero fun τ hτ ↦ absurd ?_ hρ
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hτ
    rw [← hτ.2, ← hτ.1]
    exact ⟨disjoint_sdiff, card_le_card sdiff_subset⟩

end ManyBody

end

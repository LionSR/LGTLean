/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Sums for two copies with many layers

Lemmas for the use of `LGTLean/Net/SurfaceLayers.lean` with two copies of a random configuration.

* `LGT.ChainCount.sum_many_le`: **the weight of the configurations with at least `N` bad sites**, if
  the weight of those in which given sites are bad has a factor `u` for each of them.
* `LGT.ChainCount.sum_two_le`: a sum over two independent copies.
* `LGT.ChainCount.card_le_of_param`: a bound for the number of elements of a set by parameters.
* `LGT.ChainCount.decay_sixteen`, `LGT.ChainCount.add_three_le`: the decay with the number of the
  slabs, and the sum of the three parts of the estimate.
-/

open Finset Function

namespace LGT.ChainCount

/-- A bound for the number of elements of a set, if they are determined by a parameter. -/
theorem card_le_of_param {I Y : Type*} [Fintype I] [Fintype Y] {S : Finset I}
    (F : I → Y → Prop) (h : ∀ i ∈ S, ∃ y, F i y) (hF : ∀ i i' y, F i y → F i' y → i = i') :
    #S ≤ Fintype.card Y := by
  classical
  have h1 : ∀ i : S, ∃ y, F i.val y := fun i ↦ h _ i.property
  choose f hf using h1
  have h2 : Injective f := fun i i' hii ↦ Subtype.ext (hF _ _ _ (hf i) (hii ▸ hf i'))
  have h3 := Fintype.card_le_of_injective f h2
  rwa [Fintype.card_coe] at h3

open scoped Classical in
/-- **Many bad sites**, if each of them costs a factor. -/
theorem sum_many_le {Ω J : Type*} [Fintype Ω] [Fintype J] {W : Ω → ℝ} (hW : ∀ ω, 0 ≤ W ω)
    {bad : Ω → J → Prop} {Z u : ℝ}
    (hbad : ∀ A : Finset J, (∑ ω, if ∀ j ∈ A, bad ω j then W ω else 0) ≤ Z * u ^ #A) (hZ : 0 ≤ Z)
    (hu : 0 ≤ u) (N : ℕ) : (∑ ω, if N ≤ #{j | bad ω j} then W ω else 0) ≤
      2 ^ Fintype.card J * (Z * u ^ N) := by
  calc _ ≤ ∑ ω, ∑ A ∈ powersetCard N (univ : Finset J),
        (if ∀ j ∈ A, bad ω j then W ω else 0) := sum_le_sum fun ω _ ↦ by
        have h0 : ∀ A : Finset J, 0 ≤ if ∀ j ∈ A, bad ω j then W ω else 0 := fun A ↦ by
          split_ifs
          exacts [hW ω, le_rfl]
        split_ifs with h
        · obtain ⟨A, hA, hAN⟩ := exists_subset_card_eq h
          refine le_trans (le_of_eq ?_) (single_le_sum (fun A _ ↦ h0 A)
            (mem_powersetCard.2 ⟨subset_univ A, hAN⟩))
          rw [ite_eq_left fun j hj ↦ (mem_filter.1 (hA hj)).2]
        · exact sum_nonneg fun A _ ↦ h0 A
    _ = ∑ A ∈ powersetCard N (univ : Finset J),
        ∑ ω, (if ∀ j ∈ A, bad ω j then W ω else 0) := sum_comm
    _ ≤ ∑ _A ∈ powersetCard N (univ : Finset J), Z * u ^ N := sum_le_sum fun A hA ↦ by
        rw [← (mem_powersetCard.1 hA).2]
        exact hbad A
    _ ≤ _ := by
        rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.choose_le_two_pow _ _

/-- Two independent copies. -/
theorem sum_two {Ω : Type*} [Fintype Ω] (F₀ F₁ : Ω → ℝ) :
    ∑ x : Fin 2 → Ω, F₀ (x 0) * F₁ (x 1) = (∑ ω, F₀ ω) * ∑ ω, F₁ ω := by
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (finTwoArrowEquiv Ω) _ _ fun x ↦ rfl

theorem sum_two_le {Ω : Type*} [Fintype Ω] {F₀ F₁ : Ω → ℝ} (h₀ : ∀ ω, 0 ≤ F₀ ω)
    (h₁ : ∀ ω, 0 ≤ F₁ ω) {A B : ℝ} (hA : ∑ ω, F₀ ω ≤ A) (hB : ∑ ω, F₁ ω ≤ B) :
    ∑ x : Fin 2 → Ω, F₀ (x 0) * F₁ (x 1) ≤ A * B := by
  rw [sum_two]
  exact mul_le_mul hA hB (sum_nonneg fun ω _ ↦ h₁ ω) ((sum_nonneg fun ω _ ↦ h₀ ω).trans hA)

/-- The decay with `16 j` slabs, if it is known for `16` slabs. -/
theorem decay_sixteen {y s : ℝ} (hy : 0 ≤ y) (h : y ≤ Real.exp (-(16 * s))) (j : ℕ) :
    y ^ j ≤ Real.exp (2 * s) * Real.exp (-(s * ((16 * j : ℕ) + 2))) := by
  calc y ^ j ≤ Real.exp (-(16 * s)) ^ j := pow_le_pow_left₀ hy h j
    _ = _ := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring

/-- The sum of the three parts. -/
theorem add_three_le {A D P R B F Y Y' a₁ b₁ a₂ b₂ : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P)
    (hR : 0 ≤ R) (h₁ : 0 ≤ a₁ * b₁) (h₂ : 0 ≤ a₂ * b₂) (hF : 0 ≤ F) (hY : 0 ≤ Y) (hYD : Y ≤ D * P)
    (k₁ : a₁ * b₁ ≤ R) (k₂ : a₂ * b₂ ≤ B * R) (k₃ : Y' ≤ F * P * R) :
    A * a₁ * (Y ^ 2 * b₁) + a₂ * (Y ^ 2 * b₂) + 2 * (Y' * Y) ≤
      A * (D * P) ^ 2 * R + (D * P) ^ 2 * (B * R) + 2 * (F * P * R * (D * P)) := by
  have h3 : Y ^ 2 ≤ (D * P) ^ 2 := pow_le_pow_left₀ hY hYD 2
  calc _ = A * Y ^ 2 * (a₁ * b₁) + Y ^ 2 * (a₂ * b₂) + 2 * (Y' * Y) := by ring
    _ ≤ _ := by gcongr

end LGT.ChainCount

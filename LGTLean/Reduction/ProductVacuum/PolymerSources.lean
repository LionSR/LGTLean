/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.ThermalDecay

/-!
# Two sources in a polymer expansion

Let `A C` be numbers for the finite sets `C` of polymers `γ` with the sites `J γ`, multiplicative
for sets without a common site, with `|A C| ≤ Π_{γ ∈ C} v γ` and small `v`. Let `s₀` and `s₁` be two
polymers at one site each, the *sources*. The sums `S₀₀`, `S₁₀`, `S₀₁`, `S₁₁` over the sets that
contain none of the sources, at most `s₀`, at most `s₁`, and any of them satisfy

`|S₁₁ S₀₀ - S₁₀ S₀₁| ≤ C e^{-ℓ} |S₀₀| |S₀₁|`

with the distance `ℓ` of the sources (`LGT.ProductVacuum.norm_sourceSum_mul_sub_le`), and `C` an
absolute constant. This is `LGT.ProductVacuum.IsSmallActivity.norm_mul_sub_mul_le` for the gas of
the connected sets of polymers.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset ManyBody

noncomputable section

namespace LGT

namespace ProductVacuum

variable {Γ W : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype W] [DecidableEq W]

/-- The numbers of the sets of polymers that contain `s₀` only if `p₀`, and `s₁` only if `p₁`. -/
def sourceActivity (A : Finset Γ → ℂ) (s₀ s₁ : Γ) (p₀ p₁ : Prop) [Decidable p₀] [Decidable p₁]
    (C : Finset Γ) : ℂ :=
  if (s₀ ∈ C → p₀) ∧ (s₁ ∈ C → p₁) then A C else 0

/-- **Two sources in a polymer expansion.** -/
theorem norm_sourceSum_mul_sub_le {J : Γ → Finset W} {v : Γ → ℝ} {A : Finset Γ → ℂ} {s₀ s₁ : Γ}
    {x y : W} (hx : J s₀ = {x}) (hy : J s₁ = {y}) (hJ : ∀ γ, (J γ).Nonempty) (hv : ∀ γ, 0 ≤ v γ)
    (h1 : A ∅ = 1)
    (hA : ∀ C C', Disjoint (C.biUnion J) (C'.biUnion J) → A (C ∪ C') = A C * A C')
    (hAv : ∀ C, ‖A C‖ ≤ ∏ γ ∈ C, v γ)
    (hsmall : ∀ w, ∑ γ with w ∈ J γ, v γ * Real.exp (4 * #(J γ)) ≤ 1 / 16) {d : W → ℕ} {ℓ : ℕ}
    (hd : ∀ γ, IsGapless d (J γ)) (hdy : d y = 0) (hdx : ℓ ≤ d x) :
    ‖(∑ C, sourceActivity A s₀ s₁ True True C) * (∑ C, sourceActivity A s₀ s₁ False False C) -
      (∑ C, sourceActivity A s₀ s₁ True False C) * ∑ C, sourceActivity A s₀ s₁ False True C‖ ≤
        32 * Real.exp 3 * Real.exp (-ℓ) * (‖∑ C, sourceActivity A s₀ s₁ False False C‖ *
          ‖∑ C, sourceActivity A s₀ s₁ False True C‖) := by
  classical
  set w : (p₀ p₁ : Prop) → [Decidable p₀] → [Decidable p₁] → Finset W → ℂ := fun p₀ p₁ _ _ ↦
    polymerWeight J univ (sourceActivity A s₀ s₁ p₀ p₁) with hw
  set U : Finset W → ℝ := polymerWeight J univ fun C ↦ ∏ γ ∈ C, v γ with hU
  have hU0 : IsSmallActivity U 1 univ := isSmallActivity_polymerWeight (fun γ _ ↦ hv γ)
    zero_le_one (fun e ↦ (sum_le_sum fun γ _ ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
      have : (0 : ℝ) ≤ #(J γ) := Nat.cast_nonneg _
      linarith)) (hv γ)).trans ((hsmall e).trans (by norm_num))) univ
  have hwU : ∀ (p₀ p₁ : Prop) [Decidable p₀] [Decidable p₁] J', ‖w p₀ p₁ J'‖ ≤ U J' :=
    fun p₀ p₁ _ _ J' ↦ by
      refine norm_polymerWeight_le (fun C _ ↦ ?_) J'
      rw [sourceActivity]
      split_ifs
      · exact hAv C
      · rw [norm_zero]
        exact prod_nonneg fun γ _ ↦ hv γ
  have hZ : ∀ (p₀ p₁ : Prop) [Decidable p₀] [Decidable p₁],
      ∑ C, sourceActivity A s₀ s₁ p₀ p₁ C = gasPartition (w p₀ p₁) univ := fun p₀ p₁ _ _ ↦ by
    rw [hw, ← polymerSum_eq_gasPartition (fun γ _ ↦ hJ γ), polymerSum]
    · refine sum_congr ?_ fun C _ ↦ rfl
      ext C
      simp
    · rw [sourceActivity, ite_eq_left ⟨fun h ↦ absurd h (notMem_empty _),
        fun h ↦ absurd h (notMem_empty _)⟩, h1]
    · intro C _ C' _ hC
      rw [sourceActivity, sourceActivity, sourceActivity, hA C C' hC]
      have h2 : ((s₀ ∈ C ∪ C' → p₀) ∧ (s₁ ∈ C ∪ C' → p₁)) ↔
          ((s₀ ∈ C → p₀) ∧ (s₁ ∈ C → p₁)) ∧ ((s₀ ∈ C' → p₀) ∧ (s₁ ∈ C' → p₁)) := by
        simp only [mem_union]
        tauto
      by_cases h3 : (s₀ ∈ C → p₀) ∧ (s₁ ∈ C → p₁)
      · by_cases h4 : (s₀ ∈ C' → p₀) ∧ (s₁ ∈ C' → p₁)
        · rw [ite_eq_left (h2.2 ⟨h3, h4⟩), ite_eq_left h3, ite_eq_left h4]
        · rw [ite_eq_right fun h5 ↦ h4 (h2.1 h5).2, ite_eq_right h4, mul_zero]
      · rw [ite_eq_right fun h5 ↦ h3 (h2.1 h5).1, ite_eq_right h3, zero_mul]
  -- a source changes only the sets that contain its site
  have h₀ : ∀ (p₁ : Prop) [Decidable p₁] {J' : Finset W}, x ∉ J' →
      w True p₁ J' = w False p₁ J' := fun p₁ _ {J'} hJ' ↦ by
    refine sum_congr rfl fun C hC ↦ ?_
    have h2 : s₀ ∉ C := fun h2 ↦ hJ' (by
      rw [← (mem_filter.1 hC).2.2]
      exact mem_biUnion.2 ⟨s₀, h2, by rw [hx]; exact mem_singleton_self x⟩)
    simp only [sourceActivity, h2, false_imp_iff]
  have h₁ : ∀ (p₀ : Prop) [Decidable p₀] {J' : Finset W}, y ∉ J' →
      w p₀ True J' = w p₀ False J' := fun p₀ _ {J'} hJ' ↦ by
    refine sum_congr rfl fun C hC ↦ ?_
    have h2 : s₁ ∉ C := fun h2 ↦ hJ' (by
      rw [← (mem_filter.1 hC).2.2]
      exact mem_biUnion.2 ⟨s₁, h2, by rw [hy]; exact mem_singleton_self y⟩)
    simp only [sourceActivity, h2, false_imp_iff]
  have hy0 : ∀ (p₀ : Prop) [Decidable p₀] {J' : Finset W}, w p₀ True J' ≠ w p₀ False J' →
      ∃ x ∈ J', (d x : ℝ) ≤ 0 := fun p₀ _ {J'} h2 ↦
    ⟨y, by_contra fun h3 ↦ h2 (h₁ p₀ h3), by rw [hdy, Nat.cast_zero]⟩
  have main := hU0.norm_mul_sub_mul_le (d := fun x ↦ (d x : ℝ)) zero_le_one zero_le_one
    (fun e _ ↦ sum_polymerWeight_mul_le hv hsmall e)
    (fun J' _ hJ' x hx y hy ↦ by
      obtain ⟨C, hC, -⟩ := exists_ne_zero_of_sum_ne_zero hJ'
      obtain ⟨-, h1, rfl⟩ := mem_filter.1 hC
      exact_mod_cast (h1.isGapless fun γ _ ↦ hd γ).le_add_card hx hy)
    (hwU False False) (hwU True False) (hwU False True) (hwU True True)
    (A := {x}) (subset_univ _) (fun J' h1 ↦ h₀ False (disjoint_singleton_right.1 h1))
    (fun J' h1 ↦ h₀ True (disjoint_singleton_right.1 h1))
    (fun J' _ h1 ↦ hy0 False h1) (fun J' _ h1 ↦ hy0 True h1)
    (l := ℓ) fun x' hx' ↦ by rw [mem_singleton.1 hx']; exact_mod_cast hdx
  simp only [hZ]
  refine main.trans_eq ?_
  rw [card_singleton]
  norm_num

end ProductVacuum

end LGT

end

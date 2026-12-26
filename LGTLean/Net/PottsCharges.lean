/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PottsCounting
import Mathlib.Analysis.Complex.Basic

/-!
# Correlations of characters and translations in models with many colours

For the weight `b^k`, `b ≥ 1`, `k` the number of the links with equal spins (`LGT.Potts.weight`):

* A function `χ` of the spin at `x` that is multiplied by a number `≠ 1` under a permutation of the
  colours has a correlation with every function of the other spins that is at most the probability
  of an ordered link at `x` (`LGT.Potts.norm_sum_charge_le`): the part of the weight without the
  links at `x` does not contribute.
* The probability that a link is ordered depends on its direction only
  (`LGT.Potts.sum_link_translate`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Function

namespace LGT

namespace Potts

variable {D L : ℕ} [NeZero L] {X : Type*} [Fintype X] [DecidableEq X]

/-- The links at a vertex. -/
def linksAt (x : Fin D → ZMod L) : Finset ((Fin D → ZMod L) × Fin D) :=
  univ.filter fun e ↦ e.1 = x ∨ e.1 + Pi.single e.2 1 = x

/-- **A charge at one vertex** is correlated with the other spins only by ordered links at the
vertex. -/
theorem norm_sum_charge_le {b : ℝ} (hb : 1 ≤ b) {x : Fin D → ZMod L} {χ : X → ℂ}
    (hχ : ∀ s, ‖χ s‖ ≤ 1) {σ : X ≃ X} {ω : ℂ} (hω : ω ≠ 1) (hσ : ∀ s, χ (σ s) = ω * χ s)
    {F : ((Fin D → ZMod L) → X) → ℂ} (hF : ∀ g, ‖F g‖ ≤ 1) (hFx : ∀ g s, F (update g x s) = F g) :
    ‖∑ g : (Fin D → ZMod L) → X, (weight 1 b g : ℂ) * (χ (g x) * F g)‖ ≤
      ∑ g : (Fin D → ZMod L) → X with ∃ e ∈ linksAt x, e ∈ orderedLinks g, weight 1 b g := by
  classical
  have hw : ∀ g : (Fin D → ZMod L) → X, weight 1 b g = b ^ #(orderedLinks g) := fun g ↦ by
    rw [weight, one_pow, one_mul]
  -- the weight without the links at `x`
  set W₀ : ((Fin D → ZMod L) → X) → ℝ := fun g ↦ b ^ #(orderedLinks g \ linksAt x) with hW₀
  have h1 : ∀ g s, W₀ (update g x s) = W₀ g := fun g s ↦ by
    refine congrArg (fun T : Finset ((Fin D → ZMod L) × Fin D) ↦ b ^ #T) ?_
    ext e
    simp only [mem_sdiff, mem_orderedLinks, linksAt, mem_filter, mem_univ, true_and, not_or]
    refine and_congr_left fun ⟨h2, h3⟩ ↦ ?_
    rw [update_of_ne h2, update_of_ne h3]
  have h2 : ∑ g : (Fin D → ZMod L) → X, (W₀ g : ℂ) * (χ (g x) * F g) = 0 := by
    let τ : ((Fin D → ZMod L) → X) ≃ ((Fin D → ZMod L) → X) :=
      Equiv.piCongrRight fun y ↦ if y = x then σ else Equiv.refl X
    have hτ : ∀ g, τ g = update g x (σ (g x)) := fun g ↦ by
      funext y
      by_cases hy : y = x
      · subst hy; simp [τ]
      · simp [τ, hy]
    have h3 : ∑ g : (Fin D → ZMod L) → X, (W₀ g : ℂ) * (χ (g x) * F g) =
        ω * ∑ g : (Fin D → ZMod L) → X, (W₀ g : ℂ) * (χ (g x) * F g) := by
      conv_lhs => rw [← Equiv.sum_comp τ]
      rw [mul_sum]
      refine sum_congr rfl fun g _ ↦ ?_
      rw [hτ, h1, hFx, update_self, hσ]
      ring
    by_contra h4
    exact hω (mul_right_cancel₀ h4 (by rw [← h3, one_mul]))
  have h3 : ∀ g : (Fin D → ZMod L) → X, 0 ≤ weight 1 b g - W₀ g ∧ weight 1 b g - W₀ g ≤
      if ∃ e ∈ linksAt x, e ∈ orderedLinks g then weight 1 b g else 0 := fun g ↦ by
    rw [hw]
    have h4 : W₀ g ≤ b ^ #(orderedLinks g) :=
      pow_le_pow_right₀ hb (card_le_card sdiff_subset)
    refine ⟨sub_nonneg.2 h4, ?_⟩
    split_ifs with h5
    · have : 0 ≤ W₀ g := pow_nonneg (by linarith) _
      linarith
    · have h6 : orderedLinks g \ linksAt x = orderedLinks g := by
        refine sdiff_eq_self_iff_disjoint.2 (disjoint_left.2 fun e he he' ↦ h5 ⟨e, he', he⟩)
      rw [hW₀]
      simp only [h6, sub_self, le_refl]
  have h4 : ∑ g : (Fin D → ZMod L) → X, (weight 1 b g : ℂ) * (χ (g x) * F g) =
      ∑ g : (Fin D → ZMod L) → X, ((weight 1 b g - W₀ g : ℝ) : ℂ) * (χ (g x) * F g) := by
    rw [← sub_zero (∑ g : (Fin D → ZMod L) → X, (weight 1 b g : ℂ) * (χ (g x) * F g)), ← h2,
      ← sum_sub_distrib]
    exact sum_congr rfl fun g _ ↦ by push_cast; ring
  rw [h4, sum_filter]
  refine (norm_sum_le _ _).trans (sum_le_sum fun g _ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h3 g).1]
  refine le_trans (mul_le_of_le_one_right (h3 g).1 ?_) (h3 g).2
  exact (mul_le_mul (hχ _) (hF g) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- **Translations.** -/
theorem sum_link_translate (b : ℝ) (x y : Fin D → ZMod L) (i : Fin D) :
    ∑ g : (Fin D → ZMod L) → X with (x, i) ∈ orderedLinks g, weight 1 b g =
      ∑ g : (Fin D → ZMod L) → X with (y, i) ∈ orderedLinks g, weight 1 b g := by
  classical
  let τ : ((Fin D → ZMod L) → X) ≃ ((Fin D → ZMod L) → X) :=
    (Equiv.addRight (y - x)).arrowCongr (Equiv.refl X) |>.symm
  have hτ : ∀ g z, τ g z = g (z + (y - x)) := fun g z ↦ rfl
  have h1 : ∀ g e, e ∈ orderedLinks (τ g) ↔ (e.1 + (y - x), e.2) ∈ orderedLinks g := fun g e ↦ by
    rw [mem_orderedLinks, mem_orderedLinks, hτ, hτ, add_right_comm]
  have h2 : ∀ g, weight 1 b (τ g) = weight 1 b g := fun g ↦ by
    have h3 : #(orderedLinks (τ g)) = #(orderedLinks g) := by
      refine card_bij (fun e _ ↦ (e.1 + (y - x), e.2)) (fun e he ↦ (h1 g e).1 he)
        (fun e _ e' _ h ↦ ?_) fun e he ↦ ⟨(e.1 - (y - x), e.2), (h1 g _).2 (by simpa using he), by
          simp⟩
      obtain ⟨h4, h5⟩ := Prod.mk.inj h
      exact Prod.ext (add_right_cancel h4) h5
    rw [weight, weight, h3, one_pow, one_pow]
  rw [sum_filter, sum_filter, ← Equiv.sum_comp τ]
  refine sum_congr rfl fun g _ ↦ ?_
  rw [h2]
  refine if_congr ?_ rfl rfl
  rw [h1]
  simp

/-- The mean number of the ordered links is a sum over the directions. -/
theorem sum_weight_mul_card (b : ℝ) (x : Fin D → ZMod L) :
    ∑ g : (Fin D → ZMod L) → X, weight 1 b g * #(orderedLinks g) =
      Fintype.card (Fin D → ZMod L) *
        ∑ i, ∑ g : (Fin D → ZMod L) → X with (x, i) ∈ orderedLinks g, weight 1 b g := by
  classical
  have h1 : ∀ g : (Fin D → ZMod L) → X, weight 1 b g * #(orderedLinks g) =
      ∑ y, ∑ i, if (y, i) ∈ orderedLinks g then weight 1 b g else 0 := fun g ↦ by
    rw [← Fintype.sum_prod_type'
      (f := fun y i ↦ if (y, i) ∈ orderedLinks g then weight 1 b g else 0),
      sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  simp only [h1]
  rw [sum_comm]
  have h2 : ∀ y, ∑ g : (Fin D → ZMod L) → X, ∑ i, (if (y, i) ∈ orderedLinks g then
      weight 1 b g else 0) = ∑ i, ∑ g : (Fin D → ZMod L) → X with (x, i) ∈ orderedLinks g,
        weight 1 b g := fun y ↦ by
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ by rw [← sum_filter, sum_link_translate b y x i]
  rw [sum_congr rfl fun y _ ↦ h2 y, sum_const, card_univ, nsmul_eq_mul]

/-- If the mean fraction of the ordered links is at most `κ`, an ordered link at a given vertex has
a probability of at most `2 κ D`. -/
theorem sum_exists_ordered_le {b κ : ℝ} (hb : 1 ≤ b)
    (h : ∑ g : (Fin D → ZMod L) → X, weight 1 b g * #(orderedLinks g) ≤
      κ * Fintype.card ((Fin D → ZMod L) × Fin D) * ∑ g : (Fin D → ZMod L) → X, weight 1 b g)
    (x : Fin D → ZMod L) :
    ∑ g : (Fin D → ZMod L) → X with ∃ e ∈ linksAt x, e ∈ orderedLinks g, weight 1 b g ≤
      2 * κ * D * ∑ g : (Fin D → ZMod L) → X, weight 1 b g := by
  classical
  have hw : ∀ g : (Fin D → ZMod L) → X, 0 ≤ weight 1 b g := fun g ↦
    mul_nonneg (by simp) (pow_nonneg (by linarith) _)
  have hV : (0 : ℝ) < Fintype.card (Fin D → ZMod L) := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∑ i, ∑ g : (Fin D → ZMod L) → X with (x, i) ∈ orderedLinks g, weight 1 b g ≤
      κ * D * ∑ g : (Fin D → ZMod L) → X, weight 1 b g := by
    rw [sum_weight_mul_card b x, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
    refine le_of_mul_le_mul_left (h.trans (le_of_eq ?_)) hV
    ring
  have h2 : ∑ i, ∑ g : (Fin D → ZMod L) → X with (x - Pi.single i 1, i) ∈ orderedLinks g,
      weight 1 b g = ∑ i, ∑ g : (Fin D → ZMod L) → X with (x, i) ∈ orderedLinks g, weight 1 b g :=
    sum_congr rfl fun i _ ↦ sum_link_translate b _ _ i
  have h3 : ∀ g : (Fin D → ZMod L) → X,
      (if ∃ e ∈ linksAt x, e ∈ orderedLinks g then weight 1 b g else 0) ≤
        ∑ i, ((if (x, i) ∈ orderedLinks g then weight 1 b g else 0) +
          if (x - Pi.single i 1, i) ∈ orderedLinks g then weight 1 b g else 0) := fun g ↦ by
    have h0 : ∀ i, 0 ≤ (if (x, i) ∈ orderedLinks g then weight 1 b g else 0) +
        (if (x - Pi.single i 1, i) ∈ orderedLinks g then weight 1 b g else 0) := fun i ↦
      add_nonneg (by split_ifs <;> simp [hw g]) (by split_ifs <;> simp [hw g])
    split_ifs with hg
    · obtain ⟨⟨y, i⟩, he, ho⟩ := hg
      refine le_trans ?_ (single_le_sum (fun i _ ↦ h0 i) (mem_univ i))
      rcases (mem_filter.1 he).2 with h4 | h4
      · have h5 : y = x := h4
        subst h5
        rw [ite_eq_left ho]
        exact le_add_of_nonneg_right (by split_ifs <;> simp [hw g])
      · have h5 : x - Pi.single i 1 = y := sub_eq_of_eq_add h4.symm
        rw [h5, ite_eq_left ho]
        exact le_add_of_nonneg_left (by split_ifs <;> simp [hw g])
    · exact sum_nonneg fun i _ ↦ h0 i
  rw [sum_filter]
  refine (sum_le_sum fun g _ ↦ h3 g).trans ?_
  rw [sum_comm]
  simp only [sum_add_distrib, ← sum_filter]
  rw [h2]
  linarith

/-- If the mean fraction of the ordered links is at least `1 - κ`, a given link is disordered with a
probability of at most `κ D`. -/
theorem sum_disordered_le {b κ : ℝ} (hb : 1 ≤ b)
    (h : (1 - κ) * Fintype.card ((Fin D → ZMod L) × Fin D) *
      ∑ g : (Fin D → ZMod L) → X, weight 1 b g ≤
        ∑ g : (Fin D → ZMod L) → X, weight 1 b g * #(orderedLinks g))
    (x : Fin D → ZMod L) (i : Fin D) :
    ∑ g : (Fin D → ZMod L) → X with (x, i) ∉ orderedLinks g, weight 1 b g ≤
      κ * D * ∑ g : (Fin D → ZMod L) → X, weight 1 b g := by
  classical
  have hw : ∀ g : (Fin D → ZMod L) → X, 0 ≤ weight 1 b g := fun g ↦
    mul_nonneg (by simp) (pow_nonneg (by linarith) _)
  have hV : (0 : ℝ) < Fintype.card (Fin D → ZMod L) := Nat.cast_pos.2 Fintype.card_pos
  have h1 : (1 - κ) * D * ∑ g : (Fin D → ZMod L) → X, weight 1 b g ≤
      ∑ i, ∑ g : (Fin D → ZMod L) → X with (x, i) ∈ orderedLinks g, weight 1 b g := by
    rw [sum_weight_mul_card b x, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
    refine le_of_mul_le_mul_left ((le_of_eq ?_).trans h) hV
    ring
  have h2 : ∀ j, ∑ g : (Fin D → ZMod L) → X with (x, j) ∉ orderedLinks g, weight 1 b g =
      ∑ g : (Fin D → ZMod L) → X, weight 1 b g -
        ∑ g : (Fin D → ZMod L) → X with (x, j) ∈ orderedLinks g, weight 1 b g := fun j ↦ by
    rw [← sum_filter_add_sum_filter_not univ (fun g : (Fin D → ZMod L) → X ↦
      (x, j) ∈ orderedLinks g), add_sub_cancel_left]
  refine (single_le_sum (f := fun j ↦ ∑ g : (Fin D → ZMod L) → X with (x, j) ∉ orderedLinks g,
    weight 1 b g) (fun j _ ↦ sum_nonneg fun g _ ↦ hw g) (mem_univ i)).trans ?_
  simp only [h2]
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

end Potts

end LGT

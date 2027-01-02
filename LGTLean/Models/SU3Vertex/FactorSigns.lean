/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.LegBounds
import LGTLean.Models.SU3Vertex.IntegralFactors

/-!
# Signs after clearing the common denominator

On the chain the adjacent entries are strictly positive and the
two-step entries are strictly negative. Alternating the signs of
the basis therefore makes every off-diagonal entry nonpositive.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable (s : Bool) (x y : Fin 3 → ℕ) (t : ℕ)

theorem counts_nonneg : (0 : Fin 3 → ℝ) ≤ counts x := fun i ↦ Nat.cast_nonneg (x i)

theorem counts_one (h : ∀ i, 0 < x i) : (1 : Fin 3 → ℝ) ≤ counts x := by
  intro i
  change (1 : ℝ) ≤ (x i : ℝ)
  exact_mod_cast h i

theorem volume_mono {x y : Fin 3 → ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    volume x ≤ volume y := by
  have aux (i) : 0 ≤ x i := hx i
  exact mul_le_mul (mul_le_mul (h 0) (h 1) (aux 1) ((aux 0).trans (h 0))) (h 2) (aux 2)
    (mul_nonneg ((aux 0).trans (h 0)) ((aux 1).trans (h 1)))

theorem volume_nonneg : (0 : ℝ) ≤ volume (counts x) :=
  mul_nonneg (mul_nonneg (counts_nonneg x 0) (counts_nonneg x 1)) (counts_nonneg x 2)

theorem volume_pos (h : ∀ i, 0 < x i) : (0 : ℝ) < volume (counts x) := by
  have h' (i) : 0 < (counts x i : ℝ) := Nat.cast_pos.mpr (h i)
  exact mul_pos (mul_pos (h' 0) (h' 1)) (h' 2)

theorem volume_zero {i : Fin 3} (h : x i = 0) {R : Type*} [CommRing R] :
    (volume (counts x) : R) = 0 := by
  rw [volume, ← Fin.prod_univ_three]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [counts, h])

theorem denominator_pos : (0 : ℝ) < denominator s x y t := by
  have h : Controls (rates s x y t) (counts x) (counts y) :=
    controls_factors (counts_nonneg x) (counts_nonneg y)
      (by split <;> positivity : (0 : ℝ) ≤ t + if s then 2 else 1)
  have hp := h.pos (counts_nonneg x) (counts_nonneg y)
  exact mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)

theorem adjacent_pos (hx : ∀ i, 0 < x i) : (0 : ℝ) < adjacent s x y t := by
  have hn := counts_nonneg x
  have hm := counts_nonneg y
  cases s
  · have h : Controls (rates false x y t) (counts x) (counts y) := by
      simp only [rates, Bool.false_eq_true, ite_false]
      exact controls_factors hn hm (by positivity)
    have h' := (volume_mono (sub_nonneg.mpr (counts_one x hx)) (sub_le_self _ zero_le_one))
    have hl := h'.trans_lt ((h.volume_lt hn hm).trans (h.lt_near hn hm))
    simp only [adjacent, Bool.false_eq_true, ite_false, activeNear]
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr hl)
      (mul_nonneg (by positivity) (h.drift_nonneg hn hm))
  · have h₁ : Controls (rates true x y t) (counts x + 1) (counts y) := by
      simp only [rates, ite_true, ← factors_left]
      exact controls_factors (add_nonneg hn zero_le_one) hm (by positivity)
    have h₂ : Controls (rates true x y t) (counts x) (counts y + 1) := by
      simp only [rates, ite_true, ← factors_right]
      exact controls_factors hn (add_nonneg hm zero_le_one) (by positivity)
    simp only [adjacent, ite_true, passiveNear]
    exact sub_pos.mpr ((h₁.volume_lt (add_nonneg hn zero_le_one) hm).trans
      (h₂.lt_near hn (add_nonneg hm zero_le_one)))

theorem firstEntry_pos (h : ∀ i, 0 < x i) : (0 : ℝ) < firstEntry s x y t :=
  mul_pos (adjacent_pos s x y t h) (volume_pos x h)

theorem firstEntry_nonneg : (0 : ℝ) ≤ firstEntry s x y t := by
  by_cases h : ∀ i, 0 < x i
  · exact (firstEntry_pos s x y t h).le
  push Not at h
  obtain ⟨i, hi⟩ := h
  rw [firstEntry, volume_zero x (Nat.eq_zero_of_le_zero hi), mul_zero]

theorem secondSize_nonneg : (0 : ℝ) ≤ secondSize x :=
  mul_nonneg (volume_nonneg x) (volume_nonneg _)

theorem secondSize_pos (h : ∀ i, 2 ≤ x i) : (0 : ℝ) < secondSize x := by
  have h₁ (i) : 0 < x i := by have := h i; omega
  have h₂ (i) : 0 < (x - 1) i := by change 0 < x i - 1; have := h i; omega
  exact mul_pos (volume_pos x h₁) (volume_pos _ h₂)

end LGT.SU3Vertex.LoopChart

end

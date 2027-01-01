/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicInternalSpectrum
import LGTLean.Gauge.Lattices.HypercubicOverlapBound

/-!
# Internal variation at arbitrary periods

Count each neighbour once, even when two links coincide. Halving the
total overlap and correcting the diagonal gives at least `4 D - 5`
neighbours including the original square.
-/

open Finset ManyBody

noncomputable section

namespace LGT

variable {D L : ℕ} [NeZero L] [Fact (1 < L)] {R : Type*} [Fintype R]

omit [NeZero L] in
open Classical in
private theorem degree_term (z : Fin D → ZMod L) (p q : PairIndex (Fin D))
    {x : ℝ} (hx : 0 ≤ x) :
    plaquetteOverlap z q p * (x / 4) - (if (z, q) = (0, p) then x / 2 else 0) ≤
      (if IsNeighbour z q p then x / 2 else 0) + (if (z, q) = (0, p) then x / 2 else 0) := by
  by_cases he : (z, q) = (0, p)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [plaquetteOverlap_zero, ite_eq_left rfl, ite_eq_right (fun h ↦ h.1 rfl)]
    linarith
  rw [ite_eq_right he, sub_zero, add_zero]
  by_cases hd : Disjoint (hypercubicSquares L D (z, q)).2.links
      (hypercubicSquares L D (0, p)).2.links
  · rw [plaquetteOverlap_of_disjoint hd, zero_mul]
    split <;> positivity
  rw [ite_eq_left (show IsNeighbour z q p from ⟨he, hd⟩)]
  have h : plaquetteOverlap z q p ≤ 2 := by
    by_cases h : q = p
    · subst p
      exact plaquetteOverlap_parallel (fun hz ↦ he (Prod.ext hz rfl)) q
    exact (plaquetteOverlap_ne h).trans (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right h hx]

open Classical in
private theorem degree_right (hD : 2 ≤ D) (b : PairIndex (Fin D) → ℝ) (hb : ∀ p, 0 ≤ b p) :
    (4 * D - 5 : ℝ) * (∑ p, b p) / 2 ≤
      ∑ z : Fin D → ZMod L, ∑ q, ∑ p, ((if IsNeighbour z q p then b p / 2 else 0) +
        (if (z, q) = (0, p) then b p / 2 else 0)) := by
  have hh (z : Fin D → ZMod L) :
      (∑ q, ∑ p, ((if IsNeighbour z q p then b p / 2 else 0) +
        (if (z, q) = (0, p) then b p / 2 else 0))) =
      ∑ p, ∑ q, ((if IsNeighbour z q p then b p / 2 else 0) +
        (if (z, q) = (0, p) then b p / 2 else 0)) := sum_comm
  simp_rw [hh]
  rw [sum_comm, mul_sum, sum_div]
  refine sum_le_sum fun p _ ↦ ?_
  refine le_trans ?_ (sum_le_sum fun z _ ↦ sum_le_sum fun q _ ↦ degree_term z p q (hb p))
  simp_rw [sum_sub_distrib, ← sum_mul]
  rw [sum_plaquetteOverlap_rev hD]
  simp [Prod.mk.injEq, ite_and]
  linarith

open Classical in
private theorem degree_left (hD : 2 ≤ D) (b : PairIndex (Fin D) → ℝ) (hb : ∀ p, 0 ≤ b p) :
    (4 * D - 5 : ℝ) * (∑ p, b p) / 2 ≤
      ∑ z : Fin D → ZMod L, ∑ q, ∑ p, ((if IsNeighbour z q p then b q / 2 else 0) +
        (if (z, q) = (0, p) then b q / 2 else 0)) := by
  rw [sum_comm, mul_sum, sum_div]
  refine sum_le_sum fun q _ ↦ ?_
  refine le_trans ?_ (sum_le_sum fun z _ ↦ sum_le_sum fun p _ ↦ degree_term z p q (hb q))
  simp_rw [sum_sub_distrib, ← sum_mul]
  rw [sum_plaquetteOverlap hD]
  simp [Prod.mk.injEq, ite_and]
  linarith

/-- A period-independent lower bound on the internal part of the form. -/
theorem internalNeighbourForm_lower (hD : 2 ≤ D) {χ : (Fin D → ZMod L) → ℂ}
    (hχ : ∀ z, ‖χ z‖ = 1) (h0 : χ 0 = 1) (v : PairIndex (Fin D) × R → ℂ) :
    neighbourForm χ (fun q ↦ ∑ i, v (q, i)) +
      (4 * (D : ℝ) - 5) * ∑ q, spreadSq (fun i ↦ v (q, i)) ≤
    internalNeighbourForm χ v := by
  rw [internalNeighbourForm_spread hχ h0 v]
  let b := fun p ↦ spreadSq fun i ↦ v (p, i)
  refine add_le_add_right ?_ _
  exact le_trans (le_of_eq (add_halves _).symm)
    (add_le_add (degree_right hD b fun _ ↦ spreadSq_nonneg _)
      (degree_left hD b fun _ ↦ spreadSq_nonneg _))

end LGT

end

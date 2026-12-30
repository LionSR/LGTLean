/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Tactic.Ring

/-!
# Measurable weights for a finite list of energy levels

When two eigenvalues coincide the choice of eigenvectors in their
common space can depend on momentum in an arbitrary way. Only the
total weight at the common energy matters for the spectral measure.
Share that weight equally among the repeated indices. The resulting
weights are measurable up to a null set if the levels are measurable
and the moments are measurable up to null sets.

The proof uses interpolation, with a factor equal to one when
the two interpolation nodes coincide.
-/

open Filter MeasureTheory Finset

noncomputable section

namespace LGT

variable {ι : Type*} [Fintype ι]

/-- Divide the weight of an energy equally between its occurrences. -/
def levelWeight (E w : ι → ℝ) (i : ι) : ℝ :=
  (∑ j, if E j = E i then w j else 0) / ∑ j, if E j = E i then (1 : ℝ) else 0

theorem levelWeight_nonneg (E : ι → ℝ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (i : ι) :
    0 ≤ levelWeight E w i := by
  apply div_nonneg
  · exact sum_nonneg fun j _ ↦ by split <;> simp [hw]
  exact sum_nonneg fun j _ ↦ by split <;> simp

/-- Redistributing the weight within each energy preserves all sums
tested by a function of energy. -/
theorem sum_levelWeight (E w : ι → ℝ) (f : ℝ → ℂ) :
    ∑ i, (levelWeight E w i : ℂ) * f (E i) = ∑ i, (w i : ℂ) * f (E i) := by
  let d := fun u ↦ ∑ i, if E i = u then (1 : ℝ) else 0
  have hd (j) : d (E j) ≠ 0 := ne_of_gt <| sum_pos'
    (fun i _ ↦ by split <;> simp) ⟨j, mem_univ j, by simp⟩
  simp only [levelWeight, Complex.ofReal_div, Complex.ofReal_sum, sum_div, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  have h (i) :
      ((if E j = E i then w j else 0 : ℝ) : ℂ) / (d (E i) : ℂ) * f (E i) =
        ((if E i = E j then 1 else 0 : ℝ) : ℂ) * ((w j : ℂ) / d (E j) * f (E j)) := by
    by_cases he : E j = E i
    · simp [he]
    simp [he, Ne.symm he]
  change ∑ i, ((if E j = E i then w j else 0 : ℝ) : ℂ) /
      (∑ k, ((if E k = E i then 1 else 0 : ℝ) : ℂ)) * f (E i) = _
  simp_rw [← Complex.ofReal_sum]
  change ∑ i, ((if E j = E i then w j else 0 : ℝ) : ℂ) / (d (E i) : ℂ) * f (E i) = _
  simp_rw [h]
  rw [← sum_mul, ← Complex.ofReal_sum]
  change (d (E j) : ℂ) * _ = _
  have hn : (d (E j) : ℂ) ≠ 0 := by exact_mod_cast hd j
  field_simp

/-- The first `Fintype.card ι` moments, starting with the total mass,
determine weights measurable up to a null set, even when the
original weights come from a nonmeasurable choice of coordinates
at a multiple level. -/
theorem aemeasurable_levelWeight {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {E w : T → ι → ℝ} (hE : ∀ i, Measurable fun t ↦ E t i)
    (hm : ∀ n : ℕ, n < Fintype.card ι →
      AEMeasurable (fun t ↦ ∑ j, w t j * E t j ^ n) μ) (i : ι) :
    AEMeasurable (fun t ↦ levelWeight (E t) (w t) i) μ := by
  classical
  let p (s : Finset ι) (t : T) (j : ι) :=
    ∏ k ∈ s, (1 + (E t j - E t i) / (E t i - E t k))
  have hs (s : Finset ι) (n : ℕ) (hn : n + s.card < Fintype.card ι) :
      AEMeasurable (fun t ↦ ∑ j, w t j * E t j ^ n * p s t j) μ := by
    induction s using Finset.induction_on generalizing n with
    | empty => simpa [p] using hm n (by simpa using hn)
    | @insert k s hk ih =>
      rw [card_insert_of_notMem hk] at hn
      have ha := ih n (by omega)
      have hb := ih (n + 1) (by omega)
      refine (ha.add ((hb.sub (ha.mul (hE i).aemeasurable)).div
        ((hE i).sub (hE k)).aemeasurable)).congr (Eventually.of_forall fun t ↦ ?_)
      simp only [Pi.add_apply, Pi.div_apply, Pi.sub_apply, Pi.mul_apply, sum_mul,
        ← sum_sub_distrib, sum_div, ← sum_add_distrib, p, prod_insert hk]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv]
      ring
  have hm' : AEMeasurable (fun t ↦ ∑ j, if E t j = E t i then w t j else 0) μ := by
    have hc : 0 + (univ.erase i).card < Fintype.card ι := by
      rw [zero_add, ← card_univ]
      exact card_erase_lt_of_mem (mem_univ i)
    refine (hs (univ.erase i) 0 hc).congr (Eventually.of_forall fun t ↦ ?_)
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : E t j = E t i
    · simp [p, hj]
    have hn : E t i - E t j ≠ 0 := sub_ne_zero.mpr (Ne.symm hj)
    have hz : p (univ.erase i) t j = 0 := by
      refine prod_eq_zero (mem_erase.mpr ⟨ne_of_apply_ne _ hj, mem_univ j⟩) ?_
      rw [← neg_sub (E t i), neg_div, div_self hn, add_neg_cancel]
    simp [hj, hz]
  have hd : Measurable (fun t ↦ ∑ j, if E t j = E t i then (1 : ℝ) else 0) :=
    measurable_fun_sum _ fun j _ ↦ Measurable.ite (measurableSet_eq_fun (hE j) (hE i))
      measurable_const measurable_const
  exact hm'.div hd.aemeasurable

end LGT

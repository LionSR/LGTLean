/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.DecodedLabels
import Mathlib.Data.Nat.Choose.Sum

/-!
# Summing a function of a neutral excitation pattern

A single character sum enforces the global product constraint. There are
only two contributions, from the trivial character and all the others.
In particular the answer is independent of the structure of the group
at fixed order. The proof includes the empty pattern and trivial group.
-/

open Finset LGT.AbelianPotts

noncomputable section

namespace LGT.AbelianFields.FourierTree

variable {I G : Type} [Fintype I] [CommGroup G] [Fintype G]

open scoped Classical in
/-- The sites carrying nontrivial labels. -/
def excited (s : I → G) : Finset I := univ.filter fun i ↦ s i ≠ 1

open scoped Classical in
/-- Character value restricted by the occupation of a single site. -/
private def pick (S : Finset I) (χ : Dual G) (i : I) (x : G) : ℂ :=
  if i ∈ S ↔ x ≠ 1 then chr χ x else 0

omit [Fintype I] in
open scoped Classical in
private theorem sum_pick [DecidableEq I] (S : Finset I) (χ : Dual G) (i : I) :
    ∑ x, pick S χ i x =
      if i ∈ S then ((if χ = 1 then (Fintype.card G : ℂ) else 0) - 1) else 1 := by
  by_cases hi : i ∈ S
  · have h (x) : pick S χ i x = chr χ x - (if x = 1 then 1 else 0) := by
      by_cases hx : x = 1 <;> simp [pick, hi, hx]
    simp only [h, sum_sub_distrib, sum_chr, sum_ite_eq', mem_univ, hi, ↓reduceIte]
  · simp [pick, hi]

omit [Fintype G] in
open scoped Classical in
private theorem prod_pick [DecidableEq I] (S : Finset I) (χ : Dual G) (s : I → G) :
    ∏ i, pick S χ i (s i) = if S = excited s then chr χ (∏ i, s i) else 0 := by
  rw [chr_prod]
  split
  · rename_i he
    subst S
    exact prod_congr rfl fun i _ ↦ ite_eq_left (by simp [excited])
  · rename_i he
    have hn : ¬∀ i, (i ∈ S ↔ s i ≠ 1) := by
      exact fun h ↦ he (Finset.ext fun i ↦ by simpa [excited] using h i)
    obtain ⟨i, hi⟩ := not_forall.1 hn
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

open scoped Classical in
private theorem charged_pattern [DecidableEq I] (S : Finset I) (χ : Dual G) :
    (∑ s : I → G, if S = excited s then chr χ (∏ i, s i) else 0) =
      ((if χ = 1 then (Fintype.card G : ℂ) else 0) - 1) ^ S.card := by
  simp_rw [← prod_pick]
  rw [← Fintype.prod_sum (κ := fun _ : I ↦ G) (pick S χ)]
  simp only [sum_pick, ← prod_filter, filter_mem_eq_inter, univ_inter, prod_const]

/-- `q` times the number of ways to assign nontrivial labels to `k` fixed
sites with total product one. Kept division-free for the two-field trace. -/
def patternCount (q k : ℕ) : ℂ := ((q : ℂ) - 1) ^ k + (q - 1) * (-1) ^ k

open scoped Classical in
theorem sum_pattern [DecidableEq I] (S : Finset I) :
    ∑ χ : Dual G, ∑ s : I → G, (if S = excited s then chr χ (∏ i, s i) else 0) =
      patternCount (Fintype.card G) S.card := by
  let c := ((Fintype.card G : ℂ) - 1) ^ S.card - (-1) ^ S.card
  have h (χ : Dual G) : ((if χ = 1 then (Fintype.card G : ℂ) else 0) - 1) ^ S.card =
      (if χ = 1 then c else 0) + (-1) ^ S.card := by
    by_cases hx : χ = 1 <;> simp [hx, c]
  simp only [charged_pattern, h, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, sum_const,
    card_univ, nsmul_eq_mul, card_dual]
  unfold c patternCount
  ring

open scoped Classical in
theorem neutral_sum [DecidableEq I] [DecidableEq G] (F : Finset I → ℂ) :
    (Fintype.card G : ℂ) * ∑ s : Neutral I G, F (excited s.val) =
      ∑ S : Finset I, patternCount (Fintype.card G) S.card * F S := by
  calc
    _ = ∑ s : I → G, (∑ χ : Dual G, chr χ (∏ i, s i)) * F (excited s) := by
      rw [← sum_subtype (univ.filter fun s : I → G ↦ ∏ i, s i = 1)
        (by simp) (fun s ↦ F (excited s)), sum_filter, Finset.mul_sum]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [sum_dual_chr]
      split <;> simp
    _ = ∑ s : I → G, ∑ χ : Dual G, ∑ S : Finset I,
        (if S = excited s then chr χ (∏ i, s i) else 0) * F S := by
      simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, Finset.sum_mul]
    _ = _ := by
      simp_rw [← sum_pattern, Finset.sum_mul]
      rw [sum_comm]
      refine Eq.trans ?_ (sum_comm (s := univ) (t := univ))
      exact sum_congr rfl fun _ _ ↦ sum_comm

end LGT.AbelianFields.FourierTree

end

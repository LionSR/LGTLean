/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decision trees and monotone measures

The inequality of O'Donnell, Saks, Schramm and Servedio for measures on the subsets `O` of a finite
set `E` that are monotone, as shown by H. Duminil-Copin, A. Raoufi, V. Tassion, arXiv:1705.03104v2.

* `LGT.DecisionTree.IsMonotoneWeight μ`: a positive weight `μ` on the subsets for which the
  conditional probability of `e ∈ O`, given `O ∩ S = η`, increases with `η`.
  `LGT.DecisionTree.IsMonotoneWeight.of_lattice`: the condition `μ(A) μ(B) ≤ μ(A ∩ B) μ(A ∪ B)` is
  sufficient.
* `LGT.DecisionTree`: a tree that asks for one element after the other, where the next question
  depends on the answers.
* `LGT.DecisionTree.variance_le`: **if the tree `T` determines the increasing function `f` with
  values in `[0, 1]`, then `Var(f) ≤ Σ_e δ_e(T) Cov(f, 1{e ∈ O})`**, `δ_e(T)` the probability that
  `T` asks for `e`.

*Proof.* Let `O` be a random set, and let `O'` be another one that is constructed along the same
questions: at each question the two answers are given with the same uniform number. The mean of
`f(O) f(O')` is `E[f²]` if the histories of the two agree at the start, and here it is defined
directly by recursion over the tree (`LGT.DecisionTree.joint`), so no probability space is needed.
If the answer for `O'` is replaced by an independent one at one question `e`, the mean changes by at
most the conditional covariance of `f` and `1{e ∈ O'}` given the history of `O'`. The mean of these
conditional covariances is at most `Cov(f, 1{e ∈ O})`
(`LGT.DecisionTree.sum_mass_mul_condCov_le`). After the replacement at all questions `O'` is
independent of `O`. This is the argument of the source, lines 434–590, with a recursion in place of
sequences of uniform random variables.

**Scope restriction (positive weights):** the source, theorem `thm:OSSS`, lines 278–290, is for all
monotonic measures; here every subset has a positive weight
(see `docs/paper-gaps/dcrt17_osss_positive_weights.tex`).

This file mentions no gauge theory. It moves to QICLean together with the random clusters of
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

/-- **A decision tree**: it asks whether the element `e` is in the set, and continues with the first
tree if the answer is no and with the second one if it is yes. -/
inductive DecisionTree (E : Type*) where
  | leaf : DecisionTree E
  | query (e : E) (no yes : DecisionTree E) : DecisionTree E

namespace DecisionTree

variable {E : Type*} [Fintype E] [DecidableEq E] (μ : Finset E → ℝ)

/-! ### Conditional means -/

/-- The weight of the sets `O` with `O ∩ S = η`. -/
def mass (S η : Finset E) : ℝ := ∑ O with O ∩ S = η, μ O

/-- **The conditional mean** of `f`, given `O ∩ S = η`. -/
def cond (S η : Finset E) (f : Finset E → ℝ) : ℝ := (∑ O with O ∩ S = η, f O * μ O) / mass μ S η

/-- The conditional probability of `e ∈ O`, given `O ∩ S = η`. -/
def prob (S η : Finset E) (e : E) : ℝ := mass μ (insert e S) (insert e η) / mass μ S η

/-- **A monotone weight**: it is positive, and the conditional probability of every element
increases with the given values of others. -/
structure IsMonotoneWeight : Prop where
  pos : ∀ O, 0 < μ O
  prob_le : ∀ (S : Finset E) (e : E), e ∉ S → ∀ η η' : Finset E, η ⊆ η' → η' ⊆ S →
    prob μ S η e ≤ prob μ S η' e

variable {μ}

theorem inter_insert_eq_iff {S η O : Finset E} {e : E} (he : e ∉ S) (hη : η ⊆ S) :
    (O ∩ insert e S = insert e η ↔ O ∩ S = η ∧ e ∈ O) ∧
      (O ∩ insert e S = η ↔ O ∩ S = η ∧ e ∉ O) := by
  have h0 : e ∉ η := fun h ↦ he (hη h)
  have h1 : ∀ x ∈ S, x ≠ e := fun x hx h ↦ he (h ▸ hx)
  constructor
  · constructor
    · intro h
      have h2 : e ∈ O := (mem_inter.1 (h.symm ▸ mem_insert_self e η)).1
      refine ⟨?_, h2⟩
      ext x
      have h3 := Finset.ext_iff.1 h x
      simp only [mem_inter, mem_insert] at h3 ⊢
      by_cases hx : x = e
      · subst hx
        simp [he, h0]
      · simpa [hx] using h3
    · rintro ⟨rfl, h⟩
      rw [inter_insert_of_mem h]
  · constructor
    · intro h
      have h2 : e ∉ O := fun h2 ↦ h0 (h ▸ mem_inter.2 ⟨h2, mem_insert_self _ _⟩)
      exact ⟨by rwa [inter_insert_of_notMem h2] at h, h2⟩
    · rintro ⟨rfl, h⟩
      rw [inter_insert_of_notMem h]

theorem sum_split (F : Finset E → ℝ) {S η : Finset E} {e : E} (he : e ∉ S) (hη : η ⊆ S) :
    ∑ O with O ∩ S = η, F O = ∑ O with O ∩ insert e S = insert e η, F O +
      ∑ O with O ∩ insert e S = η, F O := by
  rw [← sum_filter_add_sum_filter_not (univ.filter fun O ↦ O ∩ S = η) (fun O ↦ e ∈ O),
    filter_filter, filter_filter]
  congr 1 <;> refine sum_congr (filter_congr fun O _ ↦ ?_) fun _ _ ↦ rfl
  exacts [(inter_insert_eq_iff he hη).1.symm, (inter_insert_eq_iff he hη).2.symm]

section

variable (hμ : ∀ O, 0 < μ O)
include hμ

theorem mass_pos {S η : Finset E} (hη : η ⊆ S) : 0 < mass μ S η :=
  sum_pos (fun O _ ↦ hμ O) ⟨η, mem_filter.2 ⟨mem_univ _, inter_eq_left.2 hη⟩⟩

theorem prob_pos {S η : Finset E} {e : E} (hη : η ⊆ S) : 0 < prob μ S η e :=
  div_pos (mass_pos hμ (insert_subset_insert e hη)) (mass_pos hμ hη)

theorem one_sub_prob {S η : Finset E} {e : E} (he : e ∉ S) (hη : η ⊆ S) :
    1 - prob μ S η e = mass μ (insert e S) η / mass μ S η := by
  have h1 := mass_pos hμ hη
  have h2 : mass μ S η = mass μ (insert e S) (insert e η) + mass μ (insert e S) η :=
    sum_split μ he hη
  rw [prob, eq_div_iff h1.ne', sub_mul, div_mul_cancel₀ _ h1.ne']
  linarith

theorem prob_lt_one {S η : Finset E} {e : E} (he : e ∉ S) (hη : η ⊆ S) : prob μ S η e < 1 := by
  have h1 := one_sub_prob hμ he hη
  have h2 := div_pos (mass_pos hμ (hη.trans (subset_insert e S))) (mass_pos hμ hη)
  linarith

/-- **One more element is given.** -/
theorem cond_eq {S η : Finset E} {e : E} (he : e ∉ S) (hη : η ⊆ S) (f : Finset E → ℝ) :
    cond μ S η f = prob μ S η e * cond μ (insert e S) (insert e η) f +
      (1 - prob μ S η e) * cond μ (insert e S) η f := by
  have h1 := (mass_pos hμ hη).ne'
  have h2 := (mass_pos hμ (insert_subset_insert e hη)).ne'
  have h3 := (mass_pos hμ (hη.trans (subset_insert e S))).ne'
  rw [one_sub_prob hμ he hη, cond, cond, cond, prob, sum_split (fun O ↦ f O * μ O) he hη]
  field_simp

theorem cond_const {S η : Finset E} (hη : η ⊆ S) (c : ℝ) : cond μ S η (fun _ ↦ c) = c := by
  rw [cond, ← mul_sum]
  exact mul_div_cancel_right₀ c (mass_pos hμ hη).ne'

theorem cond_congr {S η : Finset E} {f f' : Finset E → ℝ} (h : ∀ O, O ∩ S = η → f O = f' O) :
    cond μ S η f = cond μ S η f' := by
  rw [cond, cond]
  congr 1
  exact sum_congr rfl fun O hO ↦ by rw [h O (mem_filter.1 hO).2]

theorem cond_mono {S η : Finset E} (hη : η ⊆ S) {f f' : Finset E → ℝ} (h : ∀ O, f O ≤ f' O) :
    cond μ S η f ≤ cond μ S η f' :=
  div_le_div_of_nonneg_right (sum_le_sum fun O _ ↦ mul_le_mul_of_nonneg_right (h O) (hμ O).le)
    (mass_pos hμ hη).le

theorem cond_add (S η : Finset E) (f f' : Finset E → ℝ) :
    cond μ S η (fun O ↦ f O + f' O) = cond μ S η f + cond μ S η f' := by
  rw [cond, cond, cond, ← add_div, ← sum_add_distrib]
  simp only [add_mul]

theorem cond_mem_Icc {S η : Finset E} (hη : η ⊆ S) {f : Finset E → ℝ} (h0 : ∀ O, 0 ≤ f O)
    (h1 : ∀ O, f O ≤ 1) : cond μ S η f ∈ Set.Icc 0 1 := by
  have h2 := cond_mono hμ hη h0
  have h3 := cond_mono hμ hη h1
  rw [cond_const hμ hη] at h2 h3
  exact ⟨h2, h3⟩

theorem cond_univ (η : Finset E) (f : Finset E → ℝ) : cond μ univ η f = f η := by
  have h1 : (univ.filter fun O : Finset E ↦ O ∩ univ = η) = {η} := by
    ext O
    simp
  rw [cond, mass, h1, sum_singleton, sum_singleton, mul_div_cancel_right₀ _ (hμ η).ne']

/-- The conditional probability is a conditional mean. -/
theorem cond_mem {S η : Finset E} {e : E} (he : e ∉ S) (hη : η ⊆ S) :
    cond μ S η (fun O ↦ if e ∈ O then 1 else 0) = prob μ S η e := by
  have h1 : cond μ (insert e S) (insert e η) (fun O ↦ if e ∈ O then (1 : ℝ) else 0) = 1 := by
    refine (cond_congr hμ fun O hO ↦ ?_).trans (cond_const hμ (insert_subset_insert e hη) 1)
    exact ite_eq_left ((inter_insert_eq_iff he hη).1.1 hO).2
  have h2 : cond μ (insert e S) η (fun O ↦ if e ∈ O then (1 : ℝ) else 0) = 0 := by
    refine (cond_congr hμ fun O hO ↦ ?_).trans
      (cond_const hμ (hη.trans (subset_insert e S)) 0)
    exact ite_eq_right ((inter_insert_eq_iff he hη).2.1 hO).2
  rw [cond_eq hμ he hη, h1, h2]
  ring

end

/-! ### Monotonicity and positive association -/

theorem avg_le_avg {p p' x y x' y' : ℝ} (hp : 0 ≤ p) (hpp : p ≤ p') (hp1 : p' ≤ 1) (hx : x ≤ x')
    (hy : y ≤ y') (hyx : y' ≤ x') : p * x + (1 - p) * y ≤ p' * x' + (1 - p') * y' := by
  have h1 := mul_le_mul_of_nonneg_left hx hp
  have h2 := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ 1 - p)
  have h3 := mul_nonneg (sub_nonneg.2 hpp) (sub_nonneg.2 hyx)
  linarith

/-- Induction over the elements that are not given. -/
theorem induction_compl {P : Finset E → Prop} (huniv : P univ)
    (hstep : ∀ S, ∀ e ∉ S, P (insert e S) → P S) (S : Finset E) : P S := by
  induction h : (univ \ S).card generalizing S with
  | zero =>
    have h1 : S = univ := by
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at h
      exact univ_subset_iff.1 h
    rwa [h1]
  | succ n ih =>
    obtain ⟨e, he⟩ : (univ \ S).Nonempty := card_pos.1 (by omega)
    have he' : e ∉ S := (mem_sdiff.1 he).2
    refine hstep S e he' (ih _ ?_)
    have h1 : univ \ insert e S = (univ \ S).erase e := by
      ext x
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, not_or, mem_erase]
    rw [h1, card_erase_of_mem he, h]
    rfl

section

variable (H : IsMonotoneWeight μ)
include H

/-- **Conditional means of increasing functions increase with the given values.** -/
theorem cond_le_cond {f : Finset E → ℝ} (hf : Monotone f) (S : Finset E) :
    ∀ η η' : Finset E, η ⊆ η' → η' ⊆ S → cond μ S η f ≤ cond μ S η' f := by
  refine induction_compl (P := fun S ↦ ∀ η η' : Finset E, η ⊆ η' → η' ⊆ S →
    cond μ S η f ≤ cond μ S η' f) ?_ (fun S e he ih η η' h h' ↦ ?_) S
  · intro η η' h _
    rw [cond_univ H.pos, cond_univ H.pos]
    exact hf h
  · rw [cond_eq H.pos he (h.trans h'), cond_eq H.pos he h']
    exact avg_le_avg (prob_pos H.pos (h.trans h')).le (H.prob_le S e he η η' h h')
      (prob_lt_one H.pos he h').le
      (ih _ _ (insert_subset_insert e h) (insert_subset_insert e h'))
      (ih _ _ h (h'.trans (subset_insert e S)))
      (ih _ _ (subset_insert e η') (insert_subset_insert e h'))

/-- The conditional covariance. -/
def condCov (μ : Finset E → ℝ) (S η : Finset E) (f f' : Finset E → ℝ) : ℝ :=
  cond μ S η (fun O ↦ f O * f' O) - cond μ S η f * cond μ S η f'

/-- **The mean of the conditional covariances of increasing functions decreases** if one more
element is given. -/
theorem condCov_ge {f f' : Finset E → ℝ} (hf : Monotone f) (hf' : Monotone f') {S η : Finset E}
    {e : E} (he : e ∉ S) (hη : η ⊆ S) :
    prob μ S η e * condCov μ (insert e S) (insert e η) f f' +
      (1 - prob μ S η e) * condCov μ (insert e S) η f f' ≤ condCov μ S η f f' := by
  have h1 := cond_le_cond H hf (insert e S) η (insert e η) (subset_insert e η)
    (insert_subset_insert e hη)
  have h2 := cond_le_cond H hf' (insert e S) η (insert e η) (subset_insert e η)
    (insert_subset_insert e hη)
  have h3 := prob_pos H.pos (e := e) hη
  have h4 := prob_lt_one H.pos he hη
  have h5 := mul_nonneg (mul_nonneg h3.le (sub_nonneg.2 h4.le))
    (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))
  simp only [condCov]
  rw [cond_eq H.pos he hη, cond_eq H.pos he hη f, cond_eq H.pos he hη f']
  nlinarith

end

theorem sum_mass_mul (hμ : ∀ O, 0 < μ O) {S : Finset E} {e : E} (he : e ∉ S)
    (F : Finset E → ℝ) : ∑ η ∈ (insert e S).powerset, mass μ (insert e S) η * F η =
      ∑ η ∈ S.powerset, mass μ S η * (prob μ S η e * F (insert e η) +
        (1 - prob μ S η e) * F η) := by
  rw [Finset.sum_powerset_insert he, ← sum_add_distrib]
  refine sum_congr rfl fun η hη ↦ ?_
  have hη := mem_powerset.1 hη
  have h1 := (mass_pos hμ hη).ne'
  rw [one_sub_prob hμ he hη, prob]
  field_simp
  ring

/-- **The mean of the conditional covariances is at most the covariance.** -/
theorem sum_mass_mul_condCov_le (H : IsMonotoneWeight μ) {f f' : Finset E → ℝ} (hf : Monotone f)
    (hf' : Monotone f') (S : Finset E) : ∑ η ∈ S.powerset, mass μ S η * condCov μ S η f f' ≤
      mass μ ∅ ∅ * condCov μ ∅ ∅ f f' := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert e S he ih =>
    rw [sum_mass_mul H.pos he]
    refine (sum_le_sum fun η hη ↦ ?_).trans ih
    exact mul_le_mul_of_nonneg_left (condCov_ge H hf hf' he (mem_powerset.1 hη))
      (mass_pos H.pos (mem_powerset.1 hη)).le

/-- **The lattice condition** `μ(A) μ(B) ≤ μ(A ∩ B) μ(A ∪ B)` implies that a positive weight is
monotone. -/
theorem IsMonotoneWeight.of_lattice (hμ : ∀ O, 0 < μ O)
    (h : ∀ A B, μ A * μ B ≤ μ (A ∩ B) * μ (A ∪ B)) : IsMonotoneWeight μ := by
  refine ⟨hμ, fun S e he η η' hη hη' ↦ ?_⟩
  have hηS := hη.trans hη'
  have hS := subset_insert e S
  -- the weights of the four histories
  have key : mass μ (insert e S) (insert e η) * mass μ (insert e S) η' ≤
      mass μ (insert e S) η * mass μ (insert e S) (insert e η') := by
    have h1 := four_functions_theorem_univ
      (fun O : Finset E ↦ if O ∩ insert e S = insert e η then μ O else 0)
      (fun O ↦ if O ∩ insert e S = η' then μ O else 0)
      (fun O ↦ if O ∩ insert e S = η then μ O else 0)
      (fun O ↦ if O ∩ insert e S = insert e η' then μ O else 0)
      (fun O ↦ by beta_reduce; split_ifs; exacts [(hμ O).le, le_rfl])
      (fun O ↦ by beta_reduce; split_ifs; exacts [(hμ O).le, le_rfl])
      (fun O ↦ by beta_reduce; split_ifs; exacts [(hμ O).le, le_rfl])
      (fun O ↦ by beta_reduce; split_ifs; exacts [(hμ O).le, le_rfl]) fun A B ↦ by
        have hnn : ∀ (p : Prop) [Decidable p] (O : Finset E), 0 ≤ if p then μ O else 0 :=
          fun p _ O ↦ by split_ifs; exacts [(hμ O).le, le_rfl]
        by_cases hA : A ∩ insert e S = insert e η
        · by_cases hB : B ∩ insert e S = η'
          · have h2 : (A ∩ B) ∩ insert e S = η := by
              rw [inter_inter_distrib_right, hA, hB,
                insert_inter_of_notMem fun h' ↦ he (hη' h')]
              exact inter_eq_left.2 hη
            have h3 : (A ∪ B) ∩ insert e S = insert e η' := by
              rw [union_inter_distrib_right, hA, hB, insert_union,
                union_eq_right.2 hη]
            rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left h2, ite_eq_left h3]
            exact h A B
          · rw [ite_eq_right hB, mul_zero]
            exact mul_nonneg (hnn _ _) (hnn _ _)
        · rw [ite_eq_right hA, zero_mul]
          exact mul_nonneg (hnn _ _) (hnn _ _)
    simpa only [mass, sum_filter] using h1
  have a := mass_pos hμ hηS
  have b := mass_pos hμ hη'
  have c : mass μ S η = mass μ (insert e S) (insert e η) + mass μ (insert e S) η :=
    sum_split μ he hηS
  have d : mass μ S η' = mass μ (insert e S) (insert e η') + mass μ (insert e S) η' :=
    sum_split μ he hη'
  rw [prob, prob, div_le_div_iff₀ a b, c, d]
  linarith

/-! ### Two histories along one tree -/

/-- **The mean over two answers that are given with the same uniform number**, `1` with the
probabilities `x` and `y`; `h i j` is the value for the answers `i` and `j`. -/
def coupled (x y h11 h10 h01 h00 : ℝ) : ℝ :=
  min x y * h11 + (x - min x y) * h10 + (y - min x y) * h01 + (1 - x - y + min x y) * h00

theorem coupled_mono {x y y' h11 h10 h01 h00 k11 k10 k01 k00 : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) (hyy : y ≤ y') (hy1 : y' ≤ 1) (h1 : h11 ≤ k11) (h2 : h10 ≤ k10) (h3 : h01 ≤ k01)
    (h4 : h00 ≤ k00) (h5 : k10 ≤ k11) (h6 : k00 ≤ k01) :
    coupled x y h11 h10 h01 h00 ≤ coupled x y' k11 k10 k01 k00 := by
  have e1 : 0 ≤ min x y := le_min hx hy
  have e2 : 0 ≤ x - min x y := sub_nonneg.2 (min_le_left _ _)
  have e3 : 0 ≤ y - min x y := sub_nonneg.2 (min_le_right _ _)
  have e4 : 0 ≤ 1 - x - y + min x y := by rcases min_cases x y with h | h <;> linarith [h.1]
  have e5 : min x y ≤ min x y' := min_le_min_left x hyy
  have e6 : y - min x y ≤ y' - min x y' := by
    rcases min_cases x y with h | h <;> rcases min_cases x y' with h' | h' <;> linarith [h.1, h'.1]
  have f1 := mul_le_mul_of_nonneg_left h1 e1
  have f2 := mul_le_mul_of_nonneg_left h2 e2
  have f3 := mul_le_mul_of_nonneg_left h3 e3
  have f4 := mul_le_mul_of_nonneg_left h4 e4
  have f5 := mul_nonneg (sub_nonneg.2 e5) (sub_nonneg.2 h5)
  have f6 := mul_nonneg (sub_nonneg.2 e6) (sub_nonneg.2 h6)
  unfold coupled
  linarith

/-- The price for an independent second answer. -/
theorem coupled_le {x y h11 h10 h01 h00 d : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (hx : 0 ≤ x)
    (hx1 : x ≤ 1) (h1 : h10 ≤ h11) (h2 : h11 - h10 ≤ d) (h3 : h00 ≤ h01) :
    coupled x y h11 h10 h01 h00 ≤ x * (y * h11 + (1 - y) * h10) +
      (1 - x) * (y * h01 + (1 - y) * h00) + y * (1 - y) * d := by
  have e1 : 0 ≤ min x y - x * y := by rcases min_cases x y with h | h <;> rw [h.1] <;> nlinarith
  have e2 : min x y - x * y ≤ y * (1 - y) := by
    rcases min_cases x y with h | h <;> rw [h.1] <;> nlinarith [h.2]
  have f1 := mul_nonneg e1 (sub_nonneg.2 h3)
  have f2 := mul_le_mul_of_nonneg_left h2 e1
  have f3 := mul_le_mul_of_nonneg_right e2 ((sub_nonneg.2 h1).trans h2)
  unfold coupled
  linarith

/-- **The mean of `f(O) f(O')`** for two sets with the histories `ξ` and `η` on `S`, if the answers
to the questions of the tree are given with the same uniform numbers, and independent after it. -/
def joint (μ f : Finset E → ℝ) : DecisionTree E → Finset E → Finset E → Finset E → ℝ
  | leaf, S, ξ, η => cond μ S ξ f * cond μ S η f
  | query e T₀ T₁, S, ξ, η => coupled (prob μ S ξ e) (prob μ S η e)
      (joint μ f T₁ (insert e S) (insert e ξ) (insert e η))
      (joint μ f T₁ (insert e S) (insert e ξ) η)
      (joint μ f T₀ (insert e S) ξ (insert e η)) (joint μ f T₀ (insert e S) ξ η)

/-- The tree asks for no element of `S` and for no element twice. -/
def IsFresh : DecisionTree E → Finset E → Prop
  | leaf, _ => True
  | query e T₀ T₁, S => e ∉ S ∧ T₀.IsFresh (insert e S) ∧ T₁.IsFresh (insert e S)

/-- **The tree determines the function** on the sets with `O ∩ S = η`. -/
def Determines (f : Finset E → ℝ) : DecisionTree E → Finset E → Finset E → Prop
  | leaf, S, η => ∀ O O', O ∩ S = η → O' ∩ S = η → f O = f O'
  | query e T₀ T₁, S, η =>
    T₀.Determines f (insert e S) η ∧ T₁.Determines f (insert e S) (insert e η)

/-- The tree asks for `e` if the set is `O`. -/
def Asks : DecisionTree E → Finset E → E → Prop
  | leaf, _, _ => False
  | query e' T₀ T₁, O, e => e = e' ∨ if e' ∈ O then T₁.Asks O e else T₀.Asks O e

/-- The sum of `C` over the elements that the tree asks for. -/
def cost (C : E → ℝ) : DecisionTree E → Finset E → ℝ
  | leaf, _ => 0
  | query e T₀ T₁, O => C e + if e ∈ O then T₁.cost C O else T₀.cost C O

section

variable (H : IsMonotoneWeight μ) {f : Finset E → ℝ} (hf : Monotone f) (h0 : ∀ O, 0 ≤ f O)
  (h1 : ∀ O, f O ≤ 1)
include H hf h0 h1

/-- **The mean increases with the second history**, and by at most as much as the mean of `f`. -/
theorem joint_mono (T : DecisionTree E) : ∀ S ξ η η' : Finset E, T.IsFresh S → ξ ⊆ S → η ⊆ η' →
    η' ⊆ S → joint μ f T S ξ η ≤ joint μ f T S ξ η' ∧
      cond μ S η f - joint μ f T S ξ η ≤ cond μ S η' f - joint μ f T S ξ η' := by
  induction T with
  | leaf =>
    intro S ξ η η' _ hξ h h'
    have h2 := cond_le_cond H hf S η η' h h'
    obtain ⟨h3, h4⟩ := cond_mem_Icc H.pos hξ h0 h1
    simp only [joint]
    constructor <;> nlinarith
  | query e T₀ T₁ ih₀ ih₁ =>
    intro S ξ η η' hT hξ h h'
    obtain ⟨he, hT₀, hT₁⟩ := hT
    have hη := h.trans h'
    have hS := subset_insert e S
    have hp := prob_pos H.pos (e := e) hξ
    have hp1 := prob_lt_one H.pos he hξ
    have hq := prob_pos H.pos (e := e) hη
    have hqq := H.prob_le S e he η η' h h'
    have hq1 := prob_lt_one H.pos he h'
    have hξ' := insert_subset_insert e hξ
    have a1 := ih₁ (insert e S) (insert e ξ) (insert e η) (insert e η') hT₁ hξ'
      (insert_subset_insert e h) (insert_subset_insert e h')
    have a2 := ih₁ (insert e S) (insert e ξ) η η' hT₁ hξ' h (h'.trans hS)
    have a3 := ih₁ (insert e S) (insert e ξ) η' (insert e η') hT₁ hξ' (subset_insert e η')
      (insert_subset_insert e h')
    have b1 := ih₀ (insert e S) ξ (insert e η) (insert e η') hT₀ (hξ.trans hS)
      (insert_subset_insert e h) (insert_subset_insert e h')
    have b2 := ih₀ (insert e S) ξ η η' hT₀ (hξ.trans hS) h (h'.trans hS)
    have b3 := ih₀ (insert e S) ξ η' (insert e η') hT₀ (hξ.trans hS) (subset_insert e η')
      (insert_subset_insert e h')
    refine ⟨coupled_mono hp.le hp1.le hq.le hqq hq1.le a1.1 a2.1 b1.1 b2.1 a3.1 b3.1, ?_⟩
    have key : ∀ ζ ⊆ S, cond μ S ζ f - joint μ f (query e T₀ T₁) S ξ ζ =
        coupled (prob μ S ξ e) (prob μ S ζ e)
          (cond μ (insert e S) (insert e ζ) f - joint μ f T₁ (insert e S) (insert e ξ) (insert e ζ))
          (cond μ (insert e S) ζ f - joint μ f T₁ (insert e S) (insert e ξ) ζ)
          (cond μ (insert e S) (insert e ζ) f - joint μ f T₀ (insert e S) ξ (insert e ζ))
          (cond μ (insert e S) ζ f - joint μ f T₀ (insert e S) ξ ζ) := fun ζ hζ ↦ by
      rw [cond_eq H.pos he hζ, joint, coupled, coupled]
      ring
    rw [key η hη, key η' h']
    exact coupled_mono hp.le hp1.le hq.le hqq hq1.le a1.2 a2.2 b1.2 b2.2 a3.2 b3.2

/-- **The second set becomes independent** at the price of a covariance for every question. -/
theorem sum_mass_mul_joint_le (T : DecisionTree E) : ∀ S ξ : Finset E, T.IsFresh S → ξ ⊆ S →
    ∑ η ∈ S.powerset, mass μ S η * joint μ f T S ξ η ≤ mass μ ∅ ∅ * (cond μ S ξ f * cond μ ∅ ∅ f +
      cond μ S ξ (T.cost fun e ↦ condCov μ ∅ ∅ f fun O ↦ if e ∈ O then 1 else 0)) := by
  -- the mean of the conditional means
  have hmean : ∀ S : Finset E, ∑ η ∈ S.powerset, mass μ S η * cond μ S η f =
      mass μ ∅ ∅ * cond μ ∅ ∅ f := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert e S he ih =>
      rw [sum_mass_mul H.pos he, ← ih]
      exact sum_congr rfl fun η hη ↦ by rw [← cond_eq H.pos he (mem_powerset.1 hη)]
  induction T with
  | leaf =>
    intro S ξ _ hξ
    have h2 : cond μ S ξ (leaf.cost fun e ↦ condCov μ ∅ ∅ f fun O ↦ if e ∈ O then 1 else 0) = 0 :=
      cond_const H.pos hξ 0
    rw [h2, add_zero, mul_left_comm, ← hmean S, mul_sum]
    exact le_of_eq (sum_congr rfl fun η _ ↦ by rw [joint]; ring)
  | query e T₀ T₁ ih₀ ih₁ =>
    intro S ξ hT hξ
    obtain ⟨he, hT₀, hT₁⟩ := hT
    have hS := subset_insert e S
    have hξ' := insert_subset_insert e hξ
    set C : E → ℝ := fun e ↦ condCov μ ∅ ∅ f fun O ↦ if e ∈ O then 1 else 0 with hC
    set x := prob μ S ξ e with hx
    have hx0 : 0 ≤ x := (prob_pos H.pos hξ).le
    have hx1 : x ≤ 1 := (prob_lt_one H.pos he hξ).le
    have hmem : Monotone fun O : Finset E ↦ if e ∈ O then (1 : ℝ) else 0 := fun O O' hO ↦ by
      beta_reduce
      split_ifs with h2 h3
      exacts [le_rfl, (h3 (hO h2)).elim, zero_le_one, le_rfl]
    -- one question
    have hone : ∀ η ∈ S.powerset, joint μ f (query e T₀ T₁) S ξ η ≤
        x * (prob μ S η e * joint μ f T₁ (insert e S) (insert e ξ) (insert e η) +
          (1 - prob μ S η e) * joint μ f T₁ (insert e S) (insert e ξ) η) +
        (1 - x) * (prob μ S η e * joint μ f T₀ (insert e S) ξ (insert e η) +
          (1 - prob μ S η e) * joint μ f T₀ (insert e S) ξ η) +
        condCov μ S η f (fun O ↦ if e ∈ O then 1 else 0) := fun η hη ↦ by
      have hη := mem_powerset.1 hη
      have a := joint_mono H hf h0 h1 T₁ (insert e S) (insert e ξ) η (insert e η) hT₁ hξ'
        (subset_insert e η) (insert_subset_insert e hη)
      have b := joint_mono H hf h0 h1 T₀ (insert e S) ξ η (insert e η) hT₀ (hξ.trans hS)
        (subset_insert e η) (insert_subset_insert e hη)
      refine (coupled_le (d := cond μ (insert e S) (insert e η) f - cond μ (insert e S) η f)
        (prob_pos H.pos hη).le (prob_lt_one H.pos he hη).le hx0 hx1 a.1 (by linarith [a.2])
          b.1).trans (le_of_eq ?_)
      -- the conditional covariance
      have c1 : cond μ (insert e S) (insert e η) (fun O ↦ f O * if e ∈ O then 1 else 0) =
          cond μ (insert e S) (insert e η) f := cond_congr H.pos fun O hO ↦ by
        rw [ite_eq_left ((inter_insert_eq_iff he hη).1.1 hO).2, mul_one]
      have c2 : cond μ (insert e S) η (fun O ↦ f O * if e ∈ O then 1 else 0) = 0 :=
        (cond_congr H.pos fun O hO ↦ by
          rw [ite_eq_right ((inter_insert_eq_iff he hη).2.1 hO).2, mul_zero]).trans
            (cond_const H.pos (hη.trans hS) 0)
      rw [condCov, cond_mem H.pos he hη, cond_eq H.pos he hη fun O ↦ f O * if e ∈ O then 1 else 0,
        c1, c2, cond_eq H.pos he hη f]
      ring
    have hsum : ∑ η ∈ S.powerset, mass μ S η * joint μ f (query e T₀ T₁) S ξ η ≤
        x * (∑ η ∈ (insert e S).powerset, mass μ (insert e S) η *
          joint μ f T₁ (insert e S) (insert e ξ) η) +
        (1 - x) * (∑ η ∈ (insert e S).powerset, mass μ (insert e S) η *
          joint μ f T₀ (insert e S) ξ η) +
        ∑ η ∈ S.powerset, mass μ S η * condCov μ S η f (fun O ↦ if e ∈ O then 1 else 0) := by
      rw [sum_mass_mul H.pos he, sum_mass_mul H.pos he, mul_sum, mul_sum, ← sum_add_distrib,
        ← sum_add_distrib]
      refine sum_le_sum fun η hη ↦ ?_
      have := mul_le_mul_of_nonneg_left (hone η hη) (mass_pos H.pos (mem_powerset.1 hη)).le
      linarith
    have a := mul_le_mul_of_nonneg_left (ih₁ (insert e S) (insert e ξ) hT₁ hξ') hx0
    have b := mul_le_mul_of_nonneg_left (ih₀ (insert e S) ξ hT₀ (hξ.trans hS))
      (sub_nonneg.2 hx1)
    have c := sum_mass_mul_condCov_le H hf hmem S
    -- the cost
    have d1 : cond μ (insert e S) (insert e ξ) ((query e T₀ T₁).cost C) =
        C e + cond μ (insert e S) (insert e ξ) (T₁.cost C) := by
      rw [← cond_const H.pos hξ' (C e), ← cond_add H.pos]
      refine cond_congr H.pos fun O hO ↦ ?_
      rw [cost, ite_eq_left ((inter_insert_eq_iff he hξ).1.1 hO).2]
    have d2 : cond μ (insert e S) ξ ((query e T₀ T₁).cost C) =
        C e + cond μ (insert e S) ξ (T₀.cost C) := by
      rw [← cond_const H.pos (hξ.trans hS) (C e), ← cond_add H.pos]
      refine cond_congr H.pos fun O hO ↦ ?_
      rw [cost, ite_eq_right ((inter_insert_eq_iff he hξ).2.1 hO).2]
    rw [cond_eq H.pos he hξ ((query e T₀ T₁).cost C), cond_eq H.pos he hξ f, d1, d2]
    refine hsum.trans ((add_le_add (add_le_add a b) c).trans (le_of_eq ?_))
    rw [← hx]
    ring

end

/-- With equal histories the two sets agree as far as `f` is concerned. -/
theorem joint_self (hμ : ∀ O, 0 < μ O) (f : Finset E → ℝ) (T : DecisionTree E) :
    ∀ S ξ : Finset E, T.IsFresh S → ξ ⊆ S → T.Determines f S ξ →
      joint μ f T S ξ ξ = cond μ S ξ fun O ↦ f O * f O := by
  induction T with
  | leaf =>
    intro S ξ _ hξ h
    have h1 : ∀ O, O ∩ S = ξ → f O = f ξ := fun O hO ↦ h O ξ hO (inter_eq_left.2 hξ)
    rw [joint, cond_congr hμ (f' := fun _ ↦ f ξ) h1, cond_const hμ hξ,
      cond_congr hμ (f' := fun _ ↦ f ξ * f ξ) fun O hO ↦ by rw [h1 O hO], cond_const hμ hξ]
  | query e T₀ T₁ ih₀ ih₁ =>
    intro S ξ hT hξ h
    obtain ⟨he, hT₀, hT₁⟩ := hT
    rw [joint, coupled, min_self, ih₁ _ _ hT₁ (insert_subset_insert e hξ) h.2,
      ih₀ _ _ hT₀ (hξ.trans (subset_insert e S)) h.1, cond_eq hμ he hξ fun O ↦ f O * f O]
    ring

/-! ### The inequality -/

variable (μ) in
/-- The mean of a function. -/
def mean (f : Finset E → ℝ) : ℝ := (∑ O, f O * μ O) / ∑ O, μ O

variable (μ) in
/-- The covariance of two functions. -/
def cov (f f' : Finset E → ℝ) : ℝ := mean μ (fun O ↦ f O * f' O) - mean μ f * mean μ f'

open scoped Classical in
variable (μ) in
/-- **The revealment**: the probability that the tree asks for `e`. -/
def revealment (T : DecisionTree E) (e : E) : ℝ := mean μ fun O ↦ if T.Asks O e then 1 else 0

theorem cond_empty (f : Finset E → ℝ) : cond μ ∅ ∅ f = mean μ f := by
  simp [cond, mass, mean]

open scoped Classical in
theorem cost_eq (C : E → ℝ) (T : DecisionTree E) : ∀ S : Finset E, T.IsFresh S → ∀ O,
    T.cost C O = ∑ e, C e * (if T.Asks O e then 1 else 0) ∧ ∀ e ∈ S, ¬T.Asks O e := by
  induction T with
  | leaf => exact fun S _ O ↦ ⟨by simp [cost, Asks], fun _ _ ↦ id⟩
  | query e' T₀ T₁ ih₀ ih₁ =>
    intro S hT O
    obtain ⟨he, hT₀, hT₁⟩ := hT
    obtain ⟨T, hT, h1, h2⟩ : ∃ T : DecisionTree E, (T.cost C O = ∑ e, C e *
        (if T.Asks O e then 1 else 0) ∧ ∀ e ∈ insert e' S, ¬T.Asks O e) ∧
          (query e' T₀ T₁).cost C O = C e' + T.cost C O ∧
          ∀ e, (query e' T₀ T₁).Asks O e ↔ e = e' ∨ T.Asks O e := by
      by_cases h : e' ∈ O
      · exact ⟨T₁, ih₁ _ hT₁ O, by simp [cost, h], fun e ↦ by simp [Asks, h]⟩
      · exact ⟨T₀, ih₀ _ hT₀ O, by simp [cost, h], fun e ↦ by simp [Asks, h]⟩
    refine ⟨?_, fun e heS h ↦ ?_⟩
    · rw [h1, hT.1, ← add_sum_erase univ _ (mem_univ e'),
        ← add_sum_erase univ (fun e ↦ C e * if (query e' T₀ T₁).Asks O e then 1 else 0)
          (mem_univ e'), ite_eq_right (hT.2 e' (mem_insert_self e' S)),
        ite_eq_left ((h2 e').2 (.inl rfl))]
      have h3 : ∀ e ∈ univ.erase e', C e * (if (query e' T₀ T₁).Asks O e then 1 else 0) =
          C e * (if T.Asks O e then 1 else 0) := fun e he ↦ by
        have h4 : (query e' T₀ T₁).Asks O e ↔ T.Asks O e :=
          (h2 e).trans (or_iff_right (ne_of_mem_erase he))
        simp only [h4]
      rw [sum_congr rfl h3]
      ring
    · rcases (h2 e).1 h with rfl | h3
      exacts [he heS, hT.2 e (mem_insert_of_mem heS) h3]

/-- **The inequality for decision trees and monotone weights.** Let `f` be increasing with values in
`[0, 1]`, and let the tree `T`, which asks for no element twice, determine `f`. Then the variance of
`f` is at most the sum over all elements of the probability that `T` asks for `e`, times the
covariance of `f` and `1{e ∈ O}`. See the module docstring for the source. -/
theorem variance_le (H : IsMonotoneWeight μ) {f : Finset E → ℝ} (hf : Monotone f)
    (h0 : ∀ O, 0 ≤ f O) (h1 : ∀ O, f O ≤ 1) (T : DecisionTree E) (hT : T.IsFresh ∅)
    (hTf : T.Determines f ∅ ∅) :
    cov μ f f ≤ ∑ e, T.revealment μ e * cov μ f fun O ↦ if e ∈ O then 1 else 0 := by
  classical
  have h2 := sum_mass_mul_joint_le H hf h0 h1 T ∅ ∅ hT (subset_refl _)
  rw [powerset_empty, sum_singleton, joint_self H.pos f T ∅ ∅ hT (subset_refl _) hTf] at h2
  have h3 := le_of_mul_le_mul_left h2 (mass_pos H.pos (subset_refl ∅))
  simp only [cond_empty, condCov] at h3
  have h4 : mean μ (T.cost fun e ↦ cov μ f fun O ↦ if e ∈ O then 1 else 0) =
      ∑ e, T.revealment μ e * cov μ f fun O ↦ if e ∈ O then 1 else 0 := by
    simp only [revealment, mean, div_mul_eq_mul_div, ← sum_div]
    congr 1
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun O _ ↦ ?_
    rw [(cost_eq _ T ∅ hT O).1, sum_mul]
    exact sum_congr rfl fun e _ ↦ by ring
  rw [← h4, cov]
  simp only [cov] at h3 ⊢
  linarith

end DecisionTree

end LGT

end

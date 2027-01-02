/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Potentials and boundaries on the torus `(ℤ/L)^d`

* `LGT.TorusPotential.exists_potential`: **a field on the links with values in `ℤ/2` without flux
  through any square is a gradient**, if for each direction there is a line on which it vanishes.
* `LGT.TorusPotential.eq_of_hyperplane`: a function without changes in a hyperplane is constant
  there.
* `LGT.TorusPotential.card_mul_card_compl_le`: **the isoperimetric inequality**
  `2 #S #Sᶜ ≤ L^d L Σ_i #∂_i S`, `∂_i S` the points `x` such that one of `x` and `x + e_i` is in
  `S`.

*Proof of the last one.* Let `D v` be the number of the points `x` such that one of `x` and
`x + v` is in `S`. By translations `D (v + w) ≤ D v + D w`. So `D v ≤ L Σ_i D e_i`, and the sum of
`D v` over all `v` is `2 #S #Sᶜ`.
-/

open Finset Function

namespace LGT.TorusPotential

variable {L d : ℕ}

/-- The unit of a direction. -/
abbrev step (L : ℕ) {d : ℕ} (i : Fin d) : Fin d → ZMod L := Pi.single i 1

/-! ### Steps -/

theorem step_ne {i j : Fin d} (h : j ≠ i) : step L i j = 0 := Pi.single_eq_of_ne h _

theorem eq_add_sum [NeZero L] (x y : Fin d → ZMod L) :
    y = x + ∑ i, (y i - x i).val • step L i := by
  funext j
  rw [Pi.add_apply, Finset.sum_apply, sum_eq_single j (fun i _ hi ↦ by
    simp [step_ne hi.symm]) (by simp)]
  simp

/-- A property that is kept by all steps holds everywhere. -/
theorem forall_of_step [NeZero L] {P : (Fin d → ZMod L) → Prop}
    (h : ∀ x i, P x → P (x + step L i)) {x : Fin d → ZMod L} (hx : P x) (y : Fin d → ZMod L) :
    P y := by
  have h1 : ∀ (n : ℕ) (x) (i : Fin d), P x → P (x + n • step L i) := fun n ↦ by
    induction n with
    | zero => exact fun x i hx ↦ by simpa using hx
    | succ n ih =>
      intro x i hx
      rw [succ_nsmul, ← add_assoc]
      exact h _ i (ih x i hx)
  have h2 : ∀ S : Finset (Fin d), P (x + ∑ i ∈ S, (y i - x i).val • step L i) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simpa using hx
    | insert i S hi ih =>
      rw [sum_insert hi, add_comm (_ • _), ← add_assoc]
      exact h1 _ _ i ih
  rw [eq_add_sum x y]
  exact h2 univ

/-- A function without changes in a hyperplane is constant there. -/
theorem eq_of_hyperplane [NeZero L] {A : Type*} {ψ : (Fin d → ZMod L) → A} {i : Fin d} {t : ZMod L}
    (h : ∀ x j, x i = t → j ≠ i → ψ (x + step L j) = ψ x) {x y : Fin d → ZMod L} (hx : x i = t)
    (hy : y i = t) : ψ x = ψ y := by
  have h1 : ∀ (n : ℕ) (x) (j : Fin d), x i = t → j ≠ i → ψ (x + n • step L j) = ψ x ∧
      (x + n • step L j) i = t := fun n x j hx hj ↦ by
    have h2 : ∀ n : ℕ, (x + n • step L j) i = t := fun n ↦ by simp [step_ne hj.symm, hx]
    refine ⟨?_, h2 n⟩
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc, h _ j (h2 n) hj, ih]
  have h2 : ∀ S : Finset (Fin d), ψ (x + ∑ j ∈ S, (y j - x j).val • step L j) = ψ x ∧
      (x + ∑ j ∈ S, (y j - x j).val • step L j) i = t := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simpa using hx
    | insert j S hj ih =>
      rw [sum_insert hj, add_comm (_ • _), ← add_assoc]
      by_cases h3 : j = i
      · subst h3
        rw [hx, hy, sub_self, ZMod.val_zero, zero_smul, add_zero]
        exact ih
      · exact ⟨((h1 _ _ j ih.2 h3).1).trans ih.1, (h1 _ _ j ih.2 h3).2⟩
  rw [eq_add_sum x y]
  exact (h2 univ).1.symm

/-! ### Potentials -/

/-- No flux through the squares. -/
def FluxFree (f : (Fin d → ZMod L) → Fin d → ZMod 2) : Prop :=
  ∀ x i j, f x i + f (x + step L i) j = f x j + f (x + step L j) i

/-- The change of a function in a direction. -/
def grad (ψ : (Fin d → ZMod L) → ZMod 2) (x : Fin d → ZMod L) (i : Fin d) : ZMod 2 :=
  ψ x + ψ (x + step L i)

theorem fluxFree_grad (ψ : (Fin d → ZMod L) → ZMod 2) : FluxFree (grad ψ) := fun x i j ↦ by
  simp only [grad]
  rw [add_right_comm x (step L i)]
  linear_combination CharTwo.add_self_eq_zero (ψ (x + step L i)) -
    CharTwo.add_self_eq_zero (ψ (x + step L j))

/-- The sum along a line. -/
def lineSum (f : (Fin d → ZMod L) → Fin d → ZMod 2) (x : Fin d → ZMod L) (i : Fin d) (n : ℕ) :
    ZMod 2 := ∑ k ∈ range n, f (x + k • step L i) i

theorem lineSum_grad (ψ : (Fin d → ZMod L) → ZMod 2) (x : Fin d → ZMod L) (i : Fin d) (n : ℕ) :
    lineSum (grad ψ) x i n = ψ x + ψ (x + n • step L i) := by
  induction n with
  | zero => simpa [lineSum] using (CharTwo.add_self_eq_zero (ψ x)).symm
  | succ n ih =>
    rw [lineSum, sum_range_succ, ← lineSum, ih, grad, succ_nsmul, add_assoc x]
    linear_combination CharTwo.add_self_eq_zero (ψ (x + n • step L i))

/-- Two lines next to each other. -/
theorem lineSum_step {f : (Fin d → ZMod L) → Fin d → ZMod 2} (hf : FluxFree f)
    (x : Fin d → ZMod L) (i j : Fin d) (n : ℕ) :
    lineSum f x i n + lineSum f (x + step L j) i n = f x j + f (x + n • step L i) j := by
  induction n with
  | zero => simpa [lineSum] using (CharTwo.add_self_eq_zero (f x j)).symm
  | succ n ih =>
    have h1 := hf (x + n • step L i) i j
    have h3 := CharTwo.add_self_eq_zero (f (x + n • step L i) i)
    have e1 : x + step L j + n • step L i = x + n • step L i + step L j := add_right_comm _ _ _
    have e2 : x + (n + 1) • step L i = x + n • step L i + step L i := by
      rw [succ_nsmul, add_assoc]
    rw [lineSum, lineSum, sum_range_succ, sum_range_succ, ← lineSum, ← lineSum, e1, e2]
    linear_combination ih - h1 + h3

theorem period (x : Fin d → ZMod L) (i : Fin d) : x + L • step L i = x := by
  have : L • step L i = 0 := by
    funext j
    simp
  rw [this, add_zero]

variable [NeZero L]

/-- One direction: the field is changed by a gradient so that it vanishes in this direction. -/
theorem exists_kill {f : (Fin d → ZMod L) → Fin d → ZMod 2} (hf : FluxFree f) (i : Fin d)
    (hi : ∀ x, lineSum f x i L = 0) {S : Finset (Fin d)} (hS : ∀ j ∈ S, ∀ x, f x j = 0) :
    ∃ ψ : (Fin d → ZMod L) → ZMod 2, ∀ j ∈ insert i S, ∀ x, f x j = grad ψ x j := by
  refine ⟨fun x ↦ lineSum f x i (-x i).val, fun j hj x ↦ ?_⟩
  by_cases hij : j = i
  · subst hij
    have h1 : ∀ n, lineSum f x j (n + 1) = f x j + lineSum f (x + step L j) j n := fun n ↦ by
      rw [lineSum, sum_range_succ', zero_smul, add_zero, add_comm, lineSum]
      congr 1
      refine sum_congr rfl fun k _ ↦ ?_
      rw [succ_nsmul', add_assoc]
    have h2 : (x + step L j) j = x j + 1 := by simp
    simp only [grad, h2]
    by_cases h0 : x j = 0
    · have h3 : (-(x j + 1)).val + 1 = L := by
        rw [h0, zero_add]
        obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
        rw [ZMod.val_neg_one]
      have h4 := h1 (-(x j + 1)).val
      rw [h3, hi x] at h4
      rw [h0, neg_zero, ZMod.val_zero, ← h0]
      rw [show lineSum f x j 0 = 0 from rfl, zero_add]
      exact (CharTwo.add_eq_zero.1 h4.symm)
    · have h3 : (-x j).val = (-(x j + 1)).val + 1 := by
        have h4 : -x j = (((-(x j + 1)).val + 1 : ℕ) : ZMod L) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val]
          push_cast
          ring
        have h5 := ZMod.val_lt (-(x j + 1))
        have h6 : (-(x j + 1)).val + 1 ≠ L := fun h ↦ h0 (by
          rw [h, ZMod.natCast_self] at h4
          exact neg_eq_zero.1 h4)
        conv_lhs => rw [h4]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [h3, h1]
      linear_combination -(CharTwo.add_self_eq_zero (lineSum f (x + step L j) j (-(x j + 1)).val))
  · have hjS : j ∈ S := (mem_insert.1 hj).resolve_left hij
    have h2 : (x + step L j) i = x i := by simp [step_ne (Ne.symm hij)]
    simp only [grad, h2]
    rw [lineSum_step hf, hS j hjS, hS j hjS, add_zero]

/-- **A field without flux is a gradient**, if for each direction there is a line on which it
vanishes. -/
theorem exists_potential {f : (Fin d → ZMod L) → Fin d → ZMod 2} (hf : FluxFree f)
    (hline : ∀ i, ∃ x, ∀ n : ℕ, f (x + n • step L i) i = 0) :
    ∃ ψ : (Fin d → ZMod L) → ZMod 2, ∀ x i, grad ψ x i = f x i := by
  have hhol : ∀ i x, lineSum f x i L = 0 := fun i x ↦ by
    obtain ⟨y, hy⟩ := hline i
    refine forall_of_step (P := fun x ↦ lineSum f x i L = 0) (fun x j hx ↦ ?_)
      (x := y) (sum_eq_zero fun k _ ↦ hy k) x
    have h1 := lineSum_step hf x i j L
    rw [hx, zero_add, period, CharTwo.add_self_eq_zero] at h1
    exact h1
  have key : ∀ S : Finset (Fin d), ∃ ψ : (Fin d → ZMod L) → ZMod 2, ∀ j ∈ S, ∀ x,
      f x j = grad ψ x j := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert i S _ ih =>
      obtain ⟨ψ, hψ⟩ := ih
      have h1 : FluxFree fun x j ↦ f x j + grad ψ x j := fun x j k ↦ by
        linear_combination hf x j k + fluxFree_grad ψ x j k
      obtain ⟨φ, hφ⟩ := exists_kill h1 i (fun x ↦ by
        have h2 : lineSum (fun x j ↦ f x j + grad ψ x j) x i L =
            lineSum f x i L + lineSum (grad ψ) x i L := sum_add_distrib
        rw [h2, hhol, lineSum_grad, period, CharTwo.add_self_eq_zero, add_zero]) (S := S)
          fun j hj x ↦ by
            rw [hψ j hj x]
            exact CharTwo.add_self_eq_zero _
      refine ⟨ψ + φ, fun j hj x ↦ ?_⟩
      have h3 := hφ j hj x
      simp only [grad, Pi.add_apply] at h3 ⊢
      linear_combination h3 - CharTwo.add_self_eq_zero (ψ x + ψ (x + step L j))
  obtain ⟨ψ, hψ⟩ := key univ
  exact ⟨ψ, fun x i ↦ (hψ i (mem_univ i) x).symm⟩

/-! ### The isoperimetric inequality -/

section Boundary

variable (S : Finset (Fin d → ZMod L))

/-- The points `x` such that one of `x` and `x + v` is in `S`. -/
def crossing (v : Fin d → ZMod L) : Finset (Fin d → ZMod L) := {x | ¬ (x ∈ S ↔ x + v ∈ S)}

theorem card_crossing_add (v w : Fin d → ZMod L) :
    #(crossing S (v + w)) ≤ #(crossing S v) + #(crossing S w) := by
  have h1 : crossing S (v + w) ⊆ crossing S v ∪ (crossing S w).image fun x ↦ x - v := fun x hx ↦ by
    by_contra h2
    rw [mem_union, not_or] at h2
    simp only [crossing, mem_filter, mem_univ, true_and, not_not, mem_image, not_exists,
      not_and] at hx h2
    refine hx (h2.1.trans ?_)
    have h3 : x + v ∈ S ↔ x + v + w ∈ S := by
      by_contra h4
      exact h2.2 (x + v) h4 (by ring)
    rwa [add_assoc] at h3
  exact (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem card_crossing_zero : #(crossing S 0) = 0 := by simp [crossing]

theorem card_crossing_le (v : Fin d → ZMod L) :
    #(crossing S v) ≤ L * ∑ i, #(crossing S (step L i)) := by
  have h1 : ∀ (n : ℕ) i, #(crossing S (n • step L i)) ≤ n * #(crossing S (step L i)) :=
    fun n i ↦ by
      induction n with
      | zero => simp [card_crossing_zero]
      | succ n ih =>
        rw [succ_nsmul, add_mul, one_mul]
        exact (card_crossing_add S _ _).trans (Nat.add_le_add_right ih _)
  have h2 : ∀ T : Finset (Fin d), #(crossing S (∑ i ∈ T, (v i - 0).val • step L i)) ≤
      ∑ i ∈ T, L * #(crossing S (step L i)) := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => simp [card_crossing_zero]
    | insert i T hi ih =>
      rw [sum_insert hi, sum_insert hi]
      exact (card_crossing_add S _ _).trans (Nat.add_le_add ((h1 _ i).trans
        (Nat.mul_le_mul_right _ (ZMod.val_lt _).le)) ih)
  have h3 := h2 univ
  have h4 := eq_add_sum 0 v
  rw [zero_add] at h4
  simp only [Pi.zero_apply] at h4
  rw [← h4] at h3
  exact h3.trans_eq (mul_sum _ _ _).symm

/-- **The isoperimetric inequality.** -/
theorem card_mul_card_compl_le :
    2 * (#S * #Sᶜ) ≤ L ^ d * (L * ∑ i, #(crossing S (step L i))) := by
  have h1 : ∑ v, #(crossing S v) = 2 * (#S * #Sᶜ) := by
    have h2 : ∑ v, #(crossing S v) = ∑ x, #{y | ¬ (x ∈ S ↔ y ∈ S)} := by
      simp only [crossing, card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun x _ ↦ Fintype.sum_equiv (Equiv.addLeft x) _ _ fun v ↦ rfl
    have h3 : ∀ x, #{y | ¬ (x ∈ S ↔ y ∈ S)} = if x ∈ S then #Sᶜ else #S := fun x ↦ by
      split_ifs with hx
      · congr 1
        ext y
        simp [hx]
      · congr 1
        ext y
        simp [hx]
    rw [h2, sum_congr rfl fun x _ ↦ h3 x, sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
      filter_mem_eq_inter, univ_inter, show univ.filter (fun x ↦ x ∉ S) = Sᶜ by ext; simp]
    ring
  rw [← h1]
  refine (sum_le_sum fun v _ ↦ card_crossing_le S v).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul]

end Boundary

end LGT.TorusPotential

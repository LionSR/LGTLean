/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
# How many values satisfy a family of constraints

Let finitely many variables `x ∈ R` have values in a set with `q` elements, and let each constraint
`c` be a condition on the values of the variables in a finite set `bd c`, such that the value of any
one of them is determined by the others (`LGT.ConstraintCount.Determines`). An example is the
condition of trivial holonomy of a plaquette, for any group.

* `LGT.ConstraintCount.card_sat_insert_le`: a constraint that contains a variable which is in none
  of the others reduces the number of solutions by the factor `1/q`.
* `LGT.ConstraintCount.card_sat_le`: **if `0 ≤ ξ_x ≤ 1` are numbers with `1/q ≤ Π_{x ∈ bd c} ξ_x`
  for each constraint `c` of a family `𝒞`, then the number of the values that satisfy all of them is
  at most `q^|R| Π_x ξ_x`, the product over all variables that occur in the family.**
* `LGT.ConstraintCount.card_sat_le_pow`: with integers `ω_x`, `Σ_{x ∈ bd c} ω_x ≤ W` and
  `y ^ W = 1/q`: the number is at most `q^|R| y^(Σ ω_x)`.

So a cluster of constraints is never worse than a single constraint: what one constraint can pay
for, a family can. Constraints that share variables need not be independent, and a family may have
fewer than `q^(|R| - |𝒞|)` or more solutions; the bound counts variables and not constraints.

In `docs/conjectures/large_group_two_fields.md`, section 9, the variables are the time intervals in
which a link or a vertex keeps its value, and `ω_x` is the number of the cells that are spoiled by
the two ends of the interval.

*Proof.* Add the constraints one after the other. If all variables of the new one have occurred,
there is nothing to show. If not, one of its variables is free before, and is determined afterwards.
The order is not the order in time, in which several constraints may be satisfied by one value.
-/

open Finset Function

noncomputable section

namespace LGT.ConstraintCount

variable {R C G : Type*} [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq C]

/-- **A constraint determines each of its variables** from the others, and depends on its variables
only. -/
structure Determines (bd : C → Finset R) (sat : C → (R → G) → Prop) : Prop where
  congr : ∀ c g g', (∀ x ∈ bd c, g x = g' x) → sat c g → sat c g'
  unique : ∀ c, ∀ x ∈ bd c, ∀ (g : R → G) (y z : G),
    sat c (update g x y) → sat c (update g x z) → y = z

open scoped Classical in
/-- The values that satisfy all constraints of a family. -/
def solutions (sat : C → (R → G) → Prop) (𝒞 : Finset C) : Finset (R → G) :=
  univ.filter fun g ↦ ∀ c ∈ 𝒞, sat c g

variable {bd : C → Finset R} {sat : C → (R → G) → Prop}

theorem mem_solutions {𝒞 : Finset C} {g : R → G} :
    g ∈ solutions sat 𝒞 ↔ ∀ c ∈ 𝒞, sat c g := by
  simp [solutions]

/-- **A constraint with a new variable** reduces the number of solutions by the factor `1/q`. -/
theorem card_sat_insert_le (H : Determines bd sat) (𝒞 : Finset C) {c : C} {x : R}
    (hx : x ∈ bd c) (hnew : ∀ c' ∈ 𝒞, x ∉ bd c') :
    Fintype.card G * #(solutions sat (insert c 𝒞)) ≤ #(solutions sat 𝒞) := by
  classical
  rw [← card_univ, ← card_product]
  refine card_le_card_of_injOn (fun p ↦ update p.2 x p.1) (fun p hp ↦ ?_) fun p hp p' hp' h ↦ ?_
  · have h1 := mem_solutions.1 (mem_product.1 hp).2
    refine mem_solutions.2 fun c' hc' ↦ H.congr c' p.2 _ (fun z hz ↦ ?_)
      (h1 c' (mem_insert_of_mem hc'))
    have hzx : z ≠ x := by
      rintro rfl
      exact hnew c' hc' hz
    exact (update_of_ne hzx _ _).symm
  · have h1 := mem_solutions.1 (mem_product.1 hp).2 c (mem_insert_self _ _)
    have h2 := mem_solutions.1 (mem_product.1 hp').2 c (mem_insert_self _ _)
    have h3 : p.1 = p'.1 := by
      have := congrFun h x
      simpa using this
    have h4 : ∀ z, z ≠ x → p.2 z = p'.2 z := fun z hz ↦ by
      have := congrFun h z
      simpa [hz] using this
    have h5 : update p.2 x (p'.2 x) = p'.2 := by
      funext z
      by_cases hz : z = x
      · subst hz; simp
      · rw [update_of_ne hz, h4 z hz]
    have h6 : p.2 x = p'.2 x := H.unique c x hx p.2 _ _ (by rwa [update_eq_self]) (by rwa [h5])
    refine Prod.ext h3 (funext fun z ↦ ?_)
    by_cases hz : z = x
    · rw [hz, h6]
    · exact h4 z hz

/-- **The number of solutions of a family of constraints.** What each constraint alone can pay for
its variables, the family pays for all variables that occur. -/
theorem card_sat_le [Nonempty G] (H : Determines bd sat) {ξ : R → ℝ} (h0 : ∀ x, 0 ≤ ξ x)
    (h1 : ∀ x, ξ x ≤ 1) (𝒞 : Finset C)
    (hξ : ∀ c ∈ 𝒞, 1 / (Fintype.card G : ℝ) ≤ ∏ x ∈ bd c, ξ x) :
    (#(solutions sat 𝒞) : ℝ) ≤ Fintype.card G ^ Fintype.card R * ∏ x ∈ 𝒞.biUnion bd, ξ x := by
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  induction 𝒞 using Finset.induction_on with
  | empty =>
    have h2 : #(solutions sat ∅) ≤ Fintype.card (R → G) := card_le_univ _
    have h3 : Fintype.card (R → G) = Fintype.card G ^ Fintype.card R := by
      simp
    rw [h3] at h2
    simpa using (Nat.cast_le (α := ℝ)).2 h2
  | insert c 𝒞 hc ih =>
    have ih := ih fun c' hc' ↦ hξ c' (mem_insert_of_mem hc')
    rw [biUnion_insert]
    by_cases hsub : bd c ⊆ 𝒞.biUnion bd
    · rw [union_eq_right.2 hsub]
      refine le_trans (Nat.cast_le.2 (card_le_card fun g hg ↦ ?_)) ih
      exact mem_solutions.2 fun c' hc' ↦ mem_solutions.1 hg c' (mem_insert_of_mem hc')
    · obtain ⟨x, hx, hxn⟩ := not_subset.1 hsub
      have h2 := card_sat_insert_le H 𝒞 hx fun c' hc' h ↦
        hxn (mem_biUnion.2 ⟨c', hc', h⟩)
      have h3 : (Fintype.card G : ℝ) * #(solutions sat (insert c 𝒞)) ≤ #(solutions sat 𝒞) := by
        exact_mod_cast h2
      have hP : 0 ≤ ∏ x ∈ 𝒞.biUnion bd, ξ x := prod_nonneg fun x _ ↦ h0 x
      -- the new variables are paid for by the new constraint
      have h4 : 1 / (Fintype.card G : ℝ) ≤ ∏ x ∈ bd c \ 𝒞.biUnion bd, ξ x :=
        (hξ c (mem_insert_self _ _)).trans (prod_le_prod_of_subset_of_le_one₀ sdiff_subset
          (fun x _ ↦ h0 x) fun x _ _ ↦ h1 x)
      have h5 : ∏ x ∈ bd c ∪ 𝒞.biUnion bd, ξ x =
          (∏ x ∈ bd c \ 𝒞.biUnion bd, ξ x) * ∏ x ∈ 𝒞.biUnion bd, ξ x := by
        rw [← sdiff_union_self_eq_union, prod_union sdiff_disjoint]
      have h6 : (#(solutions sat (insert c 𝒞)) : ℝ) ≤
          1 / Fintype.card G * #(solutions sat 𝒞) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hq, mul_comm]
        exact h3
      calc _ ≤ 1 / (Fintype.card G : ℝ) * #(solutions sat 𝒞) := h6
        _ ≤ 1 / (Fintype.card G : ℝ) *
            (Fintype.card G ^ Fintype.card R * ∏ x ∈ 𝒞.biUnion bd, ξ x) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ (∏ x ∈ bd c \ 𝒞.biUnion bd, ξ x) *
            (Fintype.card G ^ Fintype.card R * ∏ x ∈ 𝒞.biUnion bd, ξ x) :=
          mul_le_mul_of_nonneg_right h4 (mul_nonneg (pow_nonneg hq.le _) hP)
        _ = _ := by rw [h5]; ring

/-- The same with integer weights `ω`, of which each constraint has at most `W`. -/
theorem card_sat_le_pow [Nonempty G] (H : Determines bd sat) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (ω : R → ℕ) {W : ℕ} (hW : 1 / (Fintype.card G : ℝ) ≤ y ^ W) (𝒞 : Finset C)
    (hω : ∀ c ∈ 𝒞, ∑ x ∈ bd c, ω x ≤ W) :
    (#(solutions sat 𝒞) : ℝ) ≤
      Fintype.card G ^ Fintype.card R * y ^ ∑ x ∈ 𝒞.biUnion bd, ω x := by
  rw [← prod_pow_eq_pow_sum]
  refine card_sat_le H (fun x ↦ pow_nonneg hy0 _) (fun x ↦ pow_le_one₀ hy0 hy1) 𝒞 fun c hc ↦ ?_
  rw [prod_pow_eq_pow_sum]
  exact hW.trans (pow_le_pow_of_le_one hy0 hy1 (hω c hc))

end LGT.ConstraintCount

end

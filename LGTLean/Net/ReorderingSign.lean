/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# The sign of a reordering of homogeneous elements

Let `x_i` be elements of an algebra with parities `π_i ∈ ℤ₂` that commute up to the sign of their
parities, `x_i x_j = (-1)^{π_i π_j} x_j x_i` for `i ≠ j`. The products of the `x_i` in two orders
differ by the sign `(-1)^{Σ π_i π_j}`, where the sum is over the pairs that are in the opposite
order in the two products (`LGT.prod_eq_paritySign_smul`).

The statement mentions no gauge theory and belongs in QICLean; it is stated here until it is moved
there.
-/

noncomputable section

namespace LGT

/-- The sign `(-1)^a` of a parity `a`. -/
def paritySign (a : ZMod 2) : ℂ :=
  if a = 0 then 1 else -1

@[simp]
theorem paritySign_zero : paritySign 0 = 1 := ite_eq_left rfl

@[simp]
theorem paritySign_one : paritySign 1 = -1 := ite_eq_right (by decide)

theorem paritySign_add (a b : ZMod 2) : paritySign (a + b) = paritySign a * paritySign b := by
  rcases Hypercube.zmod_two_eq_zero_or_one a with rfl | rfl <;> rcases
    Hypercube.zmod_two_eq_zero_or_one b with rfl | rfl <;>
    simp [show (1 + 1 : ZMod 2) = 0 by decide]

theorem paritySign_mul_self (a : ZMod 2) : paritySign a * paritySign a = 1 := by
  rcases Hypercube.zmod_two_eq_zero_or_one a with rfl | rfl <;> simp

theorem paritySign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    paritySign (∑ i ∈ s, f i) = ∏ i ∈ s, paritySign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, paritySign_add, ih]

theorem norm_paritySign (a : ZMod 2) : ‖paritySign a‖ = 1 := by
  rcases Hypercube.zmod_two_eq_zero_or_one a with rfl | rfl <;> simp

theorem paritySign_ne_zero (a : ZMod 2) : paritySign a ≠ 0 := fun h ↦ by
  simpa [h] using norm_paritySign a

theorem paritySign_injective : Function.Injective paritySign := by
  intro a b h
  have h1 : (1 : ℂ) ≠ -1 := by norm_num
  rcases Hypercube.zmod_two_eq_zero_or_one a with rfl | rfl <;> rcases
    Hypercube.zmod_two_eq_zero_or_one b with rfl | rfl
  · rfl
  · exact absurd (by simpa using h) h1
  · exact absurd (by simpa using h.symm) h1
  · rfl

theorem paritySign_eq_neg_one_pow (a : ZMod 2) : paritySign a = (-1) ^ a.val := by
  rcases Hypercube.zmod_two_eq_zero_or_one a with rfl | rfl <;> simp [ZMod.val_one]

theorem paritySign_natCast (n : ℕ) : paritySign n = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, paritySign_add, ih, paritySign_one, pow_succ]

theorem star_paritySign (a : ZMod 2) : star (paritySign a) = paritySign a := by
  rcases Hypercube.zmod_two_eq_zero_or_one a with rfl | rfl <;> simp

section Reordering

variable {ι R : Type*} [DecidableEq ι] [Ring R] [Algebra ℂ R] {x : ι → R} {π : ι → ZMod 2}

/-- **The parity of a reordering**: the sum of `π_i π_j` over the pairs with `i` before `j` in the
order `r₁` and `j` before `i` in the order `r₂`. -/
def reorderParity (r₁ r₂ : ι → ι → Prop) [DecidableRel r₁] [DecidableRel r₂] (π : ι → ZMod 2)
    (T : Finset ι) : ZMod 2 :=
  ∑ i ∈ T, ∑ j ∈ T, if r₁ i j ∧ r₂ j i then π i * π j else 0

omit [DecidableEq ι] in
/-- Moving an element through a product of others. -/
theorem mul_list_prod_eq_paritySign_smul
    (hx : ∀ i j, i ≠ j → x i * x j = paritySign (π i * π j) • (x j * x i)) (b : ι) :
    ∀ s : List ι, b ∉ s → (s.map x).prod * x b =
      paritySign ((s.map fun a ↦ π a * π b).sum) • (x b * (s.map x).prod)
  | [], _ => by simp
  | a :: s, h => by
    rw [List.mem_cons, not_or] at h
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, mul_assoc,
      mul_list_prod_eq_paritySign_smul hx b s h.2, mul_smul_comm, ← mul_assoc, hx a b (Ne.symm h.1),
      smul_mul_assoc, smul_smul, mul_assoc, ← paritySign_add, add_comm]

/-- **The sign of a reordering.** The products of homogeneous elements along two lists with the same
elements, one ordered by `r₁` and one by `r₂`, differ by the sign of the pairs in the opposite
order. -/
theorem prod_eq_paritySign_smul {r₁ r₂ : ι → ι → Prop} [DecidableRel r₁] [DecidableRel r₂]
    (h₁ : ∀ i j, r₁ i j → ¬r₁ j i) (h₂ : ∀ i j, r₂ i j → ¬r₂ j i)
    (hx : ∀ i j, i ≠ j → x i * x j = paritySign (π i * π j) • (x j * x i)) :
    ∀ L₂ L₁ : List ι, L₁.Perm L₂ → L₂.Nodup → L₁.Pairwise r₁ → L₂.Pairwise r₂ →
      (L₁.map x).prod =
        paritySign (reorderParity r₁ r₂ π L₂.toFinset) • (L₂.map x).prod
  | [], L₁, h, _, _, _ => by
    rw [h.eq_nil]
    simp [reorderParity]
  | b :: l₂, L₁, h, hnd, hL₁, hL₂ => by
    obtain ⟨s, t, rfl⟩ := List.append_of_mem (h.mem_iff.2 (List.mem_cons_self))
    have hp : (s ++ t).Perm l₂ := (List.perm_middle.symm.trans h).cons_inv
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hL₂
    have hnd' : (s ++ t).Nodup := hp.nodup_iff.2 hnd.2
    have hb : b ∉ s ++ t := fun h' ↦ hnd.1 (hp.mem_iff.1 h')
    rw [List.mem_append, not_or] at hb
    rw [List.pairwise_append, List.pairwise_cons] at hL₁
    obtain ⟨hs, ⟨hbt, ht⟩, hst⟩ := hL₁
    have ih := prod_eq_paritySign_smul h₁ h₂ hx l₂ (s ++ t) hp hnd.2
      (List.pairwise_append.2 ⟨hs, ht, fun a ha c hc ↦ hst a ha c (List.mem_cons_of_mem _ hc)⟩)
      hL₂.2
    have hsum : (s.map fun a ↦ π a * π b).sum =
        ∑ i ∈ l₂.toFinset, if r₁ i b then π i * π b else 0 := by
      rw [← List.toFinset_eq_of_perm _ _ hp, List.toFinset_append,
        Finset.sum_union
          (List.disjoint_toFinset_iff_disjoint.2 (List.disjoint_of_nodup_append hnd')),
        Finset.sum_eq_zero (s := t.toFinset), add_zero, ← List.sum_toFinset _
          (List.nodup_append.1 hnd').1]
      · exact Finset.sum_congr rfl fun a ha ↦
          (ite_eq_left (hst a (List.mem_toFinset.1 ha) b List.mem_cons_self)).symm
      · exact fun a ha ↦ ite_eq_right (h₁ _ _ (hbt a (List.mem_toFinset.1 ha)))
    have hrec : reorderParity r₁ r₂ π (b :: l₂).toFinset =
        (s.map fun a ↦ π a * π b).sum + reorderParity r₁ r₂ π l₂.toFinset := by
      have hb2 : b ∉ l₂.toFinset := fun h' ↦ hnd.1 (List.mem_toFinset.1 h')
      rw [hsum, reorderParity, List.toFinset_cons, Finset.sum_insert hb2,
        Finset.sum_eq_zero (s := insert b l₂.toFinset), zero_add, reorderParity,
        ← Finset.sum_add_distrib]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.sum_insert hb2]
        congr 1
        simp [hL₂.1 i (List.mem_toFinset.1 hi)]
      · intro j hj
        refine ite_eq_right fun h' ↦ ?_
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact h₁ _ _ h'.1 h'.1
        · exact h₂ _ _ h'.2 (hL₂.1 j (List.mem_toFinset.1 hj))
    rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons, ← mul_assoc,
      mul_list_prod_eq_paritySign_smul hx b s hb.1, smul_mul_assoc, mul_assoc, ← List.prod_append,
      ← List.map_append, ih, mul_smul_comm, smul_smul, ← paritySign_add, hrec, List.map_cons,
      List.prod_cons]

end Reordering

end LGT

end

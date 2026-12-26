/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalNet
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Traces of products of local operators

Let the sites `s` of a finite system have finitely many states, with a reference state `r s`. A net
of matrices between the configurations is a **trace net** (`ManyBody.IsTraceNet`) if an operator of
the region `A` does not change the sites outside `A`, and its diagonal elements do not depend on
these sites. The operators on tensor factors have this property, and so have the even operators of
fermions, since the signs of the exchange cancel in a diagonal element.

The *trace on a region* `A` is `tr_A O = ∑_x ⟨x, O x⟩` over the configurations `x` that are in the
reference state outside `A` (`ManyBody.regionTrace`).

* `ManyBody.IsTraceNet.regionTrace_mul`: **`tr_{A ∪ B} (O O') = tr_A O · tr_B O'`** for disjoint
  regions.
* `ManyBody.IsTraceNet.regionTrace_noncommProd`: the same for finitely many regions.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Matrix

noncomputable section

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ s, Fintype (X s)]
  [∀ s, DecidableEq (X s)]

/-- **A net of matrices whose diagonal elements are local.** -/
structure IsTraceNet (𝔅 : LocalNet ℂ V (Matrix (∀ s, X s) (∀ s, X s) ℂ)) : Prop where
  /-- An operator does not change the states of the sites outside its region. -/
  apply_eq_zero : ∀ {A : Finset V} {O : Matrix (∀ s, X s) (∀ s, X s) ℂ}, O ∈ 𝔅.region A →
    ∀ {x y : ∀ s, X s}, (∃ s ∉ A, x s ≠ y s) → O x y = 0
  /-- The diagonal elements depend only on the states of the sites in the region. -/
  diag_congr : ∀ {A : Finset V} {O : Matrix (∀ s, X s) (∀ s, X s) ℂ}, O ∈ 𝔅.region A →
    ∀ {x y : ∀ s, X s}, (∀ s ∈ A, x s = y s) → O x x = O y y

/-- The configurations that are in the reference state `r` outside `A`. -/
def regionConfigs (r : ∀ s, X s) (A : Finset V) : Finset (∀ s, X s) :=
  univ.filter fun x ↦ ∀ s ∉ A, x s = r s

theorem mem_regionConfigs {r : ∀ s, X s} {A : Finset V} {x : ∀ s, X s} :
    x ∈ regionConfigs r A ↔ ∀ s ∉ A, x s = r s := by
  simp [regionConfigs]

/-- **The trace on a region.** -/
def regionTrace (r : ∀ s, X s) (A : Finset V) (O : Matrix (∀ s, X s) (∀ s, X s) ℂ) : ℂ :=
  ∑ x ∈ regionConfigs r A, O x x

theorem regionTrace_univ (r : ∀ s, X s) (O : Matrix (∀ s, X s) (∀ s, X s) ℂ) :
    regionTrace r univ O = O.trace := by
  have h1 : regionConfigs r univ = univ := by ext; simp [mem_regionConfigs]
  rw [regionTrace, h1]
  rfl

theorem regionTrace_empty (r : ∀ s, X s) (O : Matrix (∀ s, X s) (∀ s, X s) ℂ) :
    regionTrace r ∅ O = O r r := by
  have h1 : regionConfigs r ∅ = {r} := by
    ext x
    simp [mem_regionConfigs, funext_iff]
  rw [regionTrace, h1, sum_singleton]

namespace IsTraceNet

variable {𝔅 : LocalNet ℂ V (Matrix (∀ s, X s) (∀ s, X s) ℂ)} (h : IsTraceNet 𝔅) {A B : Finset V}
  {O O' : Matrix (∀ s, X s) (∀ s, X s) ℂ}

include h

/-- The diagonal elements of a product of operators of disjoint regions. -/
theorem mul_apply_self (hAB : Disjoint A B) (hO : O ∈ 𝔅.region A) (hO' : O' ∈ 𝔅.region B)
    (x : ∀ s, X s) : (O * O') x x = O x x * O' x x := by
  rw [Matrix.mul_apply]
  refine sum_eq_single x (fun y _ hy ↦ ?_) fun h ↦ absurd (mem_univ _) h
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hy
  by_cases hsA : s ∈ A
  · rw [h.apply_eq_zero hO' ⟨s, disjoint_left.1 hAB hsA, hs⟩, mul_zero]
  · rw [h.apply_eq_zero hO ⟨s, hsA, hs.symm⟩, zero_mul]

/-- **The trace of a product of operators of disjoint regions is the product of the traces.** -/
theorem regionTrace_mul (r : ∀ s, X s) (hAB : Disjoint A B) (hO : O ∈ 𝔅.region A)
    (hO' : O' ∈ 𝔅.region B) :
    regionTrace r (A ∪ B) (O * O') = regionTrace r A O * regionTrace r B O' := by
  rw [regionTrace, regionTrace, regionTrace, sum_mul_sum, ← sum_product']
  refine sum_bij' (fun x _ ↦ (A.piecewise x r, B.piecewise x r)) (fun z _ ↦ A.piecewise z.1 z.2)
    (fun x _ ↦ ?_) (fun z hz ↦ ?_) (fun x hx ↦ ?_) (fun z hz ↦ ?_) fun x _ ↦ ?_
  · refine mem_product.2 ⟨mem_regionConfigs.2 fun s hs ↦ piecewise_eq_of_notMem _ _ _ hs,
      mem_regionConfigs.2 fun s hs ↦ piecewise_eq_of_notMem _ _ _ hs⟩
  · obtain ⟨-, h2⟩ := mem_product.1 hz
    refine mem_regionConfigs.2 fun s hs ↦ ?_
    rw [mem_union, not_or] at hs
    rw [piecewise_eq_of_notMem _ _ _ hs.1, mem_regionConfigs.1 h2 s hs.2]
  · refine funext fun s ↦ ?_
    dsimp only
    by_cases hA : s ∈ A
    · rw [piecewise_eq_of_mem _ _ _ hA, piecewise_eq_of_mem _ _ _ hA]
    · rw [piecewise_eq_of_notMem _ _ _ hA]
      by_cases hB : s ∈ B
      · rw [piecewise_eq_of_mem _ _ _ hB]
      · rw [piecewise_eq_of_notMem _ _ _ hB,
          mem_regionConfigs.1 hx s (by rw [mem_union, not_or]; exact ⟨hA, hB⟩)]
  · obtain ⟨h1, h2⟩ := mem_product.1 hz
    refine Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)
    · dsimp only
      by_cases hA : s ∈ A
      · rw [piecewise_eq_of_mem _ _ _ hA, piecewise_eq_of_mem _ _ _ hA]
      · rw [piecewise_eq_of_notMem _ _ _ hA, mem_regionConfigs.1 h1 s hA]
    · dsimp only
      by_cases hB : s ∈ B
      · rw [piecewise_eq_of_mem _ _ _ hB, piecewise_eq_of_notMem _ _ _ (disjoint_right.1 hAB hB)]
      · rw [piecewise_eq_of_notMem _ _ _ hB, mem_regionConfigs.1 h2 s hB]
  · rw [h.mul_apply_self hAB hO hO']
    exact congrArg₂ (· * ·)
      (h.diag_congr hO fun s hs ↦ (piecewise_eq_of_mem _ _ _ hs).symm)
      (h.diag_congr hO' fun s hs ↦ (piecewise_eq_of_mem _ _ _ hs).symm)

/-- Sites on which an operator does not act contribute if the operator is one on their reference
state only; this is the case of one operator on a larger region. -/
theorem regionTrace_noncommProd (r : ∀ s, X s) {I : Type*} [DecidableEq I] (F : Finset I)
    (R : I → Finset V) (O : I → Matrix (∀ s, X s) (∀ s, X s) ℂ)
    (hR : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (R i) (R j)) (hO : ∀ i ∈ F, O i ∈ 𝔅.region (R i))
    (hc : (F : Set I).Pairwise (Function.onFun Commute O)) :
    F.noncommProd O hc ∈ 𝔅.region (F.biUnion R) ∧
      regionTrace r (F.biUnion R) (F.noncommProd O hc) = ∏ i ∈ F, regionTrace r (R i) (O i) := by
  induction F using Finset.induction_on with
  | empty =>
    simp only [noncommProd_empty, biUnion_empty, prod_empty]
    exact ⟨one_mem _, by rw [regionTrace_empty, one_apply_eq]⟩
  | insert i F hi ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj k hk ↦ hR j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
      (fun j hj ↦ hO j (mem_insert_of_mem hj)) (hc.mono fun j hj ↦ mem_insert_of_mem hj)
    have hd : Disjoint (R i) (F.biUnion R) := (disjoint_biUnion_right _ _ _).2 fun j hj ↦
      hR i (mem_insert_self _ _) j (mem_insert_of_mem hj) fun h ↦ hi (h ▸ hj)
    rw [noncommProd_insert_of_notMem _ _ _ _ hi, biUnion_insert, prod_insert hi]
    exact ⟨mul_mem (𝔅.mem_region_of_subset subset_union_left (hO i (mem_insert_self _ _)))
      (𝔅.mem_region_of_subset subset_union_right h1), by
        rw [h.regionTrace_mul r hd (hO i (mem_insert_self _ _)) h1, h2]⟩

end IsTraceNet

end ManyBody

end

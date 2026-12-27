/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-!
# Ratios of sums over spins with conditions on pairs

Let `r v v' k` be conditions on spins `g v` in a finite group `K` at the elements `v` of a finite
set: the *twisted* form is `g v = g v' k`, the *plain* form `g v = g v'`. For a function `F` of the
spins let `LGT.SpinRatio.ratio r F` be the sum of `F(g)` over the spins that satisfy the twisted
conditions, divided by the number of those that satisfy the plain ones.

* `LGT.SpinRatio.ratio_eq_of_embedding`: **if a subset is not connected with its complement by a
  condition, all conditions outside of it are plain, and `F` depends on the spins in it only, the
  ratio is that of the subset.**

This is used for the mean of a local operator given the clusters: it depends only on the clusters
that touch the region of the operator.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT.SpinRatio

variable {V U K : Type*} [Group K]

/-- The twisted conditions. -/
def IsTwistedSpins (r : V → V → K → Prop) (g : V → K) : Prop := ∀ v v' k, r v v' k → g v = g v' * k

/-- The plain conditions. -/
def IsPlainSpins (r : V → V → K → Prop) (g : V → K) : Prop := ∀ v v' k, r v v' k → g v = g v'

open scoped Classical in
/-- **The ratio.** -/
def ratio [Fintype K] [Fintype V] (r : V → V → K → Prop) (F : (V → K) → ℝ) : ℝ :=
  (∑ g : V → K with IsTwistedSpins r g, F g) / ((univ.filter (IsPlainSpins r)).card : ℝ)

/-- The spins on the image of `j` and those outside. -/
def glue (j : U ↪ V) : (U → K) × ({v // v ∉ Set.range j} → K) ≃ (V → K) := by
  classical
  exact ((Equiv.arrowCongr (Equiv.ofInjective j j.injective) (Equiv.refl K)).prodCongr
    (Equiv.refl _)).trans (Equiv.piEquivPiSubtypeProd (· ∈ Set.range j) fun _ ↦ K).symm

omit [Group K] in
theorem glue_apply_image (j : U ↪ V) (p : (U → K) × ({v // v ∉ Set.range j} → K)) (u : U) :
    glue j p (j u) = p.1 u := by
  have h : j u ∈ Set.range j := ⟨u, rfl⟩
  simp only [glue, Equiv.trans_apply, Equiv.piEquivPiSubtypeProd_symm_apply, h, dite_true]
  exact congrArg p.1 ((Equiv.ofInjective j j.injective).symm_apply_apply u)

omit [Group K] in
theorem glue_apply_outside (j : U ↪ V) (p : (U → K) × ({v // v ∉ Set.range j} → K)) {v : V}
    (h : v ∉ Set.range j) : glue j p v = p.2 ⟨v, h⟩ := by
  simp only [glue, Equiv.trans_apply, Equiv.piEquivPiSubtypeProd_symm_apply, h, dite_false]
  rfl

/-- **The ratio of a closed subset.** -/
theorem ratio_eq_of_embedding [Fintype K] [Fintype V] [Fintype U] (j : U ↪ V)
    {r : V → V → K → Prop} {F : (V → K) → ℝ}
    {F' : (U → K) → ℝ} (hr : ∀ v v' k, r v v' k → (v ∈ Set.range j ↔ v' ∈ Set.range j))
    (hk : ∀ v v' k, r v v' k → v ∉ Set.range j → k = 1) (hF : ∀ g, F g = F' fun u ↦ g (j u)) :
    ratio r F = ratio (fun u u' k ↦ r (j u) (j u') k) F' := by
  classical
  set P : ({v // v ∉ Set.range j} → K) → Prop := fun b ↦ ∀ v v' : {v // v ∉ Set.range j}, ∀ k,
    r v v' k → b v = b v' with hP
  have hT : ∀ p, IsTwistedSpins r (glue j p) ↔
      IsTwistedSpins (fun u u' k ↦ r (j u) (j u') k) p.1 ∧ P p.2 := fun p ↦ by
    constructor
    · refine fun h ↦ ⟨fun u u' k h' ↦ ?_, fun v v' k h' ↦ ?_⟩
      · have := h _ _ _ h'
        rwa [glue_apply_image, glue_apply_image] at this
      · have := h _ _ _ h'
        rwa [glue_apply_outside j p v.property, glue_apply_outside j p v'.property,
          hk _ _ _ h' v.property, mul_one] at this
    · rintro ⟨h1, h2⟩ v v' k h'
      by_cases hv : v ∈ Set.range j
      · obtain ⟨u, rfl⟩ := hv
        obtain ⟨u', rfl⟩ := (hr _ _ _ h').1 ⟨u, rfl⟩
        rw [glue_apply_image, glue_apply_image]
        exact h1 _ _ _ h'
      · have hv' : v' ∉ Set.range j := fun h3 ↦ hv ((hr _ _ _ h').2 h3)
        rw [glue_apply_outside j p hv, glue_apply_outside j p hv', hk _ _ _ h' hv, mul_one]
        exact h2 ⟨v, hv⟩ ⟨v', hv'⟩ k h'
  have hQ : ∀ p, IsPlainSpins r (glue j p) ↔
      IsPlainSpins (fun u u' k ↦ r (j u) (j u') k) p.1 ∧ P p.2 := fun p ↦ by
    constructor
    · refine fun h ↦ ⟨fun u u' k h' ↦ ?_, fun v v' k h' ↦ ?_⟩
      · have := h _ _ _ h'
        rwa [glue_apply_image, glue_apply_image] at this
      · have := h _ _ _ h'
        rwa [glue_apply_outside j p v.property, glue_apply_outside j p v'.property] at this
    · rintro ⟨h1, h2⟩ v v' k h'
      by_cases hv : v ∈ Set.range j
      · obtain ⟨u, rfl⟩ := hv
        obtain ⟨u', rfl⟩ := (hr _ _ _ h').1 ⟨u, rfl⟩
        rw [glue_apply_image, glue_apply_image]
        exact h1 _ _ _ h'
      · have hv' : v' ∉ Set.range j := fun h3 ↦ hv ((hr _ _ _ h').2 h3)
        rw [glue_apply_outside j p hv, glue_apply_outside j p hv']
        exact h2 ⟨v, hv⟩ ⟨v', hv'⟩ k h'
  -- the number of the spins outside
  set N : ℝ := ((univ.filter P).card : ℝ) with hN
  have hN0 : N ≠ 0 := by
    have : 0 < (univ.filter P).card := card_pos.2
      ⟨fun _ ↦ 1, mem_filter.2 ⟨mem_univ _, by simp [hP]⟩⟩
    exact (Nat.cast_pos.2 this).ne'
  have h1 : ∑ g : V → K with IsTwistedSpins r g, F g =
      (∑ a : U → K with IsTwistedSpins (fun u u' k ↦ r (j u) (j u') k) a, F' a) * N := by
    rw [sum_filter, ← (glue j).sum_comp, Fintype.sum_prod_type, sum_filter, sum_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    have h2 : ∀ b, F (glue j (a, b)) = F' a := fun b ↦ by
      rw [hF]
      exact congrArg F' (funext fun u ↦ glue_apply_image j (a, b) u)
    simp only [hT, h2]
    split_ifs with h3
    · simp only [h3, true_and]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    · simp [h3]
  have h2 : ((univ.filter (IsPlainSpins r)).card : ℝ) =
      ((univ.filter (IsPlainSpins fun u u' k ↦ r (j u) (j u') k)).card : ℝ) * N := by
    rw [card_filter, ← (glue j).sum_comp, Fintype.sum_prod_type, card_filter]
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [hQ]
    split_ifs with h3
    · simp only [h3, true_and, one_mul]
      rw [hN, card_filter]
      push_cast
      rfl
    · simp [h3]
  rw [ratio, ratio, h1, h2, mul_div_mul_right _ _ hN0]

end LGT.SpinRatio

end

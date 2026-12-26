/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-cluster weights for subgroups of a finite abelian group

Let `𝒢` be a finite abelian group, `K_e`, `e ∈ E`, subgroups, one for every link, and `D` a
subgroup. A set `ω` of open links has the weight

`w_D(ω) = Π_{e ∈ ω} a_e · |D ∩ ⋂_{e ∈ ω} K_e|`, `a_e ≥ 0` (`LGT.RandomCluster.weight`).

For spins `±1` at the vertices of a graph, with `K_e` the configurations with equal spins at the
ends of `e`, this is the random-cluster model with two colours, and a smaller `D` describes spins
that are fixed at a boundary. The number of clusters is not needed.

* **Stochastic domination** (`LGT.RandomCluster.sum_mul_weight_mul_le`): for `D' ≤ D` the mean of an
  increasing function is at least as large for `D'`. This is Holley's inequality of Mathlib, with
  `|H| |H'| ≤ |H ∩ H'| |K|` for subgroups `H, H' ≤ K` (`LGT.RandomCluster.card_mul_card_le`).
* The sum over the sets with and without a link (`LGT.RandomCluster.sum_mul_weight_eq`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.RandomCluster

variable {𝒢 : Type*} [CommGroup 𝒢] [Finite 𝒢]

/-- `|H| |H'| ≤ |H ∩ H'| |K|` for subgroups `H, H' ≤ K` of a finite abelian group. -/
theorem card_mul_card_le {H H' K : Subgroup 𝒢} (h : H ≤ K) (h' : H' ≤ K) :
    Nat.card H * Nat.card H' ≤ Nat.card K * Nat.card (H ⊓ H' : Subgroup 𝒢) := by
  have h1 := Subgroup.relIndex_mul_card H' H
  have h2 : H'.relIndex H ≤ H'.relIndex K :=
    Subgroup.relIndex_le_of_le_right h Subgroup.FiniteIndex.index_ne_zero
  have h3 := Subgroup.relIndex_mul_card H' K
  rw [inf_eq_left.2 h'] at h3
  rw [← h1, ← h3, inf_comm H H']
  calc _ = H'.relIndex H * (Nat.card (H' ⊓ H : Subgroup 𝒢) * Nat.card H') := by ring
    _ ≤ H'.relIndex K * (Nat.card (H' ⊓ H : Subgroup 𝒢) * Nat.card H') :=
      Nat.mul_le_mul_right _ h2
    _ = _ := by ring

variable {E : Type*} [Fintype E] [DecidableEq E] (K : E → Subgroup 𝒢)

/-- The elements of `D` that satisfy the constraints of the links in `ω`. -/
def comp (D : Subgroup 𝒢) (ω : Finset E) : Subgroup 𝒢 := D ⊓ ⨅ e ∈ ω, K e

variable {K} {D D' : Subgroup 𝒢} {ω ω' : Finset E}

omit [Finite 𝒢] [Fintype E] [DecidableEq E] in
theorem mem_comp {g : 𝒢} : g ∈ comp K D ω ↔ g ∈ D ∧ ∀ e ∈ ω, g ∈ K e := by
  simp [comp, Subgroup.mem_iInf]

omit [Finite 𝒢] [Fintype E] in
theorem comp_insert (e : E) : comp K D (insert e ω) = comp K (D ⊓ K e) ω := by
  ext g
  simp only [mem_comp, mem_insert, forall_eq_or_imp, Subgroup.mem_inf]
  tauto

omit [Finite 𝒢] [Fintype E] [DecidableEq E] in
theorem comp_mono (hD : D' ≤ D) (hω : ω ⊆ ω') : comp K D' ω' ≤ comp K D ω := fun g hg ↦ by
  rw [mem_comp] at hg ⊢
  exact ⟨hD hg.1, fun e he ↦ hg.2 e (hω he)⟩

variable (K)

/-- **The weight of a set of open links**, `Π_{e ∈ ω} a_e` times the number of compatible elements
of `D`. -/
def weight (a : E → ℝ) (D : Subgroup 𝒢) (ω : Finset E) : ℝ :=
  (∏ e ∈ ω, a e) * Nat.card (comp K D ω)

variable {K} {a : E → ℝ}

omit [Finite 𝒢] [Fintype E] [DecidableEq E] in
theorem weight_nonneg (ha : ∀ e, 0 ≤ a e) (D : Subgroup 𝒢) (ω : Finset E) :
    0 ≤ weight K a D ω := mul_nonneg (prod_nonneg fun e _ ↦ ha e) (Nat.cast_nonneg _)

theorem sum_weight_pos (ha : ∀ e, 0 ≤ a e) (D : Subgroup 𝒢) : 0 < ∑ ω, weight K a D ω := by
  refine sum_pos' (fun ω _ ↦ weight_nonneg ha D ω) ⟨∅, mem_univ _, ?_⟩
  rw [weight, prod_empty, one_mul]
  exact Nat.cast_pos.2 Nat.card_pos

omit [Fintype E] in
theorem weight_mul_weight_le (ha : ∀ e, 0 ≤ a e) (hD : D' ≤ D) (ω ω' : Finset E) :
    weight K a D ω * weight K a D' ω' ≤ weight K a D (ω ∩ ω') * weight K a D' (ω ∪ ω') := by
  have h1 : (∏ e ∈ ω, a e) * ∏ e ∈ ω', a e = (∏ e ∈ ω ∩ ω', a e) * ∏ e ∈ ω ∪ ω', a e := by
    rw [mul_comm (∏ e ∈ ω ∩ ω', a e), prod_union_inter]
  have h2 : comp K D' (ω ∪ ω') = comp K D ω ⊓ comp K D' ω' := by
    ext g
    simp only [mem_comp, Subgroup.mem_inf, mem_union]
    exact ⟨fun h ↦ ⟨⟨hD h.1, fun e he ↦ h.2 e (.inl he)⟩, h.1, fun e he ↦ h.2 e (.inr he)⟩,
      fun h ↦ ⟨h.2.1, fun e he ↦ he.elim (h.1.2 e) (h.2.2 e)⟩⟩
  have h3 := card_mul_card_le (comp_mono (K := K) (le_refl D) (inter_subset_left (s₁ := ω)
    (s₂ := ω'))) (comp_mono (K := K) hD (inter_subset_right (s₁ := ω) (s₂ := ω')))
  rw [← h2] at h3
  have h4 : (Nat.card (comp K D ω) : ℝ) * Nat.card (comp K D' ω') ≤
      Nat.card (comp K D (ω ∩ ω')) * Nat.card (comp K D' (ω ∪ ω')) := by exact_mod_cast h3
  have h5 : 0 ≤ (∏ e ∈ ω, a e) * ∏ e ∈ ω', a e :=
    mul_nonneg (prod_nonneg fun e _ ↦ ha e) (prod_nonneg fun e _ ↦ ha e)
  calc _ = ((∏ e ∈ ω, a e) * ∏ e ∈ ω', a e) *
        (Nat.card (comp K D ω) * Nat.card (comp K D' ω')) := by rw [weight, weight]; ring
    _ ≤ ((∏ e ∈ ω, a e) * ∏ e ∈ ω', a e) *
        (Nat.card (comp K D (ω ∩ ω')) * Nat.card (comp K D' (ω ∪ ω'))) :=
      mul_le_mul_of_nonneg_left h4 h5
    _ = _ := by rw [h1, weight, weight]; ring

/-- **Stochastic domination**: fewer allowed elements favour more open links. For `D' ≤ D` the mean
of an increasing function is larger for `D'`. -/
theorem sum_mul_weight_mul_le (ha : ∀ e, 0 ≤ a e) (hD : D' ≤ D) {f : Finset E → ℝ}
    (hf0 : ∀ ω, 0 ≤ f ω) (hf : Monotone f) :
    (∑ ω, f ω * weight K a D ω) * ∑ ω, weight K a D' ω ≤
      (∑ ω, f ω * weight K a D' ω) * ∑ ω, weight K a D ω := by
  set Z := ∑ ω, weight K a D ω with hZ
  set Z' := ∑ ω, weight K a D' ω with hZ'
  have hZ0 : 0 < Z := sum_weight_pos ha D
  have hZ'0 : 0 < Z' := sum_weight_pos ha D'
  have h1 := holley (μ := f) (f := fun ω ↦ weight K a D ω / Z) (g := fun ω ↦ weight K a D' ω / Z')
    hf0 (fun ω ↦ div_nonneg (weight_nonneg ha D ω) hZ0.le)
    (fun ω ↦ div_nonneg (weight_nonneg ha D' ω) hZ'0.le) hf
    (by rw [← sum_div, ← sum_div, div_self hZ0.ne', div_self hZ'0.ne']) fun ω ω' ↦ by
      rw [div_mul_div_comm, div_mul_div_comm]
      exact div_le_div_of_nonneg_right (weight_mul_weight_le ha hD ω ω') (mul_pos hZ0 hZ'0).le
  simp only [← mul_div_assoc, ← sum_div] at h1
  rwa [div_le_div_iff₀ hZ0 hZ'0] at h1

/-- The sum over the sets with and without the link `e`. -/
theorem sum_mul_weight_eq (e : E) (D : Subgroup 𝒢) (f : Finset E → ℝ) :
    ∑ ω, f ω * weight K a D ω = ∑ ω, f ω * weight K (Function.update a e 0) D ω +
      a e * ∑ ω, f (insert e ω) * weight K (Function.update a e 0) (D ⊓ K e) ω := by
  have h1 : ∀ ω : Finset E, e ∈ ω → ∏ i ∈ ω, Function.update a e 0 i = 0 := fun ω h ↦
    prod_eq_zero h (Function.update_self ..)
  have h2 : ∀ ω : Finset E, e ∉ ω → ∏ i ∈ ω, Function.update a e 0 i = ∏ i ∈ ω, a i :=
    fun ω h ↦ prod_congr rfl fun i hi ↦
      Function.update_of_ne (fun h' ↦ h (by rw [← h']; exact hi)) _ _
  have h3 : ∀ g : Finset E → ℝ, ∑ ω, g ω = ∑ ω with e ∉ ω, (g ω + g (insert e ω)) := fun g ↦ by
    rw [sum_add_distrib, ← sum_filter_add_sum_filter_not univ fun ω ↦ e ∉ ω]
    congr 1
    refine sum_nbij' (fun ω ↦ ω.erase e) (fun ω ↦ insert e ω) ?_ ?_ ?_ ?_ ?_
    · intro ω _; simp
    · intro ω _; simp
    · intro ω hω
      exact insert_erase (not_not.1 (mem_filter.1 hω).2)
    · intro ω hω
      exact erase_insert (mem_filter.1 hω).2
    · intro ω hω
      rw [insert_erase (not_not.1 (mem_filter.1 hω).2)]
  rw [h3 fun ω ↦ f ω * weight K a D ω, h3 fun ω ↦ f ω * weight K (Function.update a e 0) D ω,
    h3 fun ω ↦ f (insert e ω) * weight K (Function.update a e 0) (D ⊓ K e) ω, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun ω hω ↦ ?_
  have he := (mem_filter.1 hω).2
  simp only [weight, h1 _ (mem_insert_self e ω), h2 ω he, prod_insert he, zero_mul, mul_zero,
    add_zero, comp_insert]
  ring

end LGT.RandomCluster

end

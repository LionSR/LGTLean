/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.Forest
import LGTLean.Gauge.Sublattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith

/-!
# The cost of a cycle in a flow of fixed divergence

Suppose that, away from zero, adding and subtracting one unit
of flux lowers the cost on link `e` by at least `δ e` on average.
On any cycle of occupied links, adding a unit of circulation in
one of the two directions saves at least the sum of those amounts.
In particular, if every saving is positive, the occupied links of
every minimum form a forest.

We use the divergence of arXiv:1503.02312v2, lines 749–752, with
values in an additive group. The result applies in particular to
central flux in the cyclic group of order `N`.
-/

open Finset

namespace LGT.Lattice

variable {V E X : Type*} {Λ : Lattice V E} [DecidableEq E]

/-- Every link used by a path without repeated links carries one
unit of its flow, with the sign given by the traversal. -/
theorem Path.flow_eq_one_or_neg_one : ∀ {x y : V} (p : Λ.Path x y),
    p.links.card = p.length → ∀ e ∈ p.links, p.flow e = 1 ∨ p.flow e = -1
  | _, _, .nil _, _ => by simp [links]
  | _, _, .forward i p, hc => by
    obtain ⟨hi, hp⟩ := notMem_links_of_card p i hc
    intro e he
    rcases mem_insert.mp he with rfl | he
    · simp [flow, flow_eq_zero_of_notMem_links p hi]
    have hn : e ≠ i := fun h ↦ hi (h ▸ he)
    simpa [flow, hn] using flow_eq_one_or_neg_one p hp e he
  | _, _, .backward i p, hc => by
    obtain ⟨hi, hp⟩ := notMem_links_of_card p i hc
    intro e he
    rcases mem_insert.mp he with rfl | he
    · simp [flow, flow_eq_zero_of_notMem_links p hi]
    have hn : e ≠ i := fun h ↦ hi (h ▸ he)
    simpa [flow, hn] using flow_eq_one_or_neg_one p hp e he

variable [DecidableEq V] [Fintype E] [AddCommGroup X]
  {c : E → X → ℝ} {a : X} {δ : E → ℝ}

omit [DecidableEq V] in
/-- The two opposite unit circulations along an occupied cycle.
This form of the inequality allows a vanishing second difference. -/
theorem sum_cost_cycle_pair
    (hc : ∀ e x, x ≠ 0 → c e (x + a) + c e (x - a) + 2 * δ e ≤ 2 * c e x)
    {l : E → X} {x : V} (p : Λ.Path x x) (hp : p.links.card = p.length)
    (hl : ∀ e ∈ p.links, l e ≠ 0) :
    let d : E → X := fun e ↦ p.flow e • a
    (∑ e, c e ((l + d) e)) + (∑ e, c e ((l - d) e)) +
      2 * ∑ e ∈ p.links, δ e ≤ 2 * ∑ e, c e (l e) := by
  let d : E → X := fun e ↦ p.flow e • a
  have hz (e) (he : e ∉ p.links) : d e = 0 := by
    simp [d, p.flow_eq_zero_of_notMem_links he]
  have h (e) : c e ((l + d) e) + c e ((l - d) e) + 2 * (if e ∈ p.links then δ e else 0) ≤
      2 * c e (l e) := by
    simp only [Pi.add_apply, Pi.sub_apply]
    by_cases he : e ∈ p.links
    · rw [ite_eq_left he]
      rcases p.flow_eq_one_or_neg_one hp e he with h | h
      · simpa only [d, h, one_smul] using hc e _ (hl e he)
      simp only [d, h, neg_smul, one_smul, sub_neg_eq_add, ← sub_eq_add_neg]
      rw [add_comm (c e (l e - a))]
      exact hc e _ (hl e he)
    rw [ite_eq_right he, hz e he, add_zero, sub_zero, mul_zero, add_zero, two_mul]
  have hh := sum_le_sum (s := univ) (fun e _ ↦ h e)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter,
    filter_mem_eq_inter, univ_inter] at hh
  exact hh

/-- The total saving on a cycle can be achieved by a single change of
flow, preserving the divergence at every vertex and the zeros of the
original flow. -/
theorem exists_lower_cost_on_cycle
    (hc : ∀ e x, x ≠ 0 → c e (x + a) + c e (x - a) + 2 * δ e ≤ 2 * c e x)
    {l : E → X} {x : V} (p : Λ.Path x x) (hp : p.links.card = p.length)
    (hl : ∀ e ∈ p.links, l e ≠ 0) :
    ∃ k : E → X, Λ.divergence k = Λ.divergence l ∧ (∀ e ∉ p.links, k e = l e) ∧
      (∑ e, c e (k e)) + ∑ e ∈ p.links, δ e ≤ ∑ e, c e (l e) := by
  let d : E → X := fun e ↦ p.flow e • a
  have hd : Λ.IsDivergenceFree d := p.isDivergenceFree_zsmul_flow a
  have hz (e) (he : e ∉ p.links) : d e = 0 := by
    simp [d, p.flow_eq_zero_of_notMem_links he]
  have hh := sum_cost_cycle_pair hc p hp hl
  dsimp only at hh
  by_cases hle : (∑ e, c e ((l + d) e)) + ∑ e ∈ p.links, δ e ≤ ∑ e, c e (l e)
  · exact ⟨l + d, funext fun v ↦ by rw [divergence_add, hd v, add_zero],
      fun e he ↦ by rw [Pi.add_apply, hz _ he, add_zero], hle⟩
  exact ⟨l - d, funext fun v ↦ by rw [divergence_sub, hd v, sub_zero],
    fun e he ↦ by rw [Pi.sub_apply, hz _ he, sub_zero], by
      unfold d at hle ⊢
      linarith only [hle, hh]⟩

/-- A minimizing flow cannot carry a cycle under strict concavity
away from zero. -/
theorem no_cycle_of_minimum
    (hc : ∀ e x, x ≠ 0 → c e (x + a) + c e (x - a) + 2 * δ e ≤ 2 * c e x)
    (hδ : ∀ e, 0 < δ e) {l : E → X}
    (hm : ∀ k : E → X, Λ.divergence k = Λ.divergence l → (∑ e, c e (l e)) ≤ ∑ e, c e (k e))
    {x : V} (p : Λ.Path x x) (hp : p.links.card = p.length)
    (hl : ∀ e ∈ p.links, l e ≠ 0) : p.length = 0 := by
  by_contra hn
  obtain ⟨k, hk, _, h⟩ := exists_lower_cost_on_cycle hc p hp hl
  have hpos : 0 < ∑ e ∈ p.links, δ e :=
    sum_pos (fun e _ ↦ hδ e) (card_pos.mp (hp.trans_gt (Nat.pos_of_ne_zero hn)))
  linarith only [hm k hk, hpos, h]

omit [DecidableEq V] [Fintype E] in
/-- Forgetting the restriction on the links preserves both the
length and the set of links of a path. -/
theorem Path.exists_ambient (Y : Finset E) :
    ∀ {x y : V} (p : (Λ.sublattice Y id).Path x y),
      ∃ q : Λ.Path x y, q.links = p.links.image Subtype.val ∧ q.length = p.length
  | _, _, .nil v => ⟨.nil v, by simp [links], rfl⟩
  | _, _, .forward e p => by
    obtain ⟨q, hq, hl⟩ := exists_ambient Y p
    exact ⟨.forward e.val q, by
      simp only [links, image_insert]
      exact congrArg (insert e.val) hq, congrArg (· + 1) hl⟩
  | _, _, .backward e p => by
    obtain ⟨q, hq, hl⟩ := exists_ambient Y p
    exact ⟨.backward e.val q, by
      simp only [links, image_insert]
      exact congrArg (insert e.val) hq, congrArg (· + 1) hl⟩

omit [DecidableEq V] [Fintype E] in
/-- It suffices to check absence of cycles in the ambient graph. -/
theorem isForest_sublattice_of_no_cycle {Y : Finset E}
    (h : ∀ (x : V) (p : Λ.Path x x), p.links.card = p.length → p.links ⊆ Y → p.length = 0) :
    (Λ.sublattice Y id).IsForest := by
  intro x p hp
  obtain ⟨q, hq, hl⟩ := p.exists_ambient Y
  rw [← hl]
  refine h x q ?_ ?_
  · rw [hq, card_image_of_injective _ Subtype.val_injective, hp, hl]
  intro e he
  rw [hq] at he
  obtain ⟨e, _, rfl⟩ := mem_image.mp he
  exact e.property

/-- Every subset of the nonzero links of a minimizing flow forms
a forest, even with loops and multiple links in the ambient graph. -/
theorem isForest_of_minimum
    (hc : ∀ e x, x ≠ 0 → c e (x + a) + c e (x - a) + 2 * δ e ≤ 2 * c e x)
    (hδ : ∀ e, 0 < δ e) {l : E → X}
    (hm : ∀ k : E → X, Λ.divergence k = Λ.divergence l → (∑ e, c e (l e)) ≤ ∑ e, c e (k e))
    {Y : Finset E} (hY : ∀ e ∈ Y, l e ≠ 0) : (Λ.sublattice Y id).IsForest := by
  exact isForest_sublattice_of_no_cycle fun _ p hp hs ↦
    no_cycle_of_minimum hc hδ hm p hp (fun e he ↦ hY e (hs he))

omit [DecidableEq E] in
/-- Removing zero links does not change the divergence. -/
theorem divergence_sublattice {l : E → X} {Y : Finset E} (hY : ∀ e ∉ Y, l e = 0) :
    (Λ.sublattice Y id).divergence (fun e ↦ l e) = Λ.divergence l := by
  classical
  ext v
  have he (f : E → V) :
      (∑ e : Y, if f e = v then l e else 0) = ∑ e, if f e = v then l e else 0 := by
    rw [sum_coe_sort Y (fun e ↦ if f e = v then l e else 0)]
    exact sum_subset (subset_univ Y) fun e _ he ↦ by simp [hY e he]
  exact congrArg₂ (· - ·) (he Λ.src) (he Λ.dst)

omit [DecidableEq E] in
/-- The divergence and the occupied links of a minimizing flow
determine it uniquely. A second flow may use fewer links in the
hypothesis, but equality forces all of them. -/
theorem eq_of_support_of_minimum [Finite V]
    (hc : ∀ e x, x ≠ 0 → c e (x + a) + c e (x - a) + 2 * δ e ≤ 2 * c e x)
    (hδ : ∀ e, 0 < δ e) {l : E → X}
    (hm : ∀ k : E → X, Λ.divergence k = Λ.divergence l → (∑ e, c e (l e)) ≤ ∑ e, c e (k e))
    {k : E → X} (hk : Λ.divergence k = Λ.divergence l)
    (hs : ∀ e, l e = 0 → k e = 0) : k = l := by
  classical
  let Y := univ.filter fun e ↦ l e ≠ 0
  have hz (e) (he : e ∉ Y) : l e = 0 := by simpa [Y] using he
  have hF := isForest_of_minimum hc hδ hm (Y := Y) (fun _ he ↦ (mem_filter.mp he).2)
  have he : (fun e : Y ↦ k e) = (fun e : Y ↦ l e) := by
    apply hF.divergence_injective
    beta_reduce
    rw [divergence_sublattice (l := k) (fun e he ↦ hs e (hz e he)), divergence_sublattice hz, hk]
  funext e
  by_cases h : e ∈ Y
  · exact congrFun he ⟨e, h⟩
  exact (hs e (hz e h)).trans (hz e h).symm

/-- Weak concavity suffices to find a forest inside any given
support, with the same divergence and no larger cost. A second,
strictly concave price is used only to choose among minimizers. -/
theorem exists_subforest_of_concave [Finite X] [DecidableEq X] {b : E → X → ℝ}
    (hb : ∀ e x, x ≠ 0 → b e (x + a) + b e (x - a) ≤ 2 * b e x)
    (hc : ∀ e x, x ≠ 0 → c e (x + a) + c e (x - a) + 2 * δ e ≤ 2 * c e x)
    (hδ : ∀ e, 0 < δ e) (l : E → X) :
    ∃ k : E → X, Λ.divergence k = Λ.divergence l ∧ (∀ e, l e = 0 → k e = 0) ∧
      (Λ.sublattice (univ.filter fun e ↦ k e ≠ 0) id).IsForest ∧
      (∑ e, b e (k e)) ≤ ∑ e, b e (l e) := by
  let S := {k : E → X | Λ.divergence k = Λ.divergence l ∧ ∀ e, l e = 0 → k e = 0}
  let B (k : E → X) := ∑ e, b e (k e)
  let C (k : E → X) := ∑ e, c e (k e)
  have hl : l ∈ S := ⟨rfl, fun _ ↦ id⟩
  obtain ⟨m, hm, hm'⟩ := Set.exists_min_image S B (Set.toFinite _) ⟨l, hl⟩
  let U := {j | j ∈ S ∧ B j = B m}
  obtain ⟨k, hk, hk'⟩ := Set.exists_min_image U C (Set.toFinite _) ⟨m, hm, rfl⟩
  have he : B k = B m := hk.2
  obtain ⟨hdiv, hz⟩ := (show k ∈ S from hk.1)
  refine ⟨k, hdiv, hz, isForest_sublattice_of_no_cycle ?_, he.le.trans (hm' l hl)⟩
  intro x p hp hsub
  by_contra hn
  have hkp (e) (he : e ∈ p.links) : k e ≠ 0 := (mem_filter.mp (hsub he)).2
  let d : E → X := fun e ↦ p.flow e • a
  have hd : Λ.IsDivergenceFree d := p.isDivergenceFree_zsmul_flow a
  have hd0 (e) (he : l e = 0) : d e = 0 := by
    have hh : e ∉ p.links := fun hh ↦ hkp _ hh (hz _ he)
    simp [d, p.flow_eq_zero_of_notMem_links hh]
  have h₁ : k + d ∈ S := ⟨funext fun v ↦ by
    rw [divergence_add, hd v, add_zero, hdiv],
    fun e he ↦ by rw [Pi.add_apply, hd0 e he, add_zero, hz e he]⟩
  have h₂ : k - d ∈ S := ⟨funext fun v ↦ by
    rw [divergence_sub, hd v, sub_zero, hdiv],
    fun e he ↦ by rw [Pi.sub_apply, hd0 e he, sub_zero, hz e he]⟩
  have hweak : B (k + d) + B (k - d) ≤ 2 * B k := by
    have h := sum_cost_cycle_pair (a := a) (c := b) (δ := fun _ ↦ 0)
      (fun e x hx ↦ by simpa using hb e x hx) p hp hkp
    simp only [sum_const_zero, mul_zero, add_zero] at h
    exact h
  have hm₁ := hm' _ h₁
  have hm₂ := hm' _ h₂
  have h₁' : k + d ∈ U := ⟨h₁, by linarith only [hm₁, hm₂, hweak, he]⟩
  have h₂' : k - d ∈ U := ⟨h₂, by linarith only [hm₁, hm₂, hweak, he]⟩
  have hstrong : C (k + d) + C (k - d) + 2 * ∑ e ∈ p.links, δ e ≤ 2 * C k :=
    sum_cost_cycle_pair hc p hp hkp
  have hpos : 0 < ∑ e ∈ p.links, δ e :=
    sum_pos (fun e _ ↦ hδ e) (card_pos.mp (hp.trans_gt (Nat.pos_of_ne_zero hn)))
  linarith only [hk' _ h₁', hk' _ h₂', hstrong, hpos]

end LGT.Lattice

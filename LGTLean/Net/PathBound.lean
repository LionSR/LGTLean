/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LGTLean.Net.DisjointClusters

/-!
# Connection probabilities from a superharmonic function

Let `O` be a random set of open elements `e`, each one a set `S e` of vertices, such that the
elements of a set `F` are all open with a probability of at most `∏_{e ∈ F} p e`. A path of open
elements from a vertex `v` to a set `Z` can be chosen so that it uses every element once. So the
probability that `v` is connected with `Z` is at most a sum over paths which do not use the last
element again.

* `LGT.Clusters.sum_reach_le` — **let `h v o ≥ 0` be a function of the vertex `v` and the last
  element `o` with `h ≥ 1` on `Z` and, for `v ∉ Z`,**

  `∑_{e ∋ v, e ≠ o} p e ∑_{v' ∈ S e, v' ≠ v} h v' e ≤ h v o`.

  **Then `v` is connected with `Z` with a probability of at most `h v none`.** There is no loss for
  long straight pieces of a path, in contrast to a condition with `e = o` in the sum: the elements
  of a line can have probabilities close to one.
* `LGT.Clusters.sum_subset_oddsWeight_le` — the hypothesis on `O` holds for independent elements.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT.Clusters

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {S : E → Finset V}

/-- **The first element of a path is not used again.** -/
theorem Reach.exists_first {G : Finset E} {v z : V} (h : Reach S G {v} z) (hz : z ≠ v) :
    ∃ e ∈ G, v ∈ S e ∧ ∃ v' ∈ S e, v' ≠ v ∧ Reach S (G.erase e) {v'} z := by
  suffices h1 : z = v ∨ ∃ e ∈ G, v ∈ S e ∧ ∃ v' ∈ S e, v' ≠ v ∧ Reach S (G.erase e) {v'} z from
    h1.resolve_left hz
  clear hz
  induction h with
  | start hv => exact Or.inl (mem_singleton.1 hv)
  | @step u x g _ hg hu hx ih =>
    by_cases hxv : x = v
    · exact Or.inl hxv
    right
    rcases ih with rfl | ⟨e, he, hve, v', hv', hne, h1⟩
    · exact ⟨g, hg, hu, x, hx, hxv, .start (mem_singleton_self _)⟩
    · by_cases hge : g = e
      · exact ⟨e, he, hve, x, hge ▸ hx, hxv, .start (mem_singleton_self _)⟩
      · exact ⟨e, he, hve, v', hv', hne, .step h1 (mem_erase.2 ⟨hge, hg⟩) hu hx⟩

variable (S) in
/-- There is a path of at most `n` open elements from the vertex to `Z` that uses no element of `F`
and no element twice. -/
def HasPath (Z : Set V) (O : Finset E) : ℕ → Finset E → V → Prop
  | 0, _, v => v ∈ Z
  | n + 1, F, v => v ∈ Z ∨
      ∃ e, v ∈ S e ∧ e ∉ F ∧ e ∈ O ∧ ∃ v' ∈ S e, v' ≠ v ∧ HasPath Z O n (insert e F) v'

theorem hasPath_of_reach {Z : Set V} {O : Finset E} {n : ℕ} {F : Finset E} {v z : V}
    (hn : (O \ F).card ≤ n) (hz : z ∈ Z) (h : Reach S (O \ F) {v} z) : HasPath S Z O n F v := by
  induction n generalizing F v with
  | zero =>
    rw [card_eq_zero.1 (Nat.le_zero.1 hn)] at h
    have h1 : z = v := by
      by_contra h2
      obtain ⟨e, he, _⟩ := h.exists_first h2
      exact notMem_empty e he
    exact h1 ▸ hz
  | succ n ih =>
    by_cases h2 : z = v
    · exact Or.inl (h2 ▸ hz)
    obtain ⟨e, he, hve, v', hv', hne, h1⟩ := h.exists_first h2
    have he' := Finset.mem_sdiff.1 he
    have h3 : (O \ F).erase e = O \ insert e F := by
      ext x
      simp only [mem_erase, Finset.mem_sdiff, mem_insert, not_or]
      tauto
    refine Or.inr ⟨e, hve, he'.2, he'.1, v', hv', hne, ih ?_ (h3 ▸ h1)⟩
    rw [← h3, card_erase_of_mem he]
    omega

open scoped Classical in
/-- The bound for paths with at most `n` elements, given that the elements of `F` are open. -/
private theorem sum_hasPath_le [Fintype E] {w : Finset E → ℝ} (hw : ∀ O, 0 ≤ w O) {D : Finset E}
    {p : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    (hF : ∀ F : Finset E, ∑ O ∈ D.powerset with F ⊆ O, w O ≤ (∏ e ∈ F, p e) * ∑ O ∈ D.powerset, w O)
    {Z : Set V} {h : V → Option E → ℝ} (h0 : ∀ v o, 0 ≤ h v o) (hZ : ∀ v ∈ Z, ∀ o, 1 ≤ h v o)
    (hsup : ∀ v ∉ Z, ∀ o, ∑ e with v ∈ S e ∧ some e ≠ o,
      p e * ∑ v' ∈ (S e).erase v, h v' (some e) ≤ h v o)
    (n : ℕ) (F : Finset E) (v : V) (o : Option E) (ho : ∀ e, o = some e → e ∈ F) :
    ∑ O ∈ D.powerset with F ⊆ O ∧ HasPath S Z O n F v, w O ≤
      h v o * ((∏ e ∈ F, p e) * ∑ O ∈ D.powerset, w O) := by
  have hW : 0 ≤ ∑ O ∈ D.powerset, w O := sum_nonneg fun O _ ↦ hw O
  have hP : ∀ F : Finset E, 0 ≤ ∏ e ∈ F, p e := fun F ↦ prod_nonneg fun e _ ↦ hp e
  have hstart : ∀ n F v o, v ∈ Z → ∑ O ∈ D.powerset with F ⊆ O ∧ HasPath S Z O n F v, w O ≤
      h v o * ((∏ e ∈ F, p e) * ∑ O ∈ D.powerset, w O) := fun n F v o hv ↦ by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun O hO ↦ ?_) fun O _ _ ↦ hw O)
      ((hF F).trans (le_mul_of_one_le_left (mul_nonneg (hP F) hW) (hZ v hv o)))
    obtain ⟨h1, h2, _⟩ := mem_filter.1 hO
    exact mem_filter.2 ⟨h1, h2⟩
  induction n generalizing F v o with
  | zero =>
    by_cases hv : v ∈ Z
    · exact hstart 0 F v o hv
    · rw [sum_eq_zero fun O hO ↦ absurd (mem_filter.1 hO).2.2 hv]
      exact mul_nonneg (h0 v o) (mul_nonneg (hP F) hW)
  | succ n ih =>
    by_cases hv : v ∈ Z
    · exact hstart _ F v o hv
    set A := univ.filter fun e ↦ v ∈ S e ∧ e ∉ F with hA
    calc _ ≤ ∑ e ∈ A, ∑ v' ∈ (S e).erase v, ∑ O ∈ D.powerset with
          insert e F ⊆ O ∧ HasPath S Z O n (insert e F) v', w O := by
          simp only [sum_filter]
          rw [sum_congr rfl fun e _ ↦ sum_comm, sum_comm]
          refine sum_le_sum fun O _ ↦ ?_
          have h1 : ∀ e v', 0 ≤ if insert e F ⊆ O ∧ HasPath S Z O n (insert e F) v' then w O
              else 0 := fun e v' ↦ by split_ifs; exacts [hw O, le_rfl]
          split_ifs with h2
          · obtain ⟨h3, h4 | ⟨e, h5, h6, h7, v', h8, h9, h10⟩⟩ := h2
            · exact absurd h4 hv
            refine le_trans ?_ (single_le_sum (fun e _ ↦ sum_nonneg fun v' _ ↦ h1 e v')
              (mem_filter.2 ⟨mem_univ e, h5, h6⟩ : e ∈ A))
            refine le_trans ?_ (single_le_sum (fun v' _ ↦ h1 e v') (mem_erase.2 ⟨h9, h8⟩))
            simp [insert_subset h7 h3, h10]
          · exact sum_nonneg fun e _ ↦ sum_nonneg fun v' _ ↦ h1 e v'
      _ ≤ ∑ e ∈ A, ∑ v' ∈ (S e).erase v,
            h v' (some e) * ((p e * ∏ e ∈ F, p e) * ∑ O ∈ D.powerset, w O) := by
          refine sum_le_sum fun e he ↦ sum_le_sum fun v' _ ↦ ?_
          have h1 := ih (insert e F) v' (some e) fun e' he' ↦ by
            rw [← Option.some.inj he']; exact mem_insert_self _ _
          rwa [prod_insert (mem_filter.1 he).2.2] at h1
      _ = (∑ e ∈ A, p e * ∑ v' ∈ (S e).erase v, h v' (some e)) *
            ((∏ e ∈ F, p e) * ∑ O ∈ D.powerset, w O) := by
          rw [sum_mul]
          refine sum_congr rfl fun e _ ↦ ?_
          rw [← sum_mul]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ (hsup v hv o)) (mul_nonneg (hP F) hW)
          refine sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) fun e _ _ ↦
            mul_nonneg (hp e) (sum_nonneg fun v' _ ↦ h0 _ _)
          obtain ⟨_, h1, h2⟩ := mem_filter.1 he
          exact mem_filter.2 ⟨mem_univ _, h1, fun h3 ↦ h2 (ho e h3.symm)⟩

open scoped Classical in
/-- **Connection probabilities from a superharmonic function**, also given that the elements of a
set `F` are open and are not used. See the module docstring. -/
theorem sum_reach_sdiff_le [Fintype E] {w : Finset E → ℝ} (hw : ∀ O, 0 ≤ w O) {D : Finset E}
    {p : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    (hF : ∀ F : Finset E, ∑ O ∈ D.powerset with F ⊆ O, w O ≤ (∏ e ∈ F, p e) * ∑ O ∈ D.powerset, w O)
    {Z : Set V} {h : V → Option E → ℝ} (h0 : ∀ v o, 0 ≤ h v o) (hZ : ∀ v ∈ Z, ∀ o, 1 ≤ h v o)
    (hsup : ∀ v ∉ Z, ∀ o, ∑ e with v ∈ S e ∧ some e ≠ o,
      p e * ∑ v' ∈ (S e).erase v, h v' (some e) ≤ h v o)
    (F : Finset E) (v : V) (o : Option E) (ho : ∀ e, o = some e → e ∈ F) :
    ∑ O ∈ D.powerset with F ⊆ O ∧ ∃ z ∈ Z, Reach S (O \ F) {v} z, w O ≤
      h v o * ((∏ e ∈ F, p e) * ∑ O ∈ D.powerset, w O) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun O hO ↦ ?_) fun O _ _ ↦ hw O)
    (sum_hasPath_le hw hp hF h0 hZ hsup (Fintype.card E) F v o ho)
  obtain ⟨h1, h2, z, h3, h4⟩ := mem_filter.1 hO
  exact mem_filter.2 ⟨h1, h2, hasPath_of_reach (card_le_univ _) h3 h4⟩

open scoped Classical in
/-- **Connection probabilities from a superharmonic function.** See the module docstring. -/
theorem sum_reach_le [Fintype E] {w : Finset E → ℝ} (hw : ∀ O, 0 ≤ w O) {D : Finset E}
    {p : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    (hF : ∀ F : Finset E, ∑ O ∈ D.powerset with F ⊆ O, w O ≤ (∏ e ∈ F, p e) * ∑ O ∈ D.powerset, w O)
    {Z : Set V} {h : V → Option E → ℝ} (h0 : ∀ v o, 0 ≤ h v o) (hZ : ∀ v ∈ Z, ∀ o, 1 ≤ h v o)
    (hsup : ∀ v ∉ Z, ∀ o, ∑ e with v ∈ S e ∧ some e ≠ o,
      p e * ∑ v' ∈ (S e).erase v, h v' (some e) ≤ h v o) (v : V) :
    ∑ O ∈ D.powerset with ∃ z ∈ Z, Reach S O {v} z, w O ≤ h v none * ∑ O ∈ D.powerset, w O := by
  simpa using sum_reach_sdiff_le hw hp hF h0 hZ hsup ∅ v none fun e he ↦ by simp at he

open scoped Classical in
/-- **The cluster of an open element.** For an element `ℓ` with the vertices `S ℓ`: it is open and
connected with `Z` with a probability of at most `p ℓ ∑_{v ∈ S ℓ} h v ℓ`. -/
theorem sum_reach_element_le [Fintype E] {w : Finset E → ℝ} (hw : ∀ O, 0 ≤ w O) {D : Finset E}
    {p : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    (hF : ∀ F : Finset E, ∑ O ∈ D.powerset with F ⊆ O, w O ≤ (∏ e ∈ F, p e) * ∑ O ∈ D.powerset, w O)
    {Z : Set V} {h : V → Option E → ℝ} (h0 : ∀ v o, 0 ≤ h v o) (hZ : ∀ v ∈ Z, ∀ o, 1 ≤ h v o)
    (hsup : ∀ v ∉ Z, ∀ o, ∑ e with v ∈ S e ∧ some e ≠ o,
      p e * ∑ v' ∈ (S e).erase v, h v' (some e) ≤ h v o) (ℓ : E) :
    ∑ O ∈ D.powerset with ℓ ∈ O ∧ ∃ z ∈ Z, Reach S O (S ℓ) z, w O ≤
      p ℓ * (∑ v ∈ S ℓ, h v (some ℓ)) * ∑ O ∈ D.powerset, w O := by
  have key : ∀ O : Finset E, ∀ z, Reach S O (S ℓ) z → ∃ v ∈ S ℓ, Reach S (O \ {ℓ}) {v} z :=
    fun O z h1 ↦ by
      induction h1 with
      | start hv => exact ⟨_, hv, .start (mem_singleton_self _)⟩
      | @step u x g _ hg hu hx ih =>
        by_cases hgl : g = ℓ
        · exact ⟨x, hgl ▸ hx, .start (mem_singleton_self _)⟩
        · obtain ⟨v, hv, h2⟩ := ih
          exact ⟨v, hv, .step h2 (Finset.mem_sdiff.2 ⟨hg, by simpa using hgl⟩) hu hx⟩
  calc _ ≤ ∑ v ∈ S ℓ, ∑ O ∈ D.powerset with {ℓ} ⊆ O ∧ ∃ z ∈ Z, Reach S (O \ {ℓ}) {v} z, w O := by
        simp only [sum_filter]
        rw [sum_comm]
        refine sum_le_sum fun O _ ↦ ?_
        have h1 : ∀ v, 0 ≤ if {ℓ} ⊆ O ∧ ∃ z ∈ Z, Reach S (O \ {ℓ}) {v} z then w O else 0 :=
          fun v ↦ by split_ifs; exacts [hw O, le_rfl]
        split_ifs with h2
        · obtain ⟨h3, z, h4, h5⟩ := h2
          obtain ⟨v, hv, h6⟩ := key O z h5
          refine le_trans ?_ (single_le_sum (fun v _ ↦ h1 v) hv)
          rw [ite_eq_left ⟨singleton_subset_iff.2 h3, z, h4, h6⟩]
        · exact sum_nonneg fun v _ ↦ h1 v
    _ ≤ ∑ v ∈ S ℓ, h v (some ℓ) * ((∏ e ∈ {ℓ}, p e) * ∑ O ∈ D.powerset, w O) :=
        sum_le_sum fun v _ ↦ sum_reach_sdiff_le hw hp hF h0 hZ hsup {ℓ} v (some ℓ)
          fun e he ↦ by rw [← Option.some.inj he]; exact mem_singleton_self _
    _ = _ := by
        rw [← sum_mul, prod_singleton]
        ring

/-! ### Independent elements -/

/-- The weight of independent elements, normalized by the one of the empty set. `a e = p/(1 - p)`
for an element that is open with the probability `p`. -/
def oddsWeight (a : E → ℝ) (O : Finset E) : ℝ := ∏ e ∈ O, a e

omit [DecidableEq E] in
theorem oddsWeight_nonneg {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) (O : Finset E) : 0 ≤ oddsWeight a O :=
  prod_nonneg fun e _ ↦ ha e

omit [DecidableEq V] in
/-- Independent elements have a multiplicative weight, if no `S e` is empty. -/
theorem isMultiplicative_oddsWeight (hS : ∀ e, (S e).Nonempty) (a : E → ℝ) :
    IsMultiplicative S (oddsWeight a) := fun O₁ O₂ h ↦ by
  refine prod_union (disjoint_left.2 fun e h1 h2 ↦ ?_)
  obtain ⟨v, hv⟩ := hS e
  exact disjoint_left.1 (h e h1 e h2) hv hv

omit [DecidableEq V] in
theorem sum_oddsWeight (a : E → ℝ) (D : Finset E) :
    ∑ O ∈ D.powerset, oddsWeight a O = ∏ e ∈ D, (1 + a e) := by
  rw [prod_one_add]
  rfl

omit [DecidableEq V] in
/-- **For independent elements the elements of `F` are open with at most the product of the
probabilities**, for every set `D` of allowed elements. -/
theorem sum_subset_oddsWeight_le {p : E → ℝ} (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e < 1)
    (D F : Finset E) :
    ∑ O ∈ D.powerset with F ⊆ O, oddsWeight (fun e ↦ p e / (1 - p e)) O ≤
      (∏ e ∈ F, p e) * ∑ O ∈ D.powerset, oddsWeight (fun e ↦ p e / (1 - p e)) O := by
  set a : E → ℝ := fun e ↦ p e / (1 - p e) with ha
  have ha0 : ∀ e, 0 ≤ a e := fun e ↦ div_nonneg (hp e) (by linarith [hp1 e])
  have hone : ∀ e, a e = p e * (1 + a e) := fun e ↦ by
    have : 1 - p e ≠ 0 := by linarith [hp1 e]
    simp only [ha]
    field_simp
    ring
  by_cases hFD : F ⊆ D
  · have h1 : ∑ O ∈ D.powerset with F ⊆ O, oddsWeight a O =
        ∑ O ∈ (D \ F).powerset, oddsWeight a F * oddsWeight a O := by
      refine sum_bij' (fun O _ ↦ O \ F) (fun O _ ↦ F ∪ O) ?_ ?_ ?_ ?_ ?_
      · intro O hO
        exact mem_powerset.2 (sdiff_subset_sdiff (mem_powerset.1 (mem_filter.1 hO).1) subset_rfl)
      · intro O hO
        exact mem_filter.2 ⟨mem_powerset.2 (union_subset hFD
          ((mem_powerset.1 hO).trans sdiff_subset)), subset_union_left⟩
      · intro O hO
        exact union_sdiff_of_subset (mem_filter.1 hO).2
      · intro O hO
        have h2 : Disjoint F O := disjoint_left.2 fun e h3 h4 ↦
          (Finset.mem_sdiff.1 (mem_powerset.1 hO h4)).2 h3
        exact union_sdiff_cancel_left h2
      · intro O hO
        simp only [oddsWeight]
        rw [mul_comm]
        exact (prod_sdiff (mem_filter.1 hO).2).symm
    rw [h1, ← mul_sum, sum_oddsWeight, sum_oddsWeight, ← prod_sdiff hFD, oddsWeight,
      prod_congr rfl fun e _ ↦ hone e, prod_mul_distrib]
    exact le_of_eq (by ring)
  · rw [sum_eq_zero fun O hO ↦ absurd ((mem_filter.1 hO).2.trans
      (mem_powerset.1 (mem_filter.1 hO).1)) hFD]
    exact mul_nonneg (prod_nonneg fun e _ ↦ hp e) (sum_nonneg fun O _ ↦ oddsWeight_nonneg ha0 O)

end LGT.Clusters

end

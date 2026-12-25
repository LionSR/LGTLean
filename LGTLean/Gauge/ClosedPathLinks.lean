/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PathNodup
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The links of a closed path at a vertex

A path from `x` to `y` that uses no link twice has, at a vertex `v`, a number of links with the
parity of `[v = x] + [v = y]`, if no link is a loop. So a closed path that has a link at `v` has at
least two of them (`LGT.Lattice.Path.two_le_card_filter_ends`), and the number of plaquettes at a
vertex is at most half the sum over the links at the vertex of the numbers of their plaquettes
(`LGT.two_mul_card_filter_closed_le`).
-/

open Finset

namespace LGT

variable {V E : Type*} [DecidableEq V] {Λ : Lattice V E}

/-- The number of the steps of a path along links at `v`, modulo two. -/
theorem Lattice.Path.countP_ends (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (v : V) :
    ∀ {x y : V} (p : Λ.Path x y),
      ((p.linkList.countP fun e ↦ decide (Λ.src e = v ∨ Λ.dst e = v) : ℕ) : ZMod 2) =
        (if x = v then 1 else 0) + if y = v then 1 else 0
  | _, _, .nil x => by
    rw [linkList_nil, List.countP_nil, Nat.cast_zero, CharTwo.add_self_eq_zero]
  | _, _, .forward (w := w) e p => by
    rw [linkList_forward, List.countP_cons, Nat.cast_add, p.countP_ends hloop v]
    have h := hloop e
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    by_cases h1 : Λ.src e = v
    · have h3 : Λ.dst e ≠ v := fun h3 ↦ h (h1.trans h3.symm)
      simp [h1, h3, add_comm]
    · by_cases h3 : Λ.dst e = v
      · simp only [h1, h3, or_true, decide_true, ite_true, ite_false, Nat.cast_one]
        linear_combination h2
      · simp [h1, h3]
  | _, _, .backward (w := w) e p => by
    rw [linkList_backward, List.countP_cons, Nat.cast_add, p.countP_ends hloop v]
    have h := hloop e
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    by_cases h1 : Λ.src e = v
    · have h3 : Λ.dst e ≠ v := fun h3 ↦ h (h1.trans h3.symm)
      simp only [h1, h3, true_or, decide_true, ite_true, ite_false, Nat.cast_one]
      linear_combination h2
    · by_cases h3 : Λ.dst e = v
      · simp [h1, h3, add_comm]
      · simp [h1, h3]

variable [DecidableEq E]

/-- **A closed path that uses no link twice and has a link at `v` has at least two links
at `v`.** -/
theorem Lattice.Path.two_le_card_filter_ends (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {x : V}
    (p : Λ.Path x x) (hp : p.linkList.Nodup) {v : V} {e : E} (he : e ∈ p.links)
    (hev : Λ.src e = v ∨ Λ.dst e = v) :
    2 ≤ (p.links.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card := by
  have h1 : (p.links.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card =
      p.linkList.countP fun e ↦ decide (Λ.src e = v ∨ Λ.dst e = v) := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hp.filter _)]
    congr 1
    ext e
    simp [p.links_eq_toFinset_linkList]
  have h2 := p.countP_ends hloop v
  rw [CharTwo.add_self_eq_zero, ZMod.natCast_eq_zero_iff_even, ← h1] at h2
  have h3 : 0 < (p.links.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card :=
    card_pos.2 ⟨e, mem_filter.2 ⟨he, hev⟩⟩
  obtain ⟨k, hk⟩ := h2
  omega

/-- **The number of closed paths at a vertex**: twice the number of the closed paths of a family
that have a link at `v` is at most the number of links at `v` times the largest number of paths of
the family along a link. -/
theorem two_mul_card_filter_closed_le {P : Type*} [Fintype P] [Fintype E]
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (plaq : P → Σ x : V, Λ.Path x x)
    (hp : ∀ p, (plaq p).2.linkList.Nodup) {a c : ℕ}
    (ha : ∀ e, (univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ a) (v : V)
    (hc : (univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ c) :
    2 * (univ.filter fun p ↦ ∃ e ∈ (plaq p).2.links, Λ.src e = v ∨ Λ.dst e = v).card ≤ c * a := by
  calc _ = ∑ _p ∈ univ.filter fun p ↦ ∃ e ∈ (plaq p).2.links, Λ.src e = v ∨ Λ.dst e = v, 2 := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ univ.filter fun p ↦ ∃ e ∈ (plaq p).2.links, Λ.src e = v ∨ Λ.dst e = v,
          ((plaq p).2.links.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card :=
        sum_le_sum fun p h ↦ by
          obtain ⟨e, he, hev⟩ := (mem_filter.1 h).2
          exact (plaq p).2.two_le_card_filter_ends hloop (hp p) he hev
    _ ≤ ∑ p, ((plaq p).2.links.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card :=
        sum_le_sum_of_subset (filter_subset _ _)
    _ = ∑ e with Λ.src e = v ∨ Λ.dst e = v, (univ.filter fun p ↦ e ∈ (plaq p).2.links).card := by
        simp only [card_filter, sum_filter]
        rw [sum_comm' (t' := univ) (s' := fun e ↦ univ.filter fun p ↦ e ∈ (plaq p).2.links)
          (by simp)]
        refine sum_congr rfl fun e _ ↦ ?_
        split_ifs
        · rw [sum_filter]
        · simp
    _ ≤ ∑ e with Λ.src e = v ∨ Λ.dst e = v, a := sum_le_sum fun e _ ↦ ha e
    _ ≤ c * a := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right a hc

end LGT

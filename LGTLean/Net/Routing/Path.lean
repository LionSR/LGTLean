/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Data.Finset.Card

/-!
# Reversible rearrangement of records on a finite set of sites

Let `Ω` be a set of possible inputs and let `T` be a type of records. A record `t : T` stands for
a piece of information about the input, and is described by two data: the relation `same t x y`,
which says that the inputs `x` and `y` agree on this information, and the condition `fit t`, which
says that the memory of one site can hold it. An assignment `A : S → T` places a record at every
site of `S`.

A step changes the records at two sites `i` and `j` only, before and after the step the records at
both sites fit, and the joint information at the two sites is unchanged:

    same (A i) x y ∧ same (A j) x y ↔ same (B i) x y ∧ same (B j) x y   for all inputs x, y.

So the new pair of records can be computed from the old pair by an injective map. A step has cost
one, or zero if `i = j`. The proposition `Path fit same n A B` says that `B` can be reached from
`A` by steps of total cost at most `n`. Nothing is said here about the encoding of the records;
`ManyBody.Routing.Path.compile` turns such a sequence into a circuit of two-site unitary gates.

## Main definitions

* `ManyBody.Routing.Path`: the assignments reachable at cost `n`.

## Main results

* `ManyBody.Routing.Path.symm`: every sequence can be reversed at the same cost.
* `ManyBody.Routing.Path.local`, `ManyBody.Routing.Path.change`, `ManyBody.Routing.Path.refine`: a
  step at one site, at two sites, and the computation of a more detailed record at one site from
  the records at two sites.
-/

open Finset

noncomputable section

namespace ManyBody.Routing

variable {S T Ω : Type*} {A B C : S → T} {i j : S} {n m : ℕ}
  {fit : T → Prop} {same : T → Ω → Ω → Prop}

/-- The assignment of records `B` is obtained from `A` by a sequence of reversible steps of total
cost at most `n`. Each step changes the records at two sites without changing their joint
information; it costs one, or zero if the two sites coincide. -/
inductive Path (fit : T → Prop) (same : T → Ω → Ω → Prop) :
    ℕ → (S → T) → (S → T) → Prop
  /-- The empty sequence has cost zero. -/
  | refl {A : S → T} : Path fit same 0 A A
  /-- Costs add under composition. -/
  | trans {n m : ℕ} {A B C : S → T} :
      Path fit same n A B → Path fit same m B C → Path fit same (n + m) A C
  /-- The cost may be overestimated. -/
  | mono {n m : ℕ} {A B : S → T} : Path fit same n A B → n ≤ m → Path fit same m A B
  /-- A step at the sites `i` and `j`. All four records involved fit into the memory of a site,
  the records at the other sites are unchanged, and two inputs agree on both new records exactly
  when they agree on both old ones. The cost is at least one unless `i = j`. -/
  | step {i j : S} {n : ℕ} {A B : S → T} (hc : i = j ∨ 1 ≤ n)
      (ha : fit (A i) ∧ fit (A j)) (hb : fit (B i) ∧ fit (B j))
      (hfix : ∀ k, k ≠ i → k ≠ j → A k = B k)
      (h : ∀ x y, (same (A i) x y ∧ same (A j) x y) ↔
        (same (B i) x y ∧ same (B j) x y)) : Path fit same n A B

/-- A sequence of steps from `A` to `B` can be reversed at the same cost. -/
theorem Path.symm (h : Path fit same n A B) : Path fit same n B A := by
  induction h with
  | refl => exact .refl
  | trans _ _ ih ih' => rw [Nat.add_comm]; exact ih'.trans ih
  | mono _ hn ih => exact ih.mono hn
  | step hc ha hb he h =>
    exact .step hc hb ha (fun k h h' ↦ (he k h h').symm) fun x y ↦ (h x y).symm

/-- Replacing the record at one site by another one with the same information costs nothing, if
both records fit. -/
theorem Path.local (i : S) (ha : fit (A i)) (hb : fit (B i))
    (he : ∀ k, k ≠ i → A k = B k) (h : ∀ x y, same (A i) x y ↔ same (B i) x y) :
    Path fit same 0 A B :=
  .step (i := i) (j := i) (Or.inl rfl) ⟨ha, ha⟩ ⟨hb, hb⟩ (fun k h _ ↦ he k h)
    fun x y ↦ by simp only [h]

/-- Changing the records at the sites `i` and `j` costs at most one, if all four records fit and
the joint information at the two sites is unchanged. -/
theorem Path.change (i j : S) (ha : fit (A i) ∧ fit (A j)) (hb : fit (B i) ∧ fit (B j))
    (he : ∀ k, k ≠ i → k ≠ j → A k = B k)
    (h : ∀ x y, (same (A i) x y ∧ same (A j) x y) ↔ (same (B i) x y ∧ same (B j) x y)) :
    Path fit same 1 A B :=
  .step (Or.inr le_rfl) ha hb he h

/-- The record at the site `i` can be replaced at cost one by a record `B i` that determines it
and is determined by the old records at `i` and `j` together. The record at `j` is not changed,
and `i = j` is allowed. -/
theorem Path.refine (i j : S) (ha : fit (A i) ∧ fit (A j)) (hb : fit (B i))
    (he : ∀ k, k ≠ i → A k = B k)
    (hs : ∀ x y, same (B i) x y → same (A i) x y)
    (h : ∀ x y, same (A i) x y → same (A j) x y → same (B i) x y) :
    Path fit same 1 A B := by
  by_cases hij : j = i
  · subst j
    exact (Path.local i ha.1 hb he (fun x y ↦ ⟨fun he ↦ h x y he he, hs x y⟩)).mono
      (Nat.zero_le _)
  have hj := he j hij
  refine .change i j ha ⟨hb, hj ▸ ha.2⟩ (fun k hk _ ↦ he k hk) (fun x y ↦ ?_)
  rw [← hj]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h x y h1 h2, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hs x y h1, h2⟩⟩

end ManyBody.Routing

end

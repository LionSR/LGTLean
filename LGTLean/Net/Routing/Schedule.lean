/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Path
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-!
# Running a finite family of reversible steps in order of priority

Let `Path fit same n A B` say that the assignment `A : S → T` of records to sites can be changed
into `B` by reversible steps of total cost at most `n`, where a step acts on two sites, preserves
their joint information, and costs one (zero if the two sites coincide).

Let `D` be a finite set of tasks with a priority `score : I → ℕ`; lower scores run first. Let
`f U` be the assignment of records after the tasks in `U` have been done. A set `U ⊆ D` can occur
during a run if it contains, with a task, all tasks of `D` of strictly smaller score; this is
`Earlier D score U`. Suppose that each task `i ∈ D` can be done at cost one starting from `f U`,
for every such `U` that does not contain `i` and contains all tasks of smaller score than `i`.
Then all tasks can be done at cost `|D|`. Tasks of equal score run in any order.

If each task can be done after any set of other tasks, no score is needed. Finally, replacing the
record at every site by one with the same information costs nothing, for finitely many sites.

## Main definitions

* `ManyBody.Routing.Earlier`: the sets of tasks that can occur during a run.

## Main results

* `ManyBody.Routing.Path.ordered`, `ManyBody.Routing.Path.batch`: families of steps with and
  without a priority.
* `ManyBody.Routing.Path.free`: a change of representation at every site.
-/

open Finset

noncomputable section

namespace ManyBody.Routing

variable {S T Ω I : Type*} {A B C : S → T} {i j : S} {n m : ℕ}
  {fit : T → Prop} {same : T → Ω → Ω → Prop}

/-- The subset `U` of `D` contains, together with each of its elements, all elements of `D` of
strictly smaller score. These are the sets of completed tasks during a run in order of increasing
score. -/
def Earlier (D : Finset I) (score : I → ℕ) (U : Finset I) : Prop :=
  U ⊆ D ∧ ∀ i ∈ U, ∀ j ∈ D, score j < score i → j ∈ U

variable [DecidableEq I] {D U : Finset I} {score : I → ℕ} {s : I}

/-- If all tasks of smaller score than `s` are in `U`, then `s` may be done next. -/
theorem Earlier.insert (h : Earlier D score U) (hs : s ∈ D)
    (h' : ∀ j ∈ D, score j < score s → j ∈ U) : Earlier D score (insert s U) := by
  refine ⟨insert_subset hs h.1, fun i hi j hj hl ↦ mem_insert_of_mem ?_⟩
  rcases mem_insert.1 hi with rfl | hi
  exacts [h' j hj hl, h.2 i hi j hj hl]

/-- Let `f U` be the assignment of records after the tasks in `U ⊆ D` have been done. Suppose that
for every `i ∈ D` the step from `f U` to `f (insert i U)` has cost one, whenever `U` does not
contain `i`, contains all tasks of smaller score than `i`, and satisfies `Earlier D score U`. Then
`f D` is reached from `f ∅` at cost `|D|`. -/
theorem Path.ordered (D : Finset I) (score : I → ℕ) (f : Finset I → S → T)
    (h : ∀ i ∈ D, ∀ U : Finset I, i ∉ U → Earlier D score U →
      (∀ j ∈ D, score j < score i → j ∈ U) →
        Path fit same 1 (f U) (f (insert i U))) :
    Path fit same D.card (f ∅) (f D) := by
  suffices ∀ U : Finset I, Earlier D score U → Path fit same U.card (f ∅) (f U) from
    this D ⟨Subset.rfl, fun _ _ _ h _ ↦ h⟩
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro hu
    rcases U.eq_empty_or_nonempty with rfl | hn
    · exact .refl
    obtain ⟨i, hi, hmax⟩ := exists_max_image U score hn
    have ht (p) (hp : p ∈ U) (j) (hj : j ∈ D) (hl : score j < score p) : j ∈ U.erase i :=
      mem_erase.2 ⟨fun he ↦ (hmax p hp).not_gt (he ▸ hl), hu.2 p hp j hj hl⟩
    have he : Earlier D score (U.erase i) :=
      ⟨(erase_subset ..).trans hu.1, fun p hp ↦ ht p (mem_of_mem_erase hp)⟩
    have hh := (ih _ (erase_ssubset hi) he).trans
      (h i (hu.1 hi) _ (notMem_erase i U) he (ht i hi))
    rwa [insert_erase hi, card_erase_add_one hi] at hh

/-- If every task `i ∈ D` can be done at cost one after any set `U ⊆ D` of other tasks, then all
tasks in `D` can be done at total cost `|D|`. -/
theorem Path.batch (D : Finset I) (f : Finset I → S → T)
    (h : ∀ i ∈ D, ∀ U ⊆ D, i ∉ U → Path fit same 1 (f U) (f (insert i U))) :
    Path fit same D.card (f ∅) (f D) :=
  .ordered D (fun _ ↦ 0) f (fun i hi U hu hh _ ↦ h i hi U hh.1 hu)


/-- On a finite set of sites, replacing every record by one with the same information costs
nothing, if all records involved fit into the memory of a site. -/
theorem Path.free [Finite S] (ha : ∀ i, fit (A i)) (hb : ∀ i, fit (B i))
    (hh : ∀ i x y, same (A i) x y ↔ same (B i) x y) :
    Path fit same 0 A B := by
  classical
  let := Fintype.ofFinite S
  let f := fun (U : Finset S) i ↦ if i ∈ U then B i else A i
  have h (U : Finset S) : Path fit same 0 A (f U) := by
    induction U using Finset.induction_on with
    | empty =>
      rw [show f ∅ = A by funext; simp [f]]
      exact .refl
    | insert i U hi ih =>
      suffices Path fit same 0 (f U) (f (insert i U)) from ih.trans this
      exact .local i (by simpa [f, hi] using ha i) (by simpa [f] using hb i)
        (fun j hj ↦ by simp [f, hj]) (fun x y ↦ by simpa [f, hi] using hh i x y)
  simpa [f] using h univ

end ManyBody.Routing

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Path

/-!
# Running a rearrangement of records inside a larger set of sites

Let `Path fit same n A B` say that the assignment `A : S → T` of records to sites can be changed
into `B` by reversible steps of total cost at most `n`, where a step acts on two sites, preserves
their joint information and the condition `fit` that a record is small enough for one site, and
costs one (zero if the two sites coincide).

Let `p : S → I` be a map to another set of sites, and let `f` extend assignments on `S` to
assignments on `I`, so that `f A (p i) = A i` and `f A e` does not depend on `A` at the sites `e`
outside the range of `p`. Then a sequence from `A` to `B` gives one from `f A` to `f B` of the
same cost: the steps are performed at the images of the sites, and all other records stay fixed.

## Main results

* `ManyBody.Routing.Path.place`: the statement above.
-/

open Finset

noncomputable section

namespace ManyBody.Routing

variable {S T Ω I : Type*} {A B C : S → T} {i j : S} {n m : ℕ}
  {fit : T → Prop} {same : T → Ω → Ω → Prop}

/-- Let `f` extend assignments of records from `S` to `I` along `p : S → I`, with values outside
the range of `p` independent of the assignment. Then a sequence of reversible steps from `A` to
`B` gives a sequence of the same cost from `f A` to `f B`. -/
theorem Path.place (h : Path fit same n A B) (p : S → I)
    (f : (S → T) → I → T) (hp : ∀ A i, f A (p i) = A i)
    (hf : ∀ A B e, (∀ i, p i ≠ e) → f A e = f B e) :
    Path fit same n (f A) (f B) := by
  induction h with
  | refl => exact .refl
  | trans _ _ ih ih' => exact ih.trans ih'
  | mono _ hn ih => exact ih.mono hn
  | @step i j n A B hc ha hb he h =>
    refine .step (i := p i) (j := p j) (hc.imp_left (congrArg p))
      (by simpa only [hp] using ha) (by simpa only [hp] using hb) ?_
      (fun x y ↦ by simpa only [hp] using h x y)
    intro e hi hj
    by_cases hh : ∃ k, p k = e
    · obtain ⟨k, rfl⟩ := hh
      rw [hp, hp]
      exact he k (fun h ↦ hi (congrArg p h)) (fun h ↦ hj (congrArg p h))
    exact hf A B e (not_exists.1 hh)

end ManyBody.Routing

end

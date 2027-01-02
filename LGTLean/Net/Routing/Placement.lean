/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Path

/-!
# Embedding a reversible program into a larger set of registers

Site inclusion preserves the charge for a pair update. All other
positions retain their data throughout the program.

This finite-register construction belongs with the unitary circuit model in QICLean.
-/

open Finset

noncomputable section

namespace ManyBody.Routing

variable {S T Ω I : Type*} {A B C : S → T} {i j : S} {n m : ℕ}
  {fit : T → Prop} {same : T → Ω → Ω → Prop}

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

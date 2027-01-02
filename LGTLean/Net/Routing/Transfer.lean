/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Step

/-!
# Changing the register representation at no interaction cost

Independent changes of local coordinates require no charged gates.
The representation of an output may thus be chosen independently of
the compact packing used in intermediate steps.

This finite-register construction belongs with the unitary circuit model in QICLean.
-/

open Finset Matrix QuantumCircuit ManyBody.Reversible

noncomputable section

namespace ManyBody.Routing

variable {S R Ω : Type} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
  {X Y Z : Ω → S → R} {i j : S} {k m : ℕ}

theorem Moves.onsite (h : ∀ i x y, X x i = X y i ↔ Y x i = Y y i) :
    Moves 0 X Y := by
  let f := fun (U : Finset S) (x : Ω) (i : S) ↦ if i ∈ U then Y x i else X x i
  have H (U : Finset S) : Moves 0 X (f U) := by
    induction U using Finset.induction_on with
    | empty => simpa [f] using (Moves.refl (X := X))
    | insert i U hi ih =>
      suffices Moves 0 (f U) (f (insert i U)) from ih.trans this
      refine Moves.step i i (Or.inl rfl) (fun x s hs _ ↦ ?_) (fun x y ↦ ?_)
      · simp [f, hs]
      simpa [f, hi] using h i x y
  simpa [f] using H univ

/-- Realize the same reversible program between any two faithful
endpoint encodings. -/
theorem Path.endpoints {T : Type*} {fit : T → Prop} {same : T → Ω → Ω → Prop}
    {A B : S → T} (h : Path fit same k A B) (code : T → Ω → R)
    (hc : ∀ t, fit t → ∀ x y, code t x = code t y ↔ same t x y)
    (ha : ∀ i, fit (A i)) (hb : ∀ i, fit (B i))
    (hx : ∀ i x y, X x i = X y i ↔ same (A i) x y)
    (hy : ∀ i x y, Y x i = Y y i ↔ same (B i) x y) :
    Moves k X Y := by
  have h1 : Moves 0 X (fun x i ↦ code (A i) x) :=
    .onsite fun i x y ↦ (hx i x y).trans (hc _ (ha i) x y).symm
  have h2 : Moves 0 (fun x i ↦ code (B i) x) Y :=
    .onsite fun i x y ↦ (hc _ (hb i) x y).trans (hy i x y).symm
  exact ((h1.trans (h.compile code hc)).trans h2).mono (by simp)

end ManyBody.Routing

end

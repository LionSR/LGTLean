/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Step

/-!
# Changing the encoding at the two ends of a circuit

Let `S` be a finite set of sites with registers of basis `R`, and let `X, Y : Ω → S → R` be the
contents of the registers as functions of an input in `Ω`. `Moves n X Y` says that a product of at
most `n` two-site unitary gates, with free single-site unitaries, maps the basis state `X x` to
`Y x` for all inputs.

If at every site the contents of `X` and of `Y` distinguish the same pairs of inputs, then `X` is
mapped to `Y` by single-site permutations, so `Moves 0 X Y`.

Let `Path fit same k A B` be a sequence of reversible steps of cost `k` between assignments of
abstract records, where `same t x y` says that the inputs `x` and `y` agree on the record `t`. If a
faithful encoding of all records that fit into a register exists, and the records of `A` and `B`
fit, then `Moves k X Y` holds for any `X` and `Y` whose contents at each site carry the same
information as the records of `A` and of `B`. So the encodings at the ends may differ from the
encoding used in between.

## Main results

* `ManyBody.Routing.Moves.onsite`: a change of encoding at every site.
* `ManyBody.Routing.Path.endpoints`: circuits with prescribed encodings at both ends.
-/

open Finset Matrix QuantumCircuit ManyBody.Reversible

noncomputable section

namespace ManyBody.Routing

variable {S R Ω : Type} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
  {X Y Z : Ω → S → R} {i j : S} {k m : ℕ}

/-- If the contents of each register in `X` and in `Y` distinguish the same pairs of inputs, then
`X` is mapped to `Y` without two-site gates. -/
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

/-- Let the records of `A` be changed into those of `B` by reversible steps of cost `k`, and let
`code` encode every record that fits faithfully in one register. Let all records of `A` and `B` fit.
If the contents of `X` at each site carry the same information as the record of `A` there, and those
of `Y` the same as the record of `B`, then at most `k` two-site gates map `X` to `Y`. -/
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

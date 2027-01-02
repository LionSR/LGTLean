/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Path
import LGTLean.Net.Routing.Extend
import LGTLean.Net.ReversibleUpdate

/-!
# From rearrangements of records to two-site unitary gates

Let `S` be a finite set of sites, each with a register whose basis is the finite set `R`, and let
the input range over a set `Ω`. A family of basis states is given by a map `X : Ω → S → R`, the
contents of all registers for each input. The proposition `Moves n X Y` says that a product of at
most `n` unitary gates on pairs of sites, with free unitaries at single sites, permutes the basis
states without phases and maps `X x` to `Y x` for every input `x`. The circuit does not depend on
the input, so it acts in the same way on superpositions.

If `X` and `Y` differ only at two sites `i` and `j`, and two inputs give the same contents of
these two registers in `X` exactly when they do in `Y`, then `Moves 1 X Y`, and `Moves 0 X Y` if
`i = j`: the partial map on the pair of registers is injective and extends to a permutation.

The main result concerns sequences of reversible steps on abstract records, `Path fit same n A B`,
where a step changes the records at two sites without changing their joint information and costs
one. Let `code t x : R` encode the record `t` for the input `x`, so that for the records that fit
into a register `code t x = code t y` exactly when the inputs `x` and `y` agree on `t`. Then
`Path fit same n A B` gives `Moves n` from the encoding of `A` to the encoding of `B`.

## Main definitions

* `ManyBody.Routing.pairs`: the circuit geometry with all pairs of sites as cells.
* `ManyBody.Routing.Moves`: a basis permutation by at most `n` two-site gates.

## Main results

* `ManyBody.Routing.Moves.step`: one gate.
* `ManyBody.Routing.Path.compile`: a sequence of steps as a circuit.
-/

open Finset Matrix QuantumCircuit ManyBody.Reversible

noncomputable section

namespace ManyBody.Routing

variable {S R Ω : Type} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
  {X Y Z : Ω → S → R} {i j : S} {k m : ℕ}

/-- The circuit geometry in which every pair of sites is a cell. A gate on two distinct sites
costs one, and a gate on a single site, given as the pair `(i, i)`, costs nothing. -/
abbrev pairs (S : Type) [DecidableEq S] : QuantumCircuit.Geometry S where
  Cell := S × S
  cell z := {z.1, z.2}
  cost z := if z.1 = z.2 then 0 else 1

/-- A product `U` of unitary gates, at most `n` of them on pairs of distinct sites, permutes the
basis states without phases and maps the basis state `X x` to the basis state `Y x` for every
input `x`. -/
def Moves (n : ℕ) (X Y : Ω → S → R) :=
  ∃ (U : Matrix (S → R) (S → R) ℂ) (F : (S → R) → S → R),
    IsGateProduct (X := fun _ ↦ R) (pairs S) n U ∧ Implements U F ∧ ∀ x, F (X x) = Y x

/-- The identity has cost zero. -/
theorem Moves.refl : Moves 0 X X :=
  ⟨1, id, IsGateProduct.one .., implements_one, fun _ ↦ rfl⟩

/-- The costs of two successive rearrangements add. -/
theorem Moves.trans (h : Moves k X Y) (h' : Moves m Y Z) : Moves (k + m) X Z := by
  obtain ⟨U, f, hu, hf, h⟩ := h
  obtain ⟨V, g, hv, hg, h'⟩ := h'
  exact ⟨V * U, g ∘ f, (hv.mul hu).mono (Nat.add_comm ..).le, hg.mul hf,
    fun x ↦ by rw [Function.comp_apply, h, h']⟩

/-- The number of gates may be overestimated. -/
theorem Moves.mono (h : Moves k X Y) (hm : k ≤ m) : Moves m X Y := by
  obtain ⟨U, f, hu, hf, h⟩ := h
  exact ⟨U, f, hu.mono hm, hf, h⟩

/-- Let `X` and `Y` differ only at the sites `i` and `j`, and suppose that two inputs give equal
contents of both registers in `X` exactly when they do in `Y`. Then a single gate on `{i, j}` maps
`X` to `Y`. It costs nothing if `i = j`. -/
theorem Moves.step (i j : S) (hc : i = j ∨ 1 ≤ k)
    (he : ∀ x s, s ≠ i → s ≠ j → X x s = Y x s)
    (h : ∀ x y, (X x i = X y i ∧ X x j = X y j) ↔ (Y x i = Y y i ∧ Y x j = Y y j)) :
    Moves k X Y := by
  have hh (x y) : (∀ s ∈ ({i, j} : Finset S), X x s = X y s) ↔
      ∀ s ∈ ({i, j} : Finset S), Y x s = Y y s := by simpa using h x y
  obtain ⟨e, hf, hfix, hloc⟩ := local_perm {i, j} hh (fun x s hs ↦ he x s
    (fun h ↦ hs (by simp [h])) (fun h ↦ hs (by simp [h])))
  have ht := perm_supported (X := fun _ ↦ R) e {i, j} hfix hloc
  have hu := Unitary.star_mem
    (show e.permMatrix ℂ ∈ unitary (Matrix (S → R) (S → R) ℂ)
      from e.permMatrix_mem_unitaryGroup)
  refine ⟨(e.permMatrix ℂ)ᴴ, e, ?_, fun f ↦ ?_, hf⟩
  · apply (IsGateProduct.of_mem_supportedOperators (Γ := pairs S) (b := (i, j))
      (X := fun _ ↦ R) hu (star_mem ht)).mono
    change (if i = j then 0 else 1) ≤ _
    split
    · exact Nat.zero_le _
    rename_i hne
    exact hc.resolve_left hne
  rw [conjTranspose_conjTranspose]
  exact permMatrix_mulVec e


/-- **A sequence of reversible steps is realized by two-site gates.** Let `code` encode records
faithfully: for every record `t` that fits, `code t x = code t y` exactly when the inputs `x` and
`y` agree on `t`. If the assignment `A` of records is changed into `B` at cost `k`, then a unitary
product of at most `k` two-site gates maps the encoding of `A` to the encoding of `B`,
simultaneously for all inputs. -/
theorem Path.compile {T : Type*} {fit : T → Prop} {same : T → Ω → Ω → Prop}
    {A B : S → T} (h : Path fit same k A B) (code : T → Ω → R)
    (hc : ∀ t, fit t → ∀ x y, code t x = code t y ↔ same t x y) :
    Moves k (fun x i ↦ code (A i) x) (fun x i ↦ code (B i) x) := by
  induction h with
  | refl => exact .refl
  | trans _ _ ih ih' => exact ih.trans ih'
  | mono _ hn ih => exact ih.mono hn
  | @step i j n A B hh ha hb he hp =>
    refine Moves.step i j hh (fun x s h1 h2 ↦ congrArg (fun t ↦ code t x) (he s h1 h2))
      fun x y ↦ ?_
    simp only [hc _ ha.1, hc _ ha.2, hc _ hb.1, hc _ hb.2]
    exact hp x y

end ManyBody.Routing

end

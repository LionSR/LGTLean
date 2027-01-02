/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Step
import LGTLean.Net.SpectralFlow.BlockGates

/-!
# Circuit geometries of allowed pairs of sites

Let `A` be a relation on a set `V` of sites, which need not be symmetric; `A i j` allows a gate on
the sites `i` and `j`. The condition `Pair A S` says that `S = {i, j}` for some `i`, `j` with
`A i j`, where `i = j` is possible. The circuit geometry `couplings A` has the allowed pairs as
cells, with cost one if `i ≠ j` and zero if `i = j`.

A circuit geometry `Γ` satisfies `HasBlocks Γ P` if its cells are nonempty and every nonempty set
`S` of sites with `P S` is a cell of cost at most one. This file shows `HasBlocks Γ (Pair A)` for
`couplings A` and for the geometry `pairs V` of all pairs of sites. Statements about circuits with
gates on the allowed pairs are made for every `Γ` with this property.

## Main definitions

* `ManyBody.Routing.Pair`, `ManyBody.Routing.couplings`.

## Main results

* `ManyBody.Routing.hasPairs`, `ManyBody.Routing.hasCouplings`.
-/

open Finset Matrix QuantumCircuit ManyBody.Reversible ManyBody.SpectralFlow.Regional

noncomputable section

namespace ManyBody.Routing

variable {V : Type} [DecidableEq V] {A : V → V → Prop} {i j : V}

/-- The set `S` is `{i, j}` for two sites, possibly equal, with `A i j`. -/
def Pair (A : V → V → Prop) (S : Finset V) : Prop :=
  ∃ i j, A i j ∧ S = {i, j}

/-- If `A i j`, then `{i, j}` is an allowed pair. -/
theorem pair (h : A i j) : Pair A {i, j} := ⟨_, _, h, rfl⟩

/-- In the geometry of all pairs of sites, every pair allowed by a relation `A` is a cell of cost
at most one. -/
theorem hasPairs (A : V → V → Prop) : HasBlocks (pairs V) (Pair A) := by
  refine ⟨fun z ↦ ⟨z.1, mem_insert_self ..⟩, ?_⟩
  rintro _ ⟨i, j, _, rfl⟩ _
  refine ⟨(i, j), rfl, ?_⟩
  change (if i = j then 0 else 1) ≤ 1
  split <;> decide

/-- The circuit geometry whose cells are the pairs of sites `(i, j)` with `A i j`, of cost one if
`i ≠ j` and zero if `i = j`. -/
abbrev couplings (A : V → V → Prop) : QuantumCircuit.Geometry V where
  Cell := {z : V × V // A z.1 z.2}
  cell z := {z.val.1, z.val.2}
  cost z := if z.val.1 = z.val.2 then 0 else 1

/-- In the geometry of the pairs allowed by `A`, every allowed pair is a cell of cost at most one.
-/
theorem hasCouplings (A : V → V → Prop) : HasBlocks (couplings A) (Pair A) := by
  refine ⟨fun z ↦ ⟨z.val.1, mem_insert_self ..⟩, ?_⟩
  rintro _ ⟨i, j, h, rfl⟩ _
  refine ⟨⟨(i, j), h⟩, rfl, ?_⟩
  change (if i = j then 0 else 1) ≤ 1
  split <;> decide

end ManyBody.Routing

end

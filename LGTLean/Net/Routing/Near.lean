/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Step
import LGTLean.Net.SpectralFlow.BlockGates

/-!
# Restricted two-site geometries

An ordered relation specifies which pairs can interact. The label
of each cell carries the proof of the restriction, so this works
even when a source and a target have different roles.

This finite-register construction belongs with the unitary circuit model in QICLean.
-/

open Finset Matrix QuantumCircuit ManyBody.Reversible ManyBody.SpectralFlow.Regional

noncomputable section

namespace ManyBody.Routing

variable {V : Type} [DecidableEq V] {A : V → V → Prop} {i j : V}

/-- A pair of allowed interaction partners, possibly the same site. -/
def Pair (A : V → V → Prop) (S : Finset V) : Prop :=
  ∃ i j, A i j ∧ S = {i, j}

theorem pair (h : A i j) : Pair A {i, j} := ⟨_, _, h, rfl⟩

theorem hasPairs (A : V → V → Prop) : HasBlocks (pairs V) (Pair A) := by
  refine ⟨fun z ↦ ⟨z.1, mem_insert_self ..⟩, ?_⟩
  rintro _ ⟨i, j, _, rfl⟩ _
  refine ⟨(i, j), rfl, ?_⟩
  change (if i = j then 0 else 1) ≤ 1
  split <;> decide

/-- Geometry with exactly the allowed pairs, at one unit per distinct pair. -/
abbrev couplings (A : V → V → Prop) : QuantumCircuit.Geometry V where
  Cell := {z : V × V // A z.1 z.2}
  cell z := {z.val.1, z.val.2}
  cost z := if z.val.1 = z.val.2 then 0 else 1

theorem hasCouplings (A : V → V → Prop) : HasBlocks (couplings A) (Pair A) := by
  refine ⟨fun z ↦ ⟨z.val.1, mem_insert_self ..⟩, ?_⟩
  rintro _ ⟨i, j, h, rfl⟩ _
  refine ⟨⟨(i, j), h⟩, rfl, ?_⟩
  change (if i = j then 0 else 1) ≤ 1
  split <;> decide

end ManyBody.Routing

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalNet
import QICLean.ManyBody.Dynamics.Interaction

/-!
# The net of matrix algebras of a finite system

For finitely many sites with finite basis types `X`, the operators supported on a region form
a net of local algebras in the matrix algebra of the system. The interactions on this net are
the interactions `ManyBody.Interaction X S` of QICLean, with the same terms and the same
Hamiltonian.

Every finite-dimensional lattice gauge theory of this library (a finite gauge group, or a
truncation of a compact one) is an interaction on this net, so the statements of QICLean about
gaps, ground spaces and propagation bounds apply to it through `ManyBody.Interaction.netEquiv`.

## Main definitions

* `ManyBody.matrixNet` — the net of supported operators of a finite system.
* `ManyBody.Interaction.netEquiv` — interactions of QICLean as interactions on that net.

## Implementation notes

`ManyBody.Interaction.netEquiv` relates two spellings of one object and exists only while
`ManyBody.LocalNet` lives in this library. When the net moves to QICLean,
`ManyBody.Interaction X S` becomes an abbreviation of `(matrixNet X).Interaction S` and this
equivalence is deleted.
-/

open Matrix

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The net of matrix algebras of a system of finitely many sites with finite basis types `X`:
the operators localized in `D` are the operators supported on `D`. -/
def matrixNet (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] :
    LocalNet ℂ V (Matrix (Config X) (Config X) ℂ) where
  region D := (supportedOperators X D).toSubalgebra
  mono _ _ h := supportedOperators_mono h
  commute_of_disjoint _ _ h _ ha _ hb := commute_of_mem_supportedOperators_of_disjoint ha hb h

variable {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

@[simp]
theorem mem_matrixNet_region {D : Finset V} {A : Matrix (Config X) (Config X) ℂ} :
    A ∈ (matrixNet X).region D ↔ A ∈ supportedOperators X D :=
  Iff.rfl

namespace Interaction

variable {ι : Type*} {S : ι → Finset V}

/-- An interaction of QICLean as an interaction on the net of matrix algebras, with the same
terms. -/
def netEquiv : Interaction X S ≃ (matrixNet X).Interaction S where
  toFun Φ := ⟨Φ.term, Φ.mem⟩
  invFun Φ := ⟨Φ.term, Φ.mem⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem netEquiv_term (Φ : Interaction X S) (i : ι) : (netEquiv Φ).term i = Φ.term i :=
  rfl

@[simp]
theorem hamiltonian_netEquiv [Fintype ι] (Φ : Interaction X S) :
    (netEquiv Φ).hamiltonian = Φ.hamiltonian :=
  rfl

end Interaction

/-- A unitary matrix preserves the norm of a vector. -/
theorem norm_toEuclideanLin_of_unitary {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ unitary (Matrix n n ℂ)) (x : EuclideanSpace ℂ n) : ‖toEuclideanLin U x‖ = ‖x‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary
    (Unitary.map_mem (toEuclideanCLM (n := n) (𝕜 := ℂ)) hU) x

end ManyBody

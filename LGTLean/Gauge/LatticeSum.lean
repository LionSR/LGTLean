/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.LatticeIso

/-!
# Two lattices on the same vertices

Two lattices `Λ` and `Λ'` on the same vertices `V` give the lattice `Λ.sum Λ'` with the vertices
`V` and the links of both, `E ⊕ E'`, each with its own source and target. A gauge transformation
at the vertices acts on the links of both.

The case `Λ.sum Λ.reverse` describes the operators of a lattice gauge theory: an operator
`O = Σ O(g, g') |g⟩⟨g'|` on the group-element states of the links is a function of the
configurations `g` of the ket and `g'` of the bra, and the conjugation by a gauge transformation
acts on the bra by the inverse, that is, on the reversed links
(`LGTLean/Realization/GroupElementOperatorSpinNetwork.lean`).

## Main definitions

* `LGT.Lattice.sum` — the lattice with the links of two lattices on the same vertices.
-/

namespace LGT

namespace Lattice

variable {V E E' : Type*}

/-- **The lattice with the links of two lattices on the same vertices**: the links are
`E ⊕ E'`, a link of `Λ` with its source and target in `Λ` and a link of `Λ'` with those in
`Λ'`. -/
def sum (Λ : Lattice V E) (Λ' : Lattice V E') : Lattice V (E ⊕ E') :=
  ⟨Sum.elim Λ.src Λ'.src, Sum.elim Λ.dst Λ'.dst⟩

/-- The sources of the links of `Λ.sum Λ'` are those in `Λ` and in `Λ'`. -/
@[simp]
theorem sum_src (Λ : Lattice V E) (Λ' : Lattice V E') : (Λ.sum Λ').src = Sum.elim Λ.src Λ'.src :=
  rfl

/-- The targets of the links of `Λ.sum Λ'` are those in `Λ` and in `Λ'`. -/
@[simp]
theorem sum_dst (Λ : Lattice V E) (Λ' : Lattice V E') : (Λ.sum Λ').dst = Sum.elim Λ.dst Λ'.dst :=
  rfl

end Lattice

end LGT

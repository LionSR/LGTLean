/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.KrausSplit
import QICLean.ManyBody.Sites.CutMatrix

/-!
# Product vectors have cut rank at most one

For a region `D` the cut rank of a vector `u` is the rank of the matrix `u(x_D, x_D')`, with rows
the configurations of `D` and columns those of the complement. If `u` is a product
`f(x_D) g(x_D')` (`QuantumCircuit.Cut.Factors`), the matrix has rank at most one; the rank is zero
for `u = 0`.

## Main results

* `QuantumCircuit.Cut.Factors.rank`.
-/

open Matrix Finset ManyBody

noncomputable section

namespace QuantumCircuit.Cut

variable {V : Type} [Finite V] [DecidableEq V] {D : Finset V} {X : V → Type}
  [∀ v, Finite (X v)] {u : Config X → ℂ}

/-- A vector that factors across `D` has cut rank at most one across `D`. -/
theorem Factors.rank (hu : Factors X D u) : cutRank D u ≤ 1 := by
  obtain ⟨f, g, h⟩ := hu
  have he : cutMatrix D u = vecMulVec f g := by
    ext a b
    change u ((cutEquiv X D).symm (a, b)) = f a * g b
    rw [h, Equiv.apply_symm_apply]
  rw [cutRank, he]
  exact rank_vecMulVec_le _ _

end QuantumCircuit.Cut

end

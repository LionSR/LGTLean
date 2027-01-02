/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.KrausSplit
import QICLean.ManyBody.Sites.CutMatrix

/-!
# Bipartite tensor products have cut rank at most one

This belongs with the circuit model in QICLean.
-/

open Matrix Finset ManyBody

noncomputable section

namespace QuantumCircuit.Cut

variable {V : Type} [Finite V] [DecidableEq V] {D : Finset V} {X : V → Type}
  [∀ v, Finite (X v)] {u : Config X → ℂ}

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

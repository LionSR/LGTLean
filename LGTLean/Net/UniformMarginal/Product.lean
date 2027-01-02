/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.UniformMarginal.Rank
import QICLean.ManyBody.Sites.Product.ProductVector

/-!
# Cost of product input for a maximally mixed cut

The finite tensor product arguments belong in QICLean.
-/

open Matrix Finset
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {D : Finset V} {u v : Config X → ℂ}

local notation "𝓚" => EuclideanSpace ℂ (Config X)

open QuantumCircuit

omit [∀ v, DecidableEq (X v)] [∀ v, Fintype (X v)] in
variable [∀ v, Finite (X v)] in
theorem cutRank_productVector (f : ∀ v, X v → ℂ) :
    cutRank D (productVector f) ≤ 1 := by
  have h :
      cutMatrix D (productVector f) =
        vecMulVec (productVector (fun i : D ↦ f i)) (productVector (fun i : {v // v ∉ D} ↦ f i)) :=
    Matrix.ext (productVector_cutEquiv_symm f D)
  rw [cutRank, h]
  exact rank_vecMulVec_le _ _

end ManyBody

end

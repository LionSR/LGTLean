/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.UniformMarginal.Rank
import QICLean.ManyBody.Sites.Product.ProductVector

/-!
# Product vectors have cut rank at most one

Let `V` be a finite set of sites with product basis `Config X`, and let `D` be a set of sites. A
vector on the configurations is a matrix with rows labelled by the configurations of `D` and
columns by those of the other sites; its rank is the cut rank `cutRank D ψ`, the Schmidt rank of
`ψ` across the cut. For a product vector `ψ x = ∏ v, f v (x v)` this matrix is the product of a
column and a row, so its rank is at most one. The rank is zero if the product vector vanishes.

## Main results

* `ManyBody.cutRank_productVector`.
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
/-- The Schmidt rank of a product vector across the cut between `D` and the other sites is at most
one. The factors need not be normalized and may vanish. -/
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

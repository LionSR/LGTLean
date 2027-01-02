/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PottsMeans

/-!
# Random clusters depend only on the number of colours

In the random cluster representation of a Potts model whose colours form a finite abelian group `G`,
a set `O` of open edges has a weight that contains the factor `|G|` to the number of clusters
(`LGT.HomogeneousClusters.clusterWeight G S a B`, where `S e` are the vertices of the edge `e`,
`a e` its odds and `B` a set of vertices that are connected from outside). The definition is by sums
over `G`. This file shows that the weight is the same for two groups with the same number of
elements, and therefore so is the exponential decay of the radius of a cluster on the space-time
torus (`LGT.SpaceTime.HasDecay`).

## Main results

* `LGT.HomogeneousClusters.clusterWeight_congr`: equality of the weights.
* `LGT.SpaceTime.HasDecay.congr_card`: transfer of the exponential decay.
-/

open Finset LGT.RandomCluster

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT.HomogeneousClusters

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  {G G' : Type*} [CommGroup G] [Finite G] [CommGroup G'] [Finite G'] (S : E → Finset V)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- If the finite abelian groups `G` and `G'` have the same number of elements, the weights of the
random clusters for `G` and `G'` are equal. -/
theorem clusterWeight_congr (h : Nat.card G = Nat.card G') (a : E → ℝ) (B : Finset V) :
    clusterWeight G S a B = clusterWeight G' S a B := by
  have φ : G ≃ G' := (Finite.equivFinOfCardEq h).trans (Finite.equivFinOfCardEq rfl).symm
  funext O
  rw [clusterWeight, clusterWeight, weight, weight]
  congr 2
  refine Nat.card_congr ((Equiv.arrowCongr (Equiv.refl V) φ).subtypeEquiv fun g ↦ ?_)
  rw [mem_comp, mem_comp]
  have h1 : ∀ B : Finset V, g ∈ constOn G B ↔
      Equiv.arrowCongr (Equiv.refl V) φ g ∈ constOn G' B := fun B ↦
    forall₄_congr fun u _ v _ ↦ φ.injective.eq_iff.symm
  exact and_congr (h1 B) (forall₂_congr fun e _ ↦ h1 (S e))

end LGT.HomogeneousClusters

namespace LGT.SpaceTime

/-- If `K` and `K'` have the same number of elements, exponential decay of the clusters for `K` with
the couplings `α`, `β` and the rate `c` implies the same for `K'`. -/
theorem HasDecay.congr_card {K K' : Type*} [CommGroup K] [Fintype K] [DecidableEq K] [CommGroup K']
    [Fintype K'] [DecidableEq K'] {d : ℕ} {α β c : ℝ} (h : Fintype.card K = Fintype.card K')
    (H : HasDecay K d α β c) : HasDecay K' d α β c := by
  refine Filter.Frequently.mono H fun m hm n M T _ _ hL x ↦ ?_
  have h1 := hm n M T hL x
  rw [HomogeneousClusters.radiusProb, HomogeneousClusters.clusterWeight_congr (G' := K') _ (by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h]), h] at h1
  exact h1

end LGT.SpaceTime

end

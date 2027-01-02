/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Circuit
import QICLean.ManyBody.Sites.Product.ProductVector

/-!
# A finite propagation radius implies a finite correlation range

Let `V` be a finite set of sites and `X v` the finite set of basis labels at `v`. The Hilbert space
has the orthonormal basis `Config X = ∏ v, X v`, and `supportedOperators X S` is the algebra of the
operators that act as the identity outside `S ⊆ V`. `g : Geometry V D m` is a pseudodistance
`g.dist` with natural values on the finite set `V` of sites, such that every closed ball of radius
`r` has at most `D (1 + r) ^ m` points. A matrix `U` has the causal radius `r`
(`HasCausalRadius X g r U`) if for every region `S` and every operator `A` supported in `S` the
operator `U* A U` is supported in the set of the sites at distance at most `r` from `S`.

`ClustersAt g x d η` means `|⟨x, A B x⟩ - ⟨x, A x⟩ ⟨x, B x⟩| ≤ η` for all contractions `A`, `B`
supported in regions at distance more than `d`. If `U` is unitary with causal radius `r` and `x` is
a product vector of norm one, then `U x` has no connected correlations beyond distance `2 r`:
`ClustersAt g (U x) (2 r) 0`. This also applies to unitaries that are not given as circuits with
disjoint gates in each layer.

## Main definitions

* `ManyBody.SpectralFlow.HasCausalRadius`: the propagation property.

## Main results

* `ManyBody.SpectralFlow.HasCausalRadius.clustersAt`: exact clustering.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.SpectralFlow

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {m r : ℕ} {D : ℝ}
  {g : Geometry V D m} {U : Matrix (Config X) (Config X) ℂ}

/-- For every region `S` and every `A` supported in `S`, the operator `U* A U` is supported in the
sites at distance at most `r` from `S`. -/
def HasCausalRadius (X : V → Type) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (g : Geometry V D m) (r : ℕ) (U : Matrix (Config X) (Config X) ℂ) : Prop :=
  ∀ S, ∀ A ∈ supportedOperators X S,
    star U * A * U ∈ supportedOperators X (S.biUnion fun v ↦ g.ball v r)

/-- **Finite propagation gives exact clustering.** Let the unitary `U` have the causal radius `r`,
and let `x` be a product vector with `‖x‖ = 1`. Then the connected correlations of `U x` between
regions at distance more than `2 r` vanish. -/
theorem HasCausalRadius.clustersAt (h : HasCausalRadius X g r U) (hU : U ∈ unitary _)
    {x : EuclideanSpace ℂ (Config X)} (hx : ‖x‖ = 1)
    (v : (i : V) → X i → ℂ) (hv : x.ofLp = QuantumCircuit.productVector v) :
    ClustersAt g (toEuclideanLin U x) (2 * r) 0 := by
  intro R S hs A hA B hB _ _
  have hd : Disjoint (R.biUnion fun i ↦ g.ball i r) (S.biUnion fun i ↦ g.ball i r) := by
    refine disjoint_left.2 fun i hi hj ↦ ?_
    obtain ⟨a, ha, hai⟩ := mem_biUnion.1 hi
    obtain ⟨b, hb, hbi⟩ := mem_biUnion.1 hj
    exact (hs a ha b hb).not_ge ((g.triangle a i b).trans <| by
      rw [g.symm i b, two_mul]
      exact Nat.add_le_add (g.mem_ball.1 hai) (g.mem_ball.1 hbi))
  have hn : star x.ofLp ⬝ᵥ x.ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hx]
    simp
  have he (F : Matrix (Config X) (Config X) ℂ) :
      expect (toEuclideanLin U x) F = star x.ofLp ⬝ᵥ ((star U * F * U) *ᵥ x.ofLp) := by
    rw [expect, ← inner_conjugate, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have h1 : star U * (A * B) * U = (star U * A * U) * (star U * B * U) := by
    simp only [mul_assoc, ← mul_assoc U (star U), Unitary.mul_star_self_of_mem hU, one_mul]
  have h2 := QuantumCircuit.dotProduct_prod_mul_mul v hd (h _ _ hA) (h _ _ hB)
  change star x.ofLp ⬝ᵥ x.ofLp = 1 at hn
  unfold QuantumCircuit.productVector at hv
  rw [← hv, hn, mul_one] at h2
  rw [he, he, he, h1, h2, sub_self, norm_zero]

end ManyBody.SpectralFlow

end

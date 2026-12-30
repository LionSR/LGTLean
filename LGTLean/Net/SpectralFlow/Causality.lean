/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Circuit
import QICLean.ManyBody.Sites.Product.ProductVector

/-!
# Clustering from bounded propagation

A unitary with a finite propagation radius gives a finite correlation range from
a product input. This includes gates that overlap and commute within a layer.

This belongs with the geometry and circuit tools in QICLean once their interface settles.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.SpectralFlow

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {m r : ℕ} {D : ℝ}
  {g : Geometry V D m} {U : Matrix (Config X) (Config X) ℂ}

/-- A causal bound on the Heisenberg action of `U`. -/
def HasCausalRadius (X : V → Type) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (g : Geometry V D m) (r : ℕ) (U : Matrix (Config X) (Config X) ℂ) : Prop :=
  ∀ S, ∀ A ∈ supportedOperators X S,
    star U * A * U ∈ supportedOperators X (S.biUnion fun v ↦ g.ball v r)

/-- **Propagation gives exact clustering.** No particular decomposition of the unitary
into gates is required. -/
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

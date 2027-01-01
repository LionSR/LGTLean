/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.GaugeInvariance

/-!
# Contraction of copy tensors

A vertex tensor that copies one label `x_v` to all virtual legs at the vertex,
`A_v(η, s) = Σ_x [η ≡ x] a_v(x, s)`, turns the contraction into a sum over vertex labellings:
`Σ_x Π_e B_e(x(target e), x(source e)) Π_v a_v(x_v, s_v)`. This is the form of the PEPS of
classical models and of the toric code.

## Main results

* `LGT.PEPS.network_copy` — the contraction of copy tensors.
-/

namespace LGT

namespace PEPS

open TNLean.Network.DependentBondNetwork

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (Λ : Lattice V E) {X : Type*} [Fintype X] [DecidableEq X] {P : V → Type*}

/-- The copy tensor with weights `a`: `A_v(η, s) = Σ_x [η p = x for every leg p] a_v(x, s)`. -/
def copyTensor (a : (v : V) → X → P v → ℂ) (v : V)
    (η : LocalConfig Λ.src Λ.dst (fun _ : E ↦ X) v) (s : P v) : ℂ :=
  ∑ x, if ∀ p, η p = x then a v x s else 0

/-- **The contraction of copy tensors** is a sum over labellings of the vertices. -/
theorem network_copy (a : (v : V) → X → P v → ℂ) (B : E → Matrix X X ℂ) (σ : (v : V) → P v) :
    network Λ.src Λ.dst (fun _ ↦ X) (copyTensor Λ a) B σ =
      ∑ r : V → X, (∏ e, B e (r (Λ.dst e)) (r (Λ.src e))) * ∏ v, a v (r v) (σ v) := by
  unfold network copyTensor
  simp_rw [Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp_rw [Finset.prod_ite_zero, Finset.mem_univ, true_implies, mul_ite, mul_zero]
  have key : ∀ β : EndpointConfig (fun _ : E ↦ X),
      (∀ v, ∀ p : IncidentEndpoint Λ.src Λ.dst v,
        endpointSiteEquiv Λ.src Λ.dst (fun _ ↦ X) β v p = r v) ↔
        β = fun p ↦ r (endpointVertex Λ.src Λ.dst p) := by
    intro β
    constructor
    · intro h
      funext p
      exact h _ ⟨p, rfl⟩
    · rintro rfl v p
      simp only [endpointSiteEquiv_apply]
      rw [p.property]
  simp_rw [key, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1

end PEPS

end LGT

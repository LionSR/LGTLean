/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.KatoRellich

/-!
# Unitary equivalence of two perturbations of an unbounded operator

Let `T` be an operator with a domain on a complex Hilbert space, `V` and `K` linear maps of the
domain, and `S` a bounded antihermitian operator. The predicate
`ManyBody.IsDomainConjugation T V S K` says that `e^S (T + V) e^{-S} = T + K` with equality of the
domains, that `K` is symmetric, and that both sums are self-adjoint on the domain of `T`. It is the
conclusion of the Schrieffer–Wolff transformations for relatively bounded perturbations.

The file states no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.IsDomainConjugation` — the predicate.

## Main results

* `ManyBody.IsDomainConjugation.exp_mem_unitary` — `e^S` is unitary.
* `ManyBody.IsDomainConjugation.exp_mem_domain_iff` — `e^S` maps the domain onto itself.
-/

open scoped InnerProductSpace

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **`e^S (T + V) e^{-S} = T + K` on the domain of `T`**, with a bounded antihermitian `S` and a
symmetric `K`; both sums are self-adjoint on the domain of `T`. -/
structure IsDomainConjugation (T : E →ₗ.[ℂ] E) (V : T.domain →ₗ[ℂ] E) (S : E →L[ℂ] E)
    (K : T.domain →ₗ[ℂ] E) : Prop where
  /-- `S` is antihermitian. -/
  star_eq : star S = -S
  /-- `e^S (T + V) e^{-S} = T + K`, with the domains. -/
  mem_graph_iff {x y : E} : (x, y) ∈ (addOn T V).graph ↔
    (NormedSpace.exp S x, NormedSpace.exp S y) ∈ (addOn T K).graph
  /-- `K` is symmetric. -/
  symm (x y : T.domain) : ⟪K x, y⟫_ℂ = ⟪(x : E), K y⟫_ℂ
  /-- `T + V` is self-adjoint. -/
  isSelfAdjoint_perturbed : IsSelfAdjoint (addOn T V)
  /-- `T + K` is self-adjoint. -/
  isSelfAdjoint_effective : IsSelfAdjoint (addOn T K)

namespace IsDomainConjugation

variable {T : E →ₗ.[ℂ] E} {V K : T.domain →ₗ[ℂ] E} {S : E →L[ℂ] E}
  (hS : IsDomainConjugation T V S K)
include hS

/-- `e^S` is unitary. -/
theorem exp_mem_unitary : NormedSpace.exp S ∈ unitary (E →L[ℂ] E) :=
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hS.star_eq

/-- `e^S` maps the domain of `T` onto itself. -/
theorem exp_mem_domain_iff {x : E} : NormedSpace.exp S x ∈ T.domain ↔ x ∈ T.domain := by
  constructor
  · intro hx
    have h1 := mem_graph_addOn_self K ⟨_, hx⟩
    set w := T ⟨_, hx⟩ + K ⟨_, hx⟩
    have h2 : NormedSpace.exp S (star (NormedSpace.exp S) w) = w := by
      rw [← mul_apply_eq_comp, Unitary.mul_star_self_of_mem hS.exp_mem_unitary, one_apply_eq_self]
    rw [← h2] at h1
    exact (mem_graph_addOn.mp (hS.mem_graph_iff.mpr h1)).choose
  · intro hx
    exact (mem_graph_addOn.mp (hS.mem_graph_iff.mp (mem_graph_addOn_self V ⟨x, hx⟩))).choose

end IsDomainConjugation

end ManyBody

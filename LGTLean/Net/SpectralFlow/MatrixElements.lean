/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Correctability

/-!
# Scalar compression in a prescribed basis

The operator norm form of local indistinguishability gives the same entrywise error
in every orthonormal family, without a factor for the number of levels.

This belongs with the matrix net in QICLean once its interface settles.
-/

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.SpectralFlow

variable {n ι : Type*} [Fintype n] [DecidableEq n] [DecidableEq ι]
  {W : Submodule ℂ (EuclideanSpace ℂ n)} {O : Matrix n n ℂ} {ε : ℝ}

/-- From scalar compression to matrix elements in any orthonormal family. -/
theorem ScalarCompression.entries (h : ScalarCompression W O ε)
    {v : ι → EuclideanSpace ℂ n} (ho : Orthonormal ℂ v) (hv : ∀ i, v i ∈ W) :
    ∃ z : ℂ, ∀ i j, ‖⟪v i, toEuclideanLin O (v j)⟫_ℂ - if i = j then z else 0‖ ≤ ε := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z, fun i j ↦ ?_⟩
  have h1 := hz _ (hv i) _ (hv j)
  rw [orthonormal_iff_ite.1 ho, ho.1 i, ho.1 j, mul_one, mul_one,
    mul_ite, mul_one, mul_zero] at h1
  exact h1

/-- The same conclusion in configuration coordinates. -/
theorem ScalarCompression.coordinates {ψ : ι → n → ℂ}
    (h : ScalarCompression (Submodule.span ℂ (Set.range fun i ↦ WithLp.toLp 2 (ψ i))) O ε)
    (ho : ∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0) :
    ∃ z : ℂ, ∀ i j, ‖star (ψ i) ⬝ᵥ (O *ᵥ ψ j) - if i = j then z else 0‖ ≤ ε := by
  let v i : EuclideanSpace ℂ n := WithLp.toLp 2 (ψ i)
  have h1 : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact ho i j
  obtain ⟨z, hz⟩ := h.entries h1 (fun i ↦ Submodule.subset_span (Set.mem_range_self _))
  refine ⟨z, fun i j ↦ ?_⟩
  have h2 := hz i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h2
  exact h2

end ManyBody.SpectralFlow

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Correctability

/-!
# Scalar compression in an orthonormal family

`ScalarCompression W O ε` means that there is a number `z` with `|⟨x, O y⟩ - z ⟨x, y⟩| ≤ ε ‖x‖ ‖y‖`
for all `x, y ∈ W`. If `v i` is an orthonormal family in `W`, it follows that

    |⟨v i, O (v j)⟩ - z δ_{ij}| ≤ ε    for all `i`, `j`,

with one number `z`. The error does not grow with the number of vectors. The second statement is the
same for functions `ψ i : n → ℂ` on the finite set that indexes the matrix `O`.

## Main results

* `ManyBody.SpectralFlow.ScalarCompression.entries`: orthonormal vectors.
* `ManyBody.SpectralFlow.ScalarCompression.coordinates`: orthonormal functions.
-/

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.SpectralFlow

variable {n ι : Type*} [Fintype n] [DecidableEq n] [DecidableEq ι]
  {W : Submodule ℂ (EuclideanSpace ℂ n)} {O : Matrix n n ℂ} {ε : ℝ}

/-- If `O` is scalar on `W` up to the error `ε` and the vectors `v i ∈ W` are orthonormal, there is
a number `z` with `|⟨v i, O (v j)⟩ - z δ_{ij}| ≤ ε` for all `i`, `j`. -/
theorem ScalarCompression.entries (h : ScalarCompression W O ε)
    {v : ι → EuclideanSpace ℂ n} (ho : Orthonormal ℂ v) (hv : ∀ i, v i ∈ W) :
    ∃ z : ℂ, ∀ i j, ‖⟪v i, toEuclideanLin O (v j)⟫_ℂ - if i = j then z else 0‖ ≤ ε := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z, fun i j ↦ ?_⟩
  have h1 := hz _ (hv i) _ (hv j)
  rw [orthonormal_iff_ite.1 ho, ho.1 i, ho.1 j, mul_one, mul_one,
    mul_ite, mul_one, mul_zero] at h1
  exact h1

/-- If the functions `ψ i` are orthonormal and `O` is scalar on their span up to the error `ε`,
there is a number `z` with `|star (ψ i) ⬝ᵥ (O *ᵥ ψ j) - z δ_{ij}| ≤ ε` for all `i`, `j`. -/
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

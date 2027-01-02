/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Positivity of an inner product from the eigenvectors of a symmetric map

Let `T` be a linear map on a complex inner product space and `U ≠ 0` a finite-dimensional subspace
that is invariant under `T` and on which `T` is symmetric. Let `x, y ∈ U`. If `⟨x, v⟩ ⟨v, y⟩` is a
positive real number for every eigenvector `v ∈ U` of `T` with a real eigenvalue, then `⟨x, y⟩` is a
positive real number (`ManyBody.inner_pos_of_spectral`): it is the sum of these products over an
orthonormal basis of eigenvectors.
-/

open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {U : Submodule ℂ V} [FiniteDimensional ℂ U] {T : V →ₗ[ℂ] V} {x y : V}

/-- Let `T` be symmetric on the nonzero finite-dimensional invariant subspace `U` and `x, y ∈ U`. If
`⟨x, v⟩ ⟨v, y⟩ > 0` for every nonzero `v ∈ U` with `T v = μ v`, `μ ∈ ℝ`, then `⟨x, y⟩ > 0`. Here
`z > 0` means that the complex number `z` is real and positive. -/
theorem inner_pos_of_spectral (hU : ∀ v ∈ U, T v ∈ U)
    (hs : ∀ x ∈ U, ∀ y ∈ U, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ) (hd : 0 < Module.finrank ℂ U)
    (hx : x ∈ U) (hy : y ∈ U)
    (h : ∀ (v : V), v ∈ U → v ≠ 0 → ∀ μ : ℝ, T v = (μ : ℂ) • v →
      ∃ r : ℝ, 0 < r ∧ ⟪x, v⟫_ℂ * ⟪v, y⟫_ℂ = r) :
    ∃ r : ℝ, 0 < r ∧ ⟪x, y⟫_ℂ = r := by
  have hS : (T.restrict hU).IsSymmetric := fun v w ↦ hs v v.property w w.property
  let B := hS.eigenvectorBasis rfl
  have ho : Orthonormal ℂ fun i ↦ (B i : V) := B.orthonormal.comp_linearIsometry U.subtypeₗᵢ
  have hh (k : Fin (Module.finrank ℂ U)) :
      ∃ r : ℝ, 0 < r ∧ ⟪x, (B k : V)⟫_ℂ * ⟪(B k : V), y⟫_ℂ = r := by
    exact h _ (B k).property (ho.ne_zero k) (hS.eigenvalues rfl k)
      (congrArg Subtype.val (hS.apply_eigenvectorBasis rfl k))
  choose r hr he using hh
  refine ⟨∑ k, r k, Finset.sum_pos (fun k _ ↦ hr k) ⟨⟨0, hd⟩, Finset.mem_univ _⟩, ?_⟩
  rw [Complex.ofReal_sum]
  exact (B.sum_inner_mul_inner ⟨x, hx⟩ ⟨y, hy⟩).symm.trans (Finset.sum_congr rfl fun k _ ↦ he k)

end ManyBody

end

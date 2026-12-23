/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthonormal bases of subspaces of coordinate vectors

Every subspace `W` of the coordinate space `ℂ^X` of a finite set `X` has a basis that is
orthonormal for the standard pairing `⟨u, v⟩ = Σ_x conj(u_x) v_x = star u ⬝ᵥ v`
(`Submodule.exists_basis_star_dotProduct_eq_ite`). This is Gram–Schmidt orthonormalization: the
coordinate space with this pairing is the Euclidean space `EuclideanSpace ℂ X`, in which every
subspace is a finite-dimensional inner product space with an orthonormal basis
(`stdOrthonormalBasis`), and the inner product of `EuclideanSpace ℂ X` is the coordinate pairing
(`EuclideanSpace.inner_eq_star_dotProduct`).

Spaces of tensors such as the intertwiners of a representation are written in coordinates as
subspaces of `ℂ^X`, without an `InnerProductSpace` instance; the statement here gives them
orthonormal bases without leaving that representation.

This file mentions no gauge theory and belongs in QICLean. It is stated here while its interface
is unsettled, and moves to QICLean with `ManyBody.basisInner` (`LGTLean/Net/BasisInner.lean`).

## Main results

* `Submodule.exists_basis_star_dotProduct_eq_ite` — a subspace of `ℂ^X` has a basis, indexed by
  `Fin (finrank W)`, orthonormal for `star u ⬝ᵥ v`.
* `Submodule.exists_basis_star_mul_dotProduct_eq_ite` — the same for the weighted pairing
  `star (μ * u) ⬝ᵥ (μ * v)` of nowhere-vanishing weights `μ`, as for coordinates in a rescaled
  basis.
-/

open Matrix Module

namespace Submodule

variable {X : Type*} [Fintype X]

/-- **Every subspace of `ℂ^X` has an orthonormal basis** for the coordinate pairing
`⟨u, v⟩ = Σ_x conj(u_x) v_x`, indexed by `Fin (finrank W)`: Gram–Schmidt orthonormalization in
the Euclidean space `EuclideanSpace ℂ X`. -/
theorem exists_basis_star_dotProduct_eq_ite (W : Submodule ℂ (X → ℂ)) :
    ∃ b : Basis (Fin (finrank ℂ W)) ℂ W,
      ∀ i i', star (b i : X → ℂ) ⬝ᵥ (b i' : X → ℂ) = if i = i' then 1 else 0 := by
  classical
  let e : (X → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ X := (WithLp.linearEquiv 2 ℂ (X → ℂ)).symm
  let W' : Submodule ℂ (EuclideanSpace ℂ X) := W.map (e : (X → ℂ) →ₗ[ℂ] _)
  let f : W ≃ₗ[ℂ] W' := e.submoduleMap W
  let b' := stdOrthonormalBasis ℂ W'
  have hW : finrank ℂ W' = finrank ℂ W := f.finrank_eq.symm
  refine ⟨(b'.toBasis.map f.symm).reindex (finCongr hW), fun i i' ↦ ?_⟩
  have hb : ∀ i, ((b'.toBasis.map f.symm).reindex (finCongr hW) i : X → ℂ) =
      WithLp.ofLp (b' ((finCongr hW).symm i) : EuclideanSpace ℂ X) := fun i ↦ by
    rw [Basis.reindex_apply, Basis.map_apply, OrthonormalBasis.coe_toBasis]
    rfl
  rw [hb, hb, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
    ← Submodule.coe_inner, orthonormal_iff_ite.mp b'.orthonormal]
  simp

/-- **Every subspace of `ℂ^X` has an orthonormal basis for a weighted pairing**
`⟨u, v⟩_μ = Σ_x conj(μ_x u_x) μ_x v_x`, for weights `μ_x ≠ 0`: the pairing of the coordinates in
the basis `e_x / μ_x`. Gram–Schmidt orthonormalization of the image of `W` under multiplication by
`μ` (`Submodule.exists_basis_star_dotProduct_eq_ite`), pulled back. -/
theorem exists_basis_star_mul_dotProduct_eq_ite (W : Submodule ℂ (X → ℂ)) {μ : X → ℂ}
    (hμ : ∀ x, μ x ≠ 0) :
    ∃ b : Basis (Fin (finrank ℂ W)) ℂ W,
      ∀ i i', star (μ * (b i : X → ℂ)) ⬝ᵥ (μ * (b i' : X → ℂ)) = if i = i' then 1 else 0 := by
  let m : (X → ℂ) ≃ₗ[ℂ] (X → ℂ) :=
    LinearEquiv.piCongrRight fun x ↦ LinearEquiv.smulOfNeZero ℂ ℂ (μ x) (hμ x)
  have hm : ∀ u : X → ℂ, m u = μ * u := fun _ ↦ rfl
  let f : W ≃ₗ[ℂ] W.map (m : (X → ℂ) →ₗ[ℂ] (X → ℂ)) := m.submoduleMap W
  obtain ⟨b', hb'⟩ := exists_basis_star_dotProduct_eq_ite (W.map (m : (X → ℂ) →ₗ[ℂ] (X → ℂ)))
  refine ⟨(b'.map f.symm).reindex (finCongr f.finrank_eq.symm), fun i i' ↦ ?_⟩
  have hb : ∀ i, μ * ((b'.map f.symm).reindex (finCongr f.finrank_eq.symm) i : X → ℂ) =
      (b' ((finCongr f.finrank_eq.symm).symm i) : X → ℂ) := fun i ↦ by
    rw [Basis.reindex_apply, Basis.map_apply, ← hm]
    exact congrArg Subtype.val (f.apply_symm_apply _)
  rw [hb, hb, hb']
  simp

end Submodule

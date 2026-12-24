/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Complete reducibility of unitary families by orthogonal complements

The representations of arXiv:1708.00362v2 are unitary and finite dimensional (line 463). For
unitary matrices complete reducibility needs neither a topology nor a group: if a subspace `S`
of `ℂ^ι` is invariant under a unitary matrix `U`, then `U` maps `S` onto `S`, so `S` is invariant
under `U⁻¹ = Uᴴ` as well, and the orthogonal complement `S^⊥` of `S` for the standard inner
product `⟨w, v⟩ = Σ_i \overline{w_i} v_i` is invariant under `U`.

* `Matrix.HasInvariantComplements T`: every subspace invariant under all the matrices of the
  family `T` has a complement invariant under all of them. This is the only consequence of
  complete reducibility that the decompositions of `LGTLean.States.CompleteReducibility` and
  `LGTLean.States.TensorProductIrreducibles` use; for a compact group and a continuous
  representation it is proved by the Haar average (`Matrix.hasInvariantComplements_of_continuous`).
* `Matrix.conjTranspose_mulVec_mem`: a subspace invariant under a unitary matrix is invariant
  under its conjugate transpose.
* `Matrix.hasInvariantComplements_of_unitary`: **complete reducibility of a unitary family**,
  with the orthogonal complement (`Matrix.mem_orthogonalComplement_iff`) as the complement.

This file mentions no gauge theory; it belongs in QICLean next to `ProjectiveRepresentation`,
and moves there with the next QICLean pin, together with `LGTLean.States.CompactReducibility`
and `LGTLean.States.CompleteReducibility`.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, lines 459–463 (projective unitary
representations; "all representations will be assumed to be unitary and finite dimensional"),
and the proofs of `prop:HBsturct` (lines 1940–1949), where complete reducibility (stated without
proof at lines 481–486) is used, and of `lem:WigEckClassA` (lines 2320–2336), where the
decomposition of a tensor product is used.

## Main definitions

* `Matrix.HasInvariantComplements` — invariant subspaces have invariant complements.
* `Matrix.orthogonalComplement` — the orthogonal complement `S^⊥` in `ℂ^ι`.

## Main results

* `Matrix.conjTranspose_mulVec_mem` — invariance under `U` gives invariance under `Uᴴ`.
* `Matrix.isCompl_orthogonalComplement` — `S` and `S^⊥` are complements.
* `Matrix.hasInvariantComplements_of_unitary` — complete reducibility of a unitary family.
-/

open Module

namespace Matrix

variable {κ ι : Type*} [Fintype ι]

/-- **Invariant subspaces have invariant complements**: every subspace of `ℂ^ι` invariant under
all the matrices `T k` has a complement invariant under all of them. For the matrices of a
representation this is complete reducibility. Source: arXiv:1708.00362v2, proofs of
`prop:HBsturct` (lines 1940–1949) and `lem:WigEckClassA` (lines 2320–2336). -/
def HasInvariantComplements (T : κ → Matrix ι ι ℂ) : Prop :=
  ∀ S : Submodule ℂ (ι → ℂ), (∀ k, ∀ v ∈ S, T k *ᵥ v ∈ S) →
    ∃ C : Submodule ℂ (ι → ℂ), (∀ k, ∀ v ∈ C, T k *ᵥ v ∈ C) ∧ IsCompl S C

/-- **The orthogonal complement** `S^⊥ = {v | ⟨w, v⟩ = 0 for all w ∈ S}` of a subspace of `ℂ^ι`,
for the standard inner product `⟨w, v⟩ = Σ_i \overline{w_i} v_i`. -/
noncomputable def orthogonalComplement (S : Submodule ℂ (ι → ℂ)) : Submodule ℂ (ι → ℂ) :=
  (S.comap (EuclideanSpace.equiv ι ℂ).toLinearMap)ᗮ.map (EuclideanSpace.equiv ι ℂ).toLinearMap

/-- `v ∈ S^⊥` exactly when `⟨w, v⟩ = Σ_i \overline{w_i} v_i` vanishes for every `w ∈ S`. -/
theorem mem_orthogonalComplement_iff {S : Submodule ℂ (ι → ℂ)} {v : ι → ℂ} :
    v ∈ orthogonalComplement S ↔ ∀ w ∈ S, star w ⬝ᵥ v = 0 := by
  rw [orthogonalComplement, Submodule.mem_map_equiv (e := (EuclideanSpace.equiv ι ℂ).toLinearEquiv),
    Submodule.mem_orthogonal]
  refine ⟨fun h w hw ↦ ?_, fun h u hu ↦ ?_⟩
  · have := h (WithLp.toLp 2 w) hw
    rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact h _ hu

/-- **A subspace and its orthogonal complement are complements.** -/
theorem isCompl_orthogonalComplement (S : Submodule ℂ (ι → ℂ)) :
    IsCompl S (orthogonalComplement S) := by
  have h := Submodule.isCompl_map (EuclideanSpace.equiv ι ℂ).toLinearEquiv
    (Submodule.isCompl_orthogonal
      (K := S.comap (EuclideanSpace.equiv ι ℂ).toLinearMap))
  rwa [Submodule.map_comap_eq_of_surjective (EuclideanSpace.equiv ι ℂ).surjective] at h

/-- **A subspace invariant under a unitary matrix is invariant under its conjugate transpose.**
The matrix maps `S` injectively, hence onto `S`, and `Uᴴ = U⁻¹`. -/
theorem conjTranspose_mulVec_mem [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    {S : Submodule ℂ (ι → ℂ)} (hS : ∀ v ∈ S, U *ᵥ v ∈ S) {w : ι → ℂ} (hw : w ∈ S) :
    Uᴴ *ᵥ w ∈ S := by
  have hUU : Uᴴ * U = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp hU
  let f : S →ₗ[ℂ] S := (toLin' U).restrict fun v hv ↦ hS v hv
  have hf : Function.Injective f := fun x y hxy ↦ by
    have h : U *ᵥ (x : ι → ℂ) = U *ᵥ y := congrArg Subtype.val hxy
    have h' := congrArg (Uᴴ *ᵥ ·) h
    simp only [mulVec_mulVec, hUU, one_mulVec] at h'
    exact Subtype.ext h'
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.mp hf) ⟨w, hw⟩
  have hx' : U *ᵥ (x : ι → ℂ) = w := congrArg Subtype.val hx
  rw [← hx', mulVec_mulVec, hUU, one_mulVec]
  exact x.property

/-- **Complete reducibility of a unitary family.** For any family of unitary matrices, every
subspace `S` invariant under all of them has an invariant complement, its orthogonal complement:
for `v ⊥ S` and `w ∈ S`, `⟨w, U v⟩ = ⟨Uᴴ w, v⟩ = 0` since `Uᴴ w ∈ S`. No topology and no group
structure is needed. Source: arXiv:1708.00362v2, line 463 (the representations are unitary and
finite dimensional), as used in the proofs of `prop:HBsturct` (lines 1940–1949) and
`lem:WigEckClassA` (lines 2320–2336). -/
theorem hasInvariantComplements_of_unitary [DecidableEq ι] {T : κ → Matrix ι ι ℂ}
    (hT : ∀ k, T k ∈ unitaryGroup ι ℂ) : HasInvariantComplements T := by
  intro S hS
  refine ⟨orthogonalComplement S, fun k v hv ↦ ?_, isCompl_orthogonalComplement S⟩
  rw [mem_orthogonalComplement_iff] at hv ⊢
  intro w hw
  have h := hv _ (conjTranspose_mulVec_mem (hT k) (hS k) hw)
  rwa [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec] at h

end Matrix

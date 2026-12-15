/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# A common eigenvector of commuting symmetric operators in an invariant subspace

A finite family of pairwise commuting symmetric operators on a finite-dimensional complex inner
product space has a common eigenvector, with real eigenvalues, in every nonzero subspace that each
operator of the family preserves. This is the form of simultaneous diagonalization used to split
the Hamiltonian of the loop method into commuting terms, one for each plaquette
(`LGT.LoopMethodUniform`): it gives a common eigenvector inside an eigenspace of the whole
Hamiltonian, or inside a subspace cut out by projections commuting with the family.

Mathlib states simultaneous diagonalization as
`LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute`, for the whole space; the statement here is
for an invariant subspace and returns one vector, and the proof is a direct induction on the
family. Nothing here mentions gauge theory: the file moves to QICLean once the interface is
settled, next to the joint eigenspaces of commuting operators.

## Main results

* `LGT.exists_apply_eq_smul_of_mapsTo`: a symmetric operator has an eigenvector with a real
  eigenvalue in every nonzero invariant subspace.
* `LGT.exists_forall_apply_eq_smul_of_commute`: the same for a finite commuting family, with a
  common eigenvector.
-/

namespace LGT

open Module.End

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- **A symmetric operator has an eigenvector in every nonzero invariant subspace**, with a real
eigenvalue. -/
theorem exists_apply_eq_smul_of_mapsTo {S : Module.End ℂ E} (hS : S.IsSymmetric)
    {W : Submodule ℂ E} (hW : ∀ x ∈ W, S x ∈ W) {x : E} (hx : x ∈ W) (hx0 : x ≠ 0) :
    ∃ y ∈ W, y ≠ 0 ∧ ∃ μ : ℝ, S y = (μ : ℂ) • y := by
  have hS' := hS.restrict_invariant hW
  have hn : 0 < Module.finrank ℂ W :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x, hx⟩, fun h ↦ hx0 (congrArg Subtype.val h)⟩
  set b := hS'.eigenvectorBasis rfl
  set i : Fin (Module.finrank ℂ W) := ⟨0, hn⟩
  refine ⟨b i, (b i).property, fun h ↦ ?_, hS'.eigenvalues rfl i, ?_⟩
  · have h1 := b.orthonormal.1 i
    rw [← Submodule.norm_coe, h, norm_zero] at h1
    exact zero_ne_one h1
  · exact congrArg Subtype.val (hS'.apply_eigenvectorBasis rfl i)

/-- **A common eigenvector of commuting symmetric operators in an invariant subspace.** A finite
family of pairwise commuting symmetric operators, each preserving a subspace `W ≠ 0`, has a
common eigenvector in `W`, with real eigenvalues. -/
theorem exists_forall_apply_eq_smul_of_commute {ι : Type*} [Finite ι]
    {T : ι → Module.End ℂ E} (hT : ∀ i, (T i).IsSymmetric) (hC : ∀ i j, Commute (T i) (T j))
    {W : Submodule ℂ E} (hW : ∀ i, ∀ x ∈ W, T i x ∈ W) {x : E} (hx : x ∈ W) (hx0 : x ≠ 0) :
    ∃ y ∈ W, y ≠ 0 ∧ ∃ t : ι → ℝ, ∀ i, T i y = (t i : ℂ) • y := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ y ∈ W, y ≠ 0 ∧ ∃ t : ι → ℝ, ∀ i ∈ s, T i y = (t i : ℂ) • y by
    obtain ⟨y, hy, hy0, t, ht⟩ := h Finset.univ
    exact ⟨y, hy, hy0, t, fun i ↦ ht i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨x, hx, hx0, 0, by simp⟩
  | insert a s has ih =>
    obtain ⟨y, hy, hy0, t, ht⟩ := ih
    set W' : Submodule ℂ E := W ⊓ ⨅ i ∈ s, eigenspace (T i) (t i : ℂ)
    have hmem : ∀ z, z ∈ W' ↔ z ∈ W ∧ ∀ i ∈ s, T i z = (t i : ℂ) • z := by
      intro z
      simp only [W', Submodule.mem_inf, Submodule.mem_iInf, mem_eigenspace_iff]
    have hW' : ∀ z ∈ W', T a z ∈ W' := by
      intro z hz
      rw [hmem] at hz ⊢
      refine ⟨hW a z hz.1, fun i hi ↦ ?_⟩
      rw [← Module.End.mul_apply, ← (hC a i).eq, Module.End.mul_apply, hz.2 i hi, map_smul]
    obtain ⟨z, hz, hz0, μ, hμ⟩ :=
      exists_apply_eq_smul_of_mapsTo (hT a) hW' ((hmem y).mpr ⟨hy, ht⟩) hy0
    rw [hmem] at hz
    refine ⟨z, hz.1, hz0, Function.update t a μ, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hs
    · rw [Function.update_self, hμ]
    · rw [Function.update_of_ne (by rintro rfl; exact has hs), hz.2 i hs]

end LGT

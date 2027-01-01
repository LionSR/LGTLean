/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.VacuumState
import LGTLean.Net.LocalRelabelling
import LGTLean.Net.SiteRelabelling
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Relabelling the links of a finite lattice

Here a lattice is embedded into a larger set of links. A local operator can be moved
by a symmetry of the larger set and then compressed to the lattice. This gives the
same operator as moving its compression by any permutation of the finite links which
agrees with that symmetry on the support. In particular a torus can translate a local
observable exactly, as soon as the initial and final supports fit in its box.
-/

open ManyBody
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open ProductVacuum

variable {V E 𝔼 κ : Type*}

variable (V) in
/-- Relabelling the link states, leaving the trivial matter coordinate unchanged. -/
def latticeRelabel (σ : Equiv.Perm E) :
    ℓ²((V → Unit) × (E → κ), ℂ) →ₗᵢ[ℂ] ℓ²((V → Unit) × (E → κ), ℂ) :=
  embedL2 ((Equiv.refl (V → Unit)).prodCongr (configPermutation κ σ).symm).toEmbedding

theorem latticeRelabel_surjective (V : Type*) (σ : Equiv.Perm E) :
    Function.Surjective (latticeRelabel (κ := κ) V σ) := by
  let e := (Equiv.refl (V → Unit)).prodCongr (configPermutation κ σ).symm
  intro x
  refine ⟨embedL2 e.symm.toEmbedding x, ?_⟩
  change embedL2 e.toEmbedding (embedL2 e.symm.toEmbedding x) = x
  ext a
  obtain ⟨a, rfl⟩ := e.surjective a
  rw [← Equiv.coe_toEmbedding, embedL2_apply_map]
  simpa only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply] using
    embedL2_apply_map e.symm.toEmbedding x (e a)

theorem embedL2_latticeRelabel (o : κ) (η : E ↪ 𝔼) (σ : Equiv.Perm E)
    (x : ℓ²((V → Unit) × (E → κ), ℂ)) :
    embedL2 (placeLinks o V η) (latticeRelabel V σ x) =
      embedL2 (configRelabel κ (σ.viaEmbedding η)) (embedL2 (placeLinks o V η) x) := by
  rw [latticeRelabel, embedL2_trans, embedL2_trans]
  congr 2
  refine Function.Embedding.ext fun a ↦ funext fun t ↦ ?_
  change extend (X := fun _ ↦ κ) (fun _ ↦ o) η (a.2 ∘ σ.symm) t =
    extend (X := fun _ ↦ κ) (fun _ ↦ o) η a.2 ((σ.viaEmbedding η).symm t)
  by_cases ht : t ∈ Set.range η
  · obtain ⟨s, rfl⟩ := ht
    have he : (σ.viaEmbedding η).symm (η s) = η (σ.symm s) := by
      rw [Equiv.symm_apply_eq, Equiv.Perm.viaEmbedding_apply, Equiv.apply_symm_apply]
    rw [he, extend_apply, extend_apply]
    rfl
  · have he : (σ.viaEmbedding η).symm t = t := by
      rw [Equiv.symm_apply_eq, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ ht]
    have hn : ∀ e, η e ≠ t := fun e h ↦ ht ⟨e, h⟩
    rw [he, extend_of_notMem _ _ _ hn, extend_of_notMem _ _ _ hn]

/-- **Relabelling commutes with compression for a local observable.** -/
theorem latticeRelabel_latticeOperator (o : κ) {η : E ↪ 𝔼} {σ : Equiv.Perm E} {τ : Equiv.Perm 𝔼}
    {A : Finset 𝔼} {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hX : X ∈ (configNet 𝔼 κ).region A) (h : ∀ t ∈ A, ∃ e, η e = t ∧ η (σ e) = τ t)
    (x : ℓ²((V → Unit) × (E → κ), ℂ)) :
    latticeRelabel V σ (latticeOperator o V η X x) =
      latticeOperator o V η (relabelOperator τ X) (latticeRelabel V σ x) := by
  have he : relabelOperator (σ.viaEmbedding η) X = relabelOperator τ X := by
    refine relabelOperator_eq_of_eqOn (fun t ht ↦ ?_) hX
    obtain ⟨e, rfl, he⟩ := h t ht
    rwa [Equiv.Perm.viaEmbedding_apply]
  refine ext_inner_left ℂ fun y ↦ ?_
  obtain ⟨y, rfl⟩ := latticeRelabel_surjective V σ y
  rw [LinearIsometry.inner_map_map, ← he]
  simp only [latticeOperator, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
    embedL2_latticeRelabel, relabelOperator_embedL2, LinearIsometry.inner_map_map]

end LGT.YangMills

end

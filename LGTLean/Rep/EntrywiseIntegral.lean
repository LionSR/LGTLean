/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Instances.Matrix

/-!
# The integral of a matrix-valued function, entry by entry

Averages over a compact group are integrals against its Haar measure of total mass one. For
matrices the integral is taken entry by entry; it needs no norm on the matrices.

* `Matrix.entrywiseIntegral μ F`: the integral of a matrix-valued function, entry by entry.
  Linear maps commute with it (`Matrix.linearMap_entrywiseIntegral`); it is invariant under left
  translation for a left-invariant measure (`Matrix.entrywiseIntegral_comp_mul_left`), and its
  columns stay in a subspace that contains the columns of every `F g`
  (`Matrix.entrywiseIntegral_mulVec_mem`).

It is used for the Schur orthogonality relations of a compact group
(`LGTLean/Realization/CompactSchur.lean`) and for complete reducibility
(`LGTLean/States/CompactReducibility.lean`).

This file mentions no gauge theory; it belongs in QICLean and moves there together with those
files.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, line 446 (`G` finite or compact Lie).

## Main results

* `Matrix.linearMap_entrywiseIntegral`, `Matrix.mul_entrywiseIntegral`,
  `Matrix.entrywiseIntegral_mul`, `Matrix.entrywiseIntegral_mulVec_apply`,
  `Matrix.entrywiseIntegral_mulVec_mem`, `Matrix.entrywiseIntegral_mulVec_eq`.
-/

open MeasureTheory Module

namespace Matrix

variable {G : Type*} [MeasurableSpace G] {ι κ ι' κ' : Type*}

/-- The integral `∫ F(g) dμ(g)` of a matrix-valued function, taken entry by entry. Source:
arXiv:1708.00362v2, line 446, where `G` may be a compact Lie group, so that averages over `G` are
Haar integrals. -/
noncomputable def entrywiseIntegral (μ : Measure G) (F : G → Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  of fun i j ↦ ∫ g, F g i j ∂μ

/-- The entries of `entrywiseIntegral μ F` are the integrals of the entries of `F`. -/
theorem entrywiseIntegral_apply (μ : Measure G) (F : G → Matrix ι κ ℂ) (i : ι) (j : κ) :
    entrywiseIntegral μ F i j = ∫ g, F g i j ∂μ :=
  rfl

/-- **Left invariance of the entrywise integral.** For a left-invariant measure,
`∫ F(hg) dμ(g) = ∫ F(g) dμ(g)`. -/
theorem entrywiseIntegral_comp_mul_left [Group G] [MeasurableMul G] {μ : Measure G}
    [μ.IsMulLeftInvariant] (F : G → Matrix ι κ ℂ) (h : G) :
    entrywiseIntegral μ (fun g ↦ F (h * g)) = entrywiseIntegral μ F := by
  ext i j
  exact integral_mul_left_eq_self (fun g ↦ F g i j) h

variable [TopologicalSpace G] [OpensMeasurableSpace G] [CompactSpace G] {μ : Measure G}
  [IsFiniteMeasure μ]

/-- The entries of a continuous matrix-valued function on a compact space are integrable for a
finite measure. -/
theorem integrable_entry_of_continuous {F : G → Matrix ι κ ℂ} (hF : Continuous F) (i : ι)
    (j : κ) : Integrable (fun g ↦ F g i j) μ :=
  (hF.matrix_elem i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Linear functionals commute with the entrywise integral** of a continuous function on a
compact space: `Ψ (∫ F) = ∫ Ψ (F g)`. -/
theorem linearMap_entrywiseIntegral [Finite ι] [Finite κ] {F : G → Matrix ι κ ℂ}
    (hF : Continuous F) (Ψ : Matrix ι κ ℂ →ₗ[ℂ] ℂ) :
    Ψ (entrywiseIntegral μ F) = ∫ g, Ψ (F g) ∂μ := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  have hΨ : ∀ M : Matrix ι κ ℂ, Ψ M = ∑ i, ∑ j, M i j * Ψ (single i j 1) := fun M ↦ by
    have hM : M = ∑ i, ∑ j, M i j • single i j (1 : ℂ) := by
      simp only [smul_single, smul_eq_mul, mul_one]
      exact matrix_eq_sum_single M
    calc Ψ M = Ψ (∑ i, ∑ j, M i j • single i j (1 : ℂ)) := congrArg Ψ hM
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  obtain ⟨c, hc⟩ : ∃ c : ι → κ → ℂ, ∀ M : Matrix ι κ ℂ, Ψ M = ∑ i, ∑ j, M i j * c i j :=
    ⟨fun i j ↦ Ψ (single i j 1), hΨ⟩
  simp_rw [hc]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_entry_of_continuous hF i j).mul_const _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (integrable_entry_of_continuous hF i j).mul_const _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const, entrywiseIntegral_apply]

/-- Left multiplication commutes with the entrywise integral: `A ∫ F = ∫ A F(g)`. -/
theorem mul_entrywiseIntegral [Fintype ι] [Finite κ] [Finite ι'] {F : G → Matrix ι κ ℂ}
    (hF : Continuous F) (A : Matrix ι' ι ℂ) :
    A * entrywiseIntegral μ F = entrywiseIntegral μ fun g ↦ A * F g := by
  ext a j
  let Ψ : Matrix ι κ ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M ↦ (A * M) a j
      map_add' := fun M N ↦ by simp [Matrix.mul_add]
      map_smul' := fun c M ↦ by simp }
  exact linearMap_entrywiseIntegral hF Ψ

/-- Right multiplication commutes with the entrywise integral: `(∫ F) B = ∫ F(g) B`. -/
theorem entrywiseIntegral_mul [Finite ι] [Fintype κ] [Finite κ'] {F : G → Matrix ι κ ℂ}
    (hF : Continuous F) (B : Matrix κ κ' ℂ) :
    entrywiseIntegral μ F * B = entrywiseIntegral μ fun g ↦ F g * B := by
  ext i b
  let Ψ : Matrix ι κ ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M ↦ (M * B) i b
      map_add' := fun M N ↦ by simp [Matrix.add_mul]
      map_smul' := fun c M ↦ by simp }
  exact linearMap_entrywiseIntegral hF Ψ

/-- **The columns of the integral stay in a subspace.** If `F(g) v ∈ S` for every `g`, then
`(∫ F) v ∈ S`: every linear functional vanishing on `S` vanishes on the integral. -/
theorem entrywiseIntegral_mulVec_mem [Finite ι] [Fintype κ] {F : G → Matrix ι κ ℂ}
    (hF : Continuous F) {v : κ → ℂ} {S : Submodule ℂ (ι → ℂ)} (h : ∀ g, F g *ᵥ v ∈ S) :
    entrywiseIntegral μ F *ᵥ v ∈ S := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  let Ψ : Matrix ι κ ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M ↦ φ (M *ᵥ v)
      map_add' := fun M N ↦ by simp [add_mulVec]
      map_smul' := fun c M ↦ by simp [smul_mulVec] }
  change Ψ (entrywiseIntegral μ F) = 0
  rw [linearMap_entrywiseIntegral hF Ψ]
  have h0 : ∀ g, Ψ (F g) = 0 := fun g ↦ (Submodule.mem_dualAnnihilator φ).1 hφ _ (h g)
  simp only [h0, integral_zero]

/-- **The columns of the integral are the integrals of the columns:**
`((∫ F) v)_i = ∫ (F(g) v)_i`. -/
theorem entrywiseIntegral_mulVec_apply [Finite ι] [Fintype κ] {F : G → Matrix ι κ ℂ}
    (hF : Continuous F) (v : κ → ℂ) (i : ι) :
    (entrywiseIntegral μ F *ᵥ v) i = ∫ g, (F g *ᵥ v) i ∂μ := by
  let Ψ : Matrix ι κ ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M ↦ (M *ᵥ v) i
      map_add' := fun M N ↦ by simp [add_mulVec]
      map_smul' := fun c M ↦ by simp [smul_mulVec] }
  exact linearMap_entrywiseIntegral hF Ψ

/-- **The integral of a constant column.** For a probability measure, if `F(g) v = w` for every
`g`, then `(∫ F) v = w`. -/
theorem entrywiseIntegral_mulVec_eq [Finite ι] [Fintype κ] [IsProbabilityMeasure μ]
    {F : G → Matrix ι κ ℂ} (hF : Continuous F) {v : κ → ℂ} {w : ι → ℂ}
    (h : ∀ g, F g *ᵥ v = w) :
    entrywiseIntegral μ F *ᵥ v = w := by
  funext i
  simp [entrywiseIntegral_mulVec_apply hF, h]

end Matrix

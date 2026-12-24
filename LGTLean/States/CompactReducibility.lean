/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Instances.Matrix
import LGTLean.States.UnitaryReducibility

/-!
# Haar averages and complete reducibility for compact groups

The proofs of Propositions `prop:HBsturct` and `lem:WigEckClassA` of arXiv:1708.00362v2 quote
complete reducibility for "a finite group or a compact Lie group" (line 446). For a finite group
it is proved by averaging over the group; for a compact group the sum becomes the integral
against the Haar measure of total mass one. This file provides that average for matrices.

* `Matrix.entrywiseIntegral μ F`: the integral of a matrix-valued function, entry by entry.
  Linear maps commute with it (`Matrix.linearMap_entrywiseIntegral`); it is invariant under left
  translation for a left-invariant measure (`Matrix.entrywiseIntegral_comp_mul_left`), and its
  columns stay in a subspace that contains the columns of every `F g`
  (`Matrix.entrywiseIntegral_mulVec_mem`).
* `Matrix.conjAverage μ T T' P = ∫ T(g) P T'(g) dμ(g)`, with `T'(g)` the inverse of `T(g)`:
  it commutes with every `T(h)` (`Matrix.mul_conjAverage`) when conjugation by `T` is an action,
  which is the case for projective representations, since the multipliers cancel.
* `MeasureTheory.exists_isProbabilityMeasure_isMulLeftInvariant`: a compact group has a left
  invariant probability measure, the normalized Haar measure.
* `Matrix.exists_isCompl_of_continuous`: **complete reducibility for a compact group.** For a
  continuous representation `ρ` of a compact group by complex matrices, every invariant subspace
  has an invariant complement: the kernel of the average of a projection onto it
  (`Matrix.hasInvariantComplements_of_continuous`). For unitary matrices the orthogonal
  complement does the same without a topology (`Matrix.hasInvariantComplements_of_unitary`).

A finite group with the discrete topology is a compact group, and every representation of it is
continuous; this is how the finite-group statements of `LGTLean.States.TensorProductIrreducibles`
and `LGTLean.States.CompleteReducibility` are obtained from the compact ones.

This file mentions no gauge theory; it belongs in QICLean next to `ProjectiveRepresentation`,
and moves there with the next QICLean pin, together with `LGTLean.States.UnitaryReducibility`
and `LGTLean.States.CompleteReducibility`.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, line 446 (`G` finite or compact Lie),
and the proofs of `prop:HBsturct` (lines 1940–1949) and `lem:WigEckClassA` (lines 2320–2336),
which quote complete reducibility from the literature.

## Main results

* `Matrix.linearMap_entrywiseIntegral`, `Matrix.mul_entrywiseIntegral`,
  `Matrix.entrywiseIntegral_mul`, `Matrix.entrywiseIntegral_mulVec_apply`,
  `Matrix.entrywiseIntegral_mulVec_mem`,
  `Matrix.entrywiseIntegral_mulVec_eq` — the entrywise integral.
* `Matrix.mul_conjAverage`, `Matrix.conjAverage_mulVec_mem`, `Matrix.conjAverage_mulVec_of_mem`
  — the averaged conjugation.
* `Matrix.exists_mulVec_mem_and_mulVec_eq`, `Matrix.inf_ker_eq_bot_and_sup_ker_eq` — a matrix
  projecting onto a subspace, and its kernel as a relative complement.
* `Matrix.exists_isCompl_of_continuous`, `Matrix.hasInvariantComplements_of_continuous` —
  complete reducibility for a compact group.
-/

open MeasureTheory Module

namespace Matrix

section Integral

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

end Integral

section Conjugation

variable {G : Type*} [MeasurableSpace G] [TopologicalSpace G] [OpensMeasurableSpace G]
  [CompactSpace G] {μ : Measure G} [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
  {T T' : G → Matrix ι ι ℂ} {P : Matrix ι ι ℂ}

/-- The average `∫ T(g) P T'(g) dμ(g)` of the conjugates of a matrix `P`, where `T'(g)` is the
inverse of `T(g)`. For a finite group with the counting measure normalized to one it is
`|G|⁻¹ Σ_g T(g) P T(g)⁻¹`. Source: arXiv:1708.00362v2, line 446 (`G` finite or compact Lie). -/
noncomputable def conjAverage (μ : Measure G) (T T' : G → Matrix ι ι ℂ) (P : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  entrywiseIntegral μ fun g ↦ T g * P * T' g

/-- **The average commutes with `T`.** If conjugation by `T` composes,
`T(gh) P T'(gh) = T(g) (T(h) P T'(h)) T'(g)`, and `T'(h) T(h) = 1`, then
`T(h) ∫ T(g) P T'(g) = (∫ T(g) P T'(g)) T(h)`, by left invariance of `μ`. -/
theorem mul_conjAverage [Group G] [MeasurableMul G] [μ.IsMulLeftInvariant] [DecidableEq ι]
    (hc : Continuous fun g ↦ T g * P * T' g)
    (hmul : ∀ g h, T (g * h) * P * T' (g * h) = T g * (T h * P * T' h) * T' g) (h : G)
    (hinv : T' h * T h = 1) :
    T h * conjAverage μ T T' P = conjAverage μ T T' P * T h := by
  have key : T h * conjAverage μ T T' P * T' h = conjAverage μ T T' P := by
    rw [conjAverage, mul_entrywiseIntegral hc,
      entrywiseIntegral_mul (continuous_const.matrix_mul hc)]
    simp_rw [← hmul h]
    exact entrywiseIntegral_comp_mul_left (fun g ↦ T g * P * T' g) h
  calc T h * conjAverage μ T T' P = T h * conjAverage μ T T' P * (T' h * T h) := by
        rw [hinv, Matrix.mul_one]
    _ = T h * conjAverage μ T T' P * T' h * T h := by simp only [Matrix.mul_assoc]
    _ = conjAverage μ T T' P * T h := by rw [key]

/-- **The average of a matrix with columns in an invariant subspace has columns in it.** -/
theorem conjAverage_mulVec_mem (hc : Continuous fun g ↦ T g * P * T' g)
    {S : Submodule ℂ (ι → ℂ)} (hS : ∀ g, ∀ v ∈ S, T g *ᵥ v ∈ S) (hP : ∀ v, P *ᵥ v ∈ S)
    (v : ι → ℂ) : conjAverage μ T T' P *ᵥ v ∈ S :=
  entrywiseIntegral_mulVec_mem hc fun g ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact hS g _ (hP _)

/-- **On an invariant subspace on which `P` is the identity, the average is the identity.** -/
theorem conjAverage_mulVec_of_mem [DecidableEq ι] (hc : Continuous fun g ↦ T g * P * T' g)
    {S : Submodule ℂ (ι → ℂ)} (hS : ∀ g, ∀ v ∈ S, T' g *ᵥ v ∈ S) (hTT : ∀ g, T g * T' g = 1)
    (hP : ∀ v ∈ S, P *ᵥ v = v) {v : ι → ℂ} (hv : v ∈ S) : conjAverage μ T T' P *ᵥ v = v :=
  entrywiseIntegral_mulVec_eq hc fun g ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hP _ (hS g v hv), mulVec_mulVec, hTT, one_mulVec]

end Conjugation

section Projection

variable {ι : Type*} [Fintype ι]

/-- Every subspace `S` of `ℂ^ι` is the range of a matrix that is the identity on `S`. -/
theorem exists_mulVec_mem_and_mulVec_eq (S : Submodule ℂ (ι → ℂ)) :
    ∃ P : Matrix ι ι ℂ, (∀ v, P *ᵥ v ∈ S) ∧ ∀ v ∈ S, P *ᵥ v = v := by
  classical
  obtain ⟨S', hS'⟩ := Submodule.exists_isCompl S
  refine ⟨LinearMap.toMatrix' (S.projection S' hS'), fun v ↦ ?_, fun v hv ↦ ?_⟩ <;>
    rw [LinearMap.toMatrix'_mulVec]
  exacts [Submodule.projection_apply_mem hS' v, Submodule.projection_apply_left hS' ⟨v, hv⟩]

/-- **The kernel of a projection is a relative complement of its range.** If `Q` maps into
`S ≤ V` and is the identity on `S`, then `V = S ⊕ (V ∩ ker Q)`. -/
theorem inf_ker_eq_bot_and_sup_ker_eq [DecidableEq ι] {Q : Matrix ι ι ℂ} {S V : Submodule ℂ (ι → ℂ)}
    (hQS : ∀ v, Q *ᵥ v ∈ S) (hQ : ∀ v ∈ S, Q *ᵥ v = v) (hSV : S ≤ V) :
    S ⊓ (V ⊓ LinearMap.ker (toLin' Q)) = ⊥ ∧ S ⊔ (V ⊓ LinearMap.ker (toLin' Q)) = V := by
  refine ⟨(Submodule.eq_bot_iff _).2 fun v ⟨hS, _, hv⟩ ↦ ?_,
    le_antisymm (sup_le hSV inf_le_left) fun v hv ↦ ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker, toLin'_apply] at hv
    rw [← hQ v hS, hv]
  · rw [← add_sub_cancel (Q *ᵥ v) v]
    refine Submodule.add_mem_sup (hQS v) ⟨V.sub_mem hv (hSV (hQS v)), ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, toLin'_apply, mulVec_sub, hQ _ (hQS v), sub_self]

end Projection

end Matrix

namespace MeasureTheory

/-- **A compact group has a left-invariant probability measure**, the Haar measure normalized to
total mass one. Source: arXiv:1708.00362v2, line 446 (`G` finite or a compact Lie group). -/
theorem exists_isProbabilityMeasure_isMulLeftInvariant {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    ∃ μ : Measure G, IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant :=
  ⟨Measure.haarMeasure ⊤, ⟨by
    have h := Measure.haarMeasure_self (G := G) (K₀ := ⊤)
    rwa [TopologicalSpace.PositiveCompacts.coe_top] at h⟩, inferInstance⟩

end MeasureTheory

namespace Matrix

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Complete reducibility for a compact group.** Let `ρ` be a continuous representation of a
compact group by complex matrices. Every invariant subspace `S` has an invariant complement: the
kernel of the Haar average `∫ ρ(g) P ρ(g)⁻¹ dg` of a projection `P` onto `S`, which commutes with
`ρ` and is the identity on `S`. Source: arXiv:1708.00362v2, line 446 (`G` finite or compact Lie;
the representations are finite dimensional, line 463), as used in the proofs of
`prop:HBsturct` (lines 1940–1949) and `lem:WigEckClassA` (lines 2320–2336). -/
theorem exists_isCompl_of_continuous (ρ : G →* Matrix ι ι ℂ) (hρ : Continuous ρ)
    (S : Submodule ℂ (ι → ℂ)) (hS : ∀ g, ∀ v ∈ S, ρ g *ᵥ v ∈ S) :
    ∃ C : Submodule ℂ (ι → ℂ), (∀ g, ∀ v ∈ C, ρ g *ᵥ v ∈ C) ∧ IsCompl S C := by
  borelize G
  obtain ⟨μ, _, _⟩ := MeasureTheory.exists_isProbabilityMeasure_isMulLeftInvariant (G := G)
  obtain ⟨P, hP, hP1⟩ := exists_mulVec_mem_and_mulVec_eq S
  have hc : Continuous fun g ↦ ρ g * P * ρ g⁻¹ :=
    (hρ.matrix_mul continuous_const).matrix_mul (hρ.comp continuous_inv)
  have hmul : ∀ g h, ρ (g * h) * P * ρ (g * h)⁻¹ = ρ g * (ρ h * P * ρ h⁻¹) * ρ g⁻¹ :=
    fun g h ↦ by rw [_root_.mul_inv_rev, map_mul, map_mul]; simp only [Matrix.mul_assoc]
  let Q := conjAverage μ (fun g ↦ ρ g) (fun g ↦ ρ g⁻¹) P
  have hQS : ∀ v, Q *ᵥ v ∈ S := conjAverage_mulVec_mem hc hS hP
  have hQ1 : ∀ v ∈ S, Q *ᵥ v = v := fun v ↦ conjAverage_mulVec_of_mem hc (fun g ↦ hS g⁻¹)
    (fun g ↦ by rw [← map_mul, mul_inv_cancel, map_one]) hP1
  have hcomm : ∀ g, ρ g * Q = Q * ρ g := fun g ↦
    mul_conjAverage hc hmul g (by rw [← map_mul, inv_mul_cancel, map_one])
  have h := inf_ker_eq_bot_and_sup_ker_eq hQS hQ1 le_top
  rw [top_inf_eq] at h
  refine ⟨LinearMap.ker (toLin' Q), fun g v hv ↦ ?_, disjoint_iff.2 h.1, codisjoint_iff.2 h.2⟩
  rw [LinearMap.mem_ker, toLin'_apply] at hv ⊢
  rw [mulVec_mulVec, ← hcomm g, ← mulVec_mulVec, hv, mulVec_zero]

/-- **Complete reducibility for a compact group**, in the form `Matrix.HasInvariantComplements`
used by the decompositions of `LGTLean.States.CompleteReducibility`. Source: arXiv:1708.00362v2,
line 446 (`G` finite or compact Lie). -/
theorem hasInvariantComplements_of_continuous (ρ : G →* Matrix ι ι ℂ) (hρ : Continuous ρ) :
    HasInvariantComplements fun g ↦ ρ g :=
  fun S hS ↦ exists_isCompl_of_continuous ρ hρ S hS

end Matrix

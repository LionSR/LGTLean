/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Measure.Haar.Basic
import LGTLean.Rep.EntrywiseIntegral
import LGTLean.States.UnitaryReducibility

/-!
# Haar averages and complete reducibility for compact groups

Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, use without proof that a finite dimensional
projective representation of a finite or compact group is fully reducible (lines 481–486). For a
finite group it is proved by averaging over the group; for a compact group the sum becomes the
integral against the Haar measure of total mass one (`Matrix.entrywiseIntegral`,
`LGTLean/Rep/EntrywiseIntegral.lean`). This file provides that average for matrices.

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
and the proofs of `prop:HBsturct` (lines 1940–1949), where complete reducibility (stated without
proof at lines 481–486) is used, and of `lem:WigEckClassA` (lines 2320–2336), where the
decomposition of a tensor product is used.

## Main results

* `Matrix.mul_conjAverage`, `Matrix.conjAverage_mulVec_mem`, `Matrix.conjAverage_mulVec_of_mem`
  — the averaged conjugation.
* `Matrix.exists_averaged_projection` — the average of a projection onto an invariant subspace,
  for a continuous action by conjugation; used here and for projective representations in
  `LGTLean.States.TensorProductIrreducibles`.
* `Matrix.exists_isCompl_of_continuous`, `Matrix.hasInvariantComplements_of_continuous` —
  complete reducibility for a compact group.
-/

open MeasureTheory Module

namespace Matrix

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

/-- **On an invariant subspace on which `P` is `c`, the average is `c`.** -/
theorem conjAverage_mulVec_of_mem [DecidableEq ι] (hc : Continuous fun g ↦ T g * P * T' g)
    {S : Submodule ℂ (ι → ℂ)} (hS : ∀ g, ∀ v ∈ S, T' g *ᵥ v ∈ S) (hTT : ∀ g, T g * T' g = 1)
    {c : ℂ} (hP : ∀ v ∈ S, P *ᵥ v = c • v) {v : ι → ℂ} (hv : v ∈ S) :
    conjAverage μ T T' P *ᵥ v = c • v :=
  entrywiseIntegral_mulVec_eq hc fun g ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hP _ (hS g v hv), mulVec_smul, mulVec_mulVec, hTT,
      one_mulVec]

end Conjugation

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

/-- **Averaging a projection over a compact group.** Let conjugation by matrices `T(g)`, with
inverses `T'(g)`, be a continuous action of a compact group, as for a projective representation.
Let `P` be a projection onto a subspace `S` invariant under `T` and `T'`, and `S ≤ V` with `V`
invariant under `T'`. The Haar average `Q = ∫ T(g) P T'(g) dg` is a projection onto `S` that
commutes with `T`, and it commutes on `V` with every matrix that preserves `V` and commutes on `V`
with `T` and `P`. -/
theorem exists_averaged_projection {T T' : G → Matrix ι ι ℂ} {P : Matrix ι ι ℂ}
    (hc : Continuous fun g ↦ T g * P * T' g)
    (hmul : ∀ g h, T (g * h) * P * T' (g * h) = T g * (T h * P * T' h) * T' g)
    (hTT : ∀ g, T g * T' g = 1) {S V : Submodule ℂ (ι → ℂ)} (hS : ∀ g, ∀ v ∈ S, T g *ᵥ v ∈ S)
    (hS' : ∀ g, ∀ v ∈ S, T' g *ᵥ v ∈ S) (hV' : ∀ g, ∀ v ∈ V, T' g *ᵥ v ∈ V) (hSV : S ≤ V)
    (hP : ∀ v, P *ᵥ v ∈ S) (hP1 : ∀ v ∈ S, P *ᵥ v = v) :
    ∃ Q : Matrix ι ι ℂ, (∀ v, Q *ᵥ v ∈ S) ∧ (∀ v ∈ S, Q *ᵥ v = v) ∧
      (∀ g v, T g *ᵥ (Q *ᵥ v) = Q *ᵥ (T g *ᵥ v)) ∧
      ∀ A : Matrix ι ι ℂ, (∀ v ∈ V, A *ᵥ v ∈ V) →
        (∀ g, ∀ v ∈ V, A *ᵥ (T g *ᵥ v) = T g *ᵥ (A *ᵥ v)) →
        (∀ v ∈ V, A *ᵥ (P *ᵥ v) = P *ᵥ (A *ᵥ v)) → ∀ v ∈ V, A *ᵥ (Q *ᵥ v) = Q *ᵥ (A *ᵥ v) := by
  borelize G
  obtain ⟨μ, _, _⟩ := MeasureTheory.exists_isProbabilityMeasure_isMulLeftInvariant (G := G)
  have hTT' : ∀ g, T' g * T g = 1 := fun g ↦ mul_eq_one_comm.1 (hTT g)
  refine ⟨conjAverage μ T T' P, conjAverage_mulVec_mem hc hS hP, fun v hv ↦ ?_, fun g v ↦ ?_,
    fun A hA hAT hAP v hv ↦ ?_⟩
  · rw [conjAverage_mulVec_of_mem hc hS' hTT (c := 1) (fun v hv ↦ by rw [hP1 v hv, one_smul]) hv,
      one_smul]
  · rw [mulVec_mulVec, mulVec_mulVec, mul_conjAverage hc hmul g (hTT' g)]
  · have hAT' : ∀ g, A *ᵥ (T' g *ᵥ v) = T' g *ᵥ (A *ᵥ v) := fun g ↦ by
      have h1 : ∀ w, T g *ᵥ (T' g *ᵥ w) = w := fun w ↦ by rw [mulVec_mulVec, hTT, one_mulVec]
      have h2 : ∀ w, T' g *ᵥ (T g *ᵥ w) = w := fun w ↦ by rw [mulVec_mulVec, hTT', one_mulVec]
      rw [← h2 (A *ᵥ _), ← hAT g _ (hV' g v hv), h1]
    funext i
    rw [conjAverage, mulVec_mulVec, mul_entrywiseIntegral hc,
      entrywiseIntegral_mulVec_apply (continuous_const.matrix_mul hc),
      entrywiseIntegral_mulVec_apply hc]
    refine congrArg _ (funext fun g ↦ congrFun ?_ i)
    simp only [← mulVec_mulVec]
    rw [hAT g _ (hSV (hP _)), hAP _ (hV' g v hv), hAT' g]

/-- **Complete reducibility for a compact group.** Let `ρ` be a continuous representation of a
compact group by complex matrices. Every invariant subspace `S` has an invariant complement: the
kernel of the Haar average `∫ ρ(g) P ρ(g)⁻¹ dg` of a projection `P` onto `S`, which commutes with
`ρ` and is the identity on `S`. Source: arXiv:1708.00362v2, line 446 (`G` finite or compact Lie;
the representations are finite dimensional, line 463), as used in the proofs of
`prop:HBsturct` (lines 1940–1949) and `lem:WigEckClassA` (lines 2320–2336). -/
theorem exists_isCompl_of_continuous (ρ : G →* Matrix ι ι ℂ) (hρ : Continuous ρ)
    (S : Submodule ℂ (ι → ℂ)) (hS : ∀ g, ∀ v ∈ S, ρ g *ᵥ v ∈ S) :
    ∃ C : Submodule ℂ (ι → ℂ), (∀ g, ∀ v ∈ C, ρ g *ᵥ v ∈ C) ∧ IsCompl S C := by
  obtain ⟨S', hS'⟩ := Submodule.exists_isCompl S
  obtain ⟨Q, hQ, hQ1, hcomm, -⟩ := exists_averaged_projection (T := ρ) (T' := fun g ↦ ρ g⁻¹)
    (P := LinearMap.toMatrix' (S.projection S' hS'))
    ((hρ.matrix_mul continuous_const).matrix_mul (hρ.comp continuous_inv))
    (fun g h ↦ by rw [_root_.mul_inv_rev, map_mul, map_mul]; simp only [Matrix.mul_assoc])
    (fun g ↦ by rw [← map_mul, mul_inv_cancel, map_one]) hS (fun g ↦ hS g⁻¹) (fun g ↦ hS g⁻¹)
    le_rfl
    (fun v ↦ by rw [LinearMap.toMatrix'_mulVec]; exact Submodule.projection_apply_mem hS' v)
    fun v hv ↦ by
      rw [LinearMap.toMatrix'_mulVec]; exact Submodule.projection_apply_left hS' ⟨v, hv⟩
  refine ⟨LinearMap.ker Q.mulVecLin, fun g v hv ↦ ?_, (LinearMap.IsProj.mk hQ hQ1).isCompl⟩
  rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
  rw [← hcomm, hv, mulVec_zero]

/-- **Complete reducibility for a compact group**, in the form `Matrix.HasInvariantComplements`
used by the decompositions of `LGTLean.States.CompleteReducibility`. Source: arXiv:1708.00362v2,
line 446 (`G` finite or compact Lie). -/
theorem hasInvariantComplements_of_continuous (ρ : G →* Matrix ι ι ℂ) (hρ : Continuous ρ) :
    HasInvariantComplements fun g ↦ ρ g :=
  fun S hS ↦ exists_isCompl_of_continuous ρ hρ S hS

end Matrix

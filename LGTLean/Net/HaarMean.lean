/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The mean of a representation of a compact group in a Banach algebra

Let `Θ` be a continuous homomorphism from a compact group into a Banach algebra `A`, and `μ` a
left-invariant probability measure. The mean `P = ∫ Θ(g) dμ` satisfies `Θ(g) P = P`; it is
idempotent, and `P x = x` if and only if `Θ(g) x = x` for all `g`: it projects onto the invariant
elements. It commutes with everything that commutes with all `Θ(g)`. In a C⋆-algebra it is
self-adjoint if the `Θ(g)` are unitary, so that it is an orthogonal projection.

The file states no gauge theory; it belongs in QICLean.

## Main definitions

* `ManyBody.haarMean` — the mean `∫ Θ(g) dμ`.

## Main results

* `ManyBody.haarMean_mul_eq_iff`, `ManyBody.isIdempotentElem_haarMean`,
  `ManyBody.commute_haarMean`, `ManyBody.isSelfAdjoint_haarMean`.
-/

open MeasureTheory

noncomputable section

/-- **A left-invariant probability measure on a compact group is right invariant.** -/
theorem LGT.RepFunctions.isMulRightInvariant_of_compactSpace {G : Type*} [Group G]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] : μ.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have : IsProbabilityMeasure (μ.map (· * g)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_mul_const g).aemeasurable).2 inferInstance
    have : μ.IsHaarMeasure := {}
    have h := Measure.isMulInvariant_eq_smul_of_compactSpace (μ.map (· * g)) μ
    have hu := congrArg (fun m : Measure G ↦ m Set.univ) h
    simp only [measure_univ, _root_.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
    rw [h, ENNReal.coe_eq_one.1 hu.symm, one_smul]

namespace ManyBody

variable {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G) {A : Type*}

/-- **The mean of a representation** `Θ` over the measure `μ`. -/
def haarMean [NormedRing A] [NormedSpace ℝ A] (Θ : G →* A) : A := ∫ g, Θ g ∂μ

variable [TopologicalSpace G] [CompactSpace G] [BorelSpace G] [IsProbabilityMeasure μ]

section Banach

variable [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {Θ : G →* A} (hΘ : Continuous Θ)
include hΘ

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem integrable_representation : Integrable Θ μ :=
  hΘ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **The mean fixes the invariant elements.** -/
theorem haarMean_mul_of_forall {x : A} (hx : ∀ g, Θ g * x = x) : haarMean μ Θ * x = x := by
  rw [haarMean, ← integral_mul_const_of_integrable (integrable_representation μ hΘ)]
  simp [hx]

omit [CompleteSpace A] in
/-- The mean commutes with every element that commutes with all `Θ(g)`. -/
theorem commute_haarMean {x : A} (hx : ∀ g, Commute x (Θ g)) : Commute x (haarMean μ Θ) := by
  have h := integrable_representation μ hΘ
  rw [haarMean, Commute, SemiconjBy, ← integral_mul_const_of_integrable h,
    ← integral_const_mul_of_integrable h]
  exact integral_congr_ae (.of_forall fun g ↦ (hx g).eq)

variable [ContinuousMul G] [μ.IsMulLeftInvariant]

omit [CompleteSpace A] in
/-- **The mean is invariant**: `Θ(g) P = P`. -/
theorem mul_haarMean (g : G) : Θ g * haarMean μ Θ = haarMean μ Θ := by
  rw [haarMean, ← integral_const_mul_of_integrable (integrable_representation μ hΘ)]
  simp only [← map_mul]
  exact integral_mul_left_eq_self (fun h ↦ Θ h) g

/-- **The mean is idempotent.** -/
theorem isIdempotentElem_haarMean : IsIdempotentElem (haarMean μ Θ) :=
  haarMean_mul_of_forall μ hΘ (mul_haarMean μ hΘ)

/-- **The mean projects onto the invariant elements**: `P x = x` if and only if `Θ(g) x = x` for
all `g`. -/
theorem haarMean_mul_eq_iff {x : A} : haarMean μ Θ * x = x ↔ ∀ g, Θ g * x = x :=
  ⟨fun h g ↦ by rw [← h, ← mul_assoc, mul_haarMean μ hΘ], haarMean_mul_of_forall μ hΘ⟩

end Banach

/-- **The mean of a unitary representation is self-adjoint**, hence an orthogonal projection. -/
theorem isSelfAdjoint_haarMean [CStarAlgebra A] {Θ : G →* A} (hΘ : Continuous Θ)
    [ContinuousMul G] [μ.IsMulLeftInvariant] (hU : ∀ g, Θ g ∈ unitary A) :
    IsSelfAdjoint (haarMean μ Θ) := by
  have h : star (haarMean μ Θ) * haarMean μ Θ = haarMean μ Θ := by
    have h1 : star (haarMean μ Θ) = ∫ g, star (Θ g) ∂μ :=
      ((starₗᵢ ℂ : A ≃ₗᵢ⋆[ℂ] A).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_commSL
        (by simp) (integrable_representation μ hΘ)).symm
    have h3 : Integrable (fun g ↦ star (Θ g)) μ :=
      (hΘ.star.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    rw [h1, ← integral_mul_const_of_integrable h3]
    have h2 : ∀ g, star (Θ g) * haarMean μ Θ = haarMean μ Θ := fun g ↦ by
      conv_lhs => rw [← mul_haarMean μ hΘ g]
      rw [← mul_assoc, Unitary.star_mul_self_of_mem (hU g), one_mul]
    simp [h2]
  rw [← h]
  exact IsSelfAdjoint.star_mul_self _

end ManyBody

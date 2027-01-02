/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import LGTLean.Net.InversePositive.Transmission

/-!
# Positivity along a continuous family of linear problems

Only a first-zero exclusion on the closed orthant is needed.
The family can be non-Hermitian.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {ι : Type*} [Finite ι] {σ : ℝ}

/-- Solve a nonsingular family with a constant right-hand side. -/
theorem continuous_solve {S : Type*} [TopologicalSpace S]
    (F : S → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (b : ι → ℝ)
    (hc : ∀ z i, Continuous fun t ↦ F t z i)
    (hk : ∀ t z, F t z = 0 → z = 0) :
    ∃ z : S → ι → ℝ, Continuous z ∧ ∀ t, F t (z t) = b := by
  classical
  let _ := Fintype.ofFinite ι
  let M := fun t ↦ LinearMap.toMatrix' (F t)
  have hu (t) : IsUnit (M t).det := by
    rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
    intro x y he
    simp only [M, LinearMap.toMatrix'_mulVec] at he
    exact sub_eq_zero.mp (hk t _ (by rw [map_sub, he, sub_self]))
  have hm : Continuous M :=
    continuous_matrix fun i j ↦ by
      simpa only [M, LinearMap.toMatrix'_apply] using hc (Pi.single j 1) i
  have hi : Continuous (fun t ↦ (M t)⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (hm.matrix_det.inv₀ fun t ↦ (hu t).ne_zero).smul hm.matrix_adjugate
  refine ⟨fun t ↦ (M t)⁻¹ *ᵥ b, hi.matrix_mulVec continuous_const, fun t ↦ ?_⟩
  rw [← LinearMap.toMatrix'_mulVec, mulVec_mulVec]
  change (M t * (M t)⁻¹) *ᵥ b = b
  rw [mul_nonsing_inv _ (hu t), one_mulVec]

/-- The selected coordinates stay positive all along a segment. -/
theorem continue_positive (hs : 0 ≤ σ) (b : ι → ℝ)
    (F : ℝ → (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hc : ∀ z i, Continuous fun t ↦ F t z i)
    (hk : ∀ t ∈ Set.Icc 0 σ, ∀ z, F t z = 0 → z = 0)
    (p : ι → Prop)
    (start : ∀ z, F 0 z = b → ∀ i, p i → 0 < z i)
    (step : ∀ t ∈ Set.Icc 0 σ, ∀ z, F t z = b → (∀ i, p i → 0 ≤ z i) →
      ∀ i, p i → 0 < z i) :
    ∃ z, F σ z = b ∧ ∀ i, p i → 0 < z i := by
  let S := Set.Icc 0 σ
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨z, hz, he⟩ := continuous_solve (fun t : S ↦ F t) b
    (fun v i ↦ (hc v i).comp continuous_subtypeVal) (fun t ↦ hk t t.property)
  let U := {t : S | ∀ i, p i → 0 < z t i}
  have hu : IsClopen U := by
    constructor
    · have eq : U = {t : S | ∀ i, p i → 0 ≤ z t i} :=
        Set.ext fun t ↦ ⟨fun h i hi ↦ (h i hi).le, step t t.property _ (he t)⟩
      rw [eq]
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (continuous_pi_iff.mp hz i)
    · simp only [U, Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_lt continuous_const (continuous_pi_iff.mp hz i)
  have hv : U = Set.univ := hu.eq_univ ⟨⟨0, le_rfl, hs⟩, start _ (he ⟨0, le_rfl, hs⟩)⟩
  let t : S := ⟨σ, hs, le_rfl⟩
  exact ⟨z t, he t, show t ∈ U by rw [hv]; exact Set.mem_univ _⟩

end ManyBody.InversePositive

end

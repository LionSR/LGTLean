/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.BalancedKernel
import LGTLean.Net.PeriodicAverage

/-!
# The generator of spectral flow

For a self-adjoint Hamiltonian `H` and its change `B`, integrate the Heisenberg evolution of
`B` from zero to time `t`, then average against a product of two QICLean kernels. The resulting
self-adjoint operator changes basis across a gap. Its linearity in the change lets one evolve
each local term separately. We keep the time integral inside the average to compare directly
with the filtered intertwiner, without differentiating spectral projections.

This file belongs with the filters in QICLean once the interface with local nets is settled.
-/

open MeasureTheory SpectralFilter LGT.PeriodicAverage

noncomputable section

namespace ManyBody.SpectralFlow

variable {A : Type*} [CStarAlgebra A] {p : ℕ} {s : ℝ} {H B : A}

/-- The absolute moment of the kernel. -/
def moment (p : ℕ) (s : ℝ) (j : ℕ) : ℝ :=
  ∫ t : ℝ, |balancedKernel p s t| * |t| ^ j

theorem integrable_moment (hp : 1 ≤ p) (hs : 0 < s) (j : ℕ) :
    Integrable fun t : ℝ ↦ |balancedKernel p s t| * |t| ^ j := by
  exact integrable_abs_balancedKernel_mul_pow hp hs j

theorem moment_nonneg (p : ℕ) (s : ℝ) (j : ℕ) : 0 ≤ moment p s j :=
  integral_nonneg fun _ ↦ by positivity

/-- The time integral of the evolved perturbation. -/
def primitive (H B : A) (t : ℝ) : A := ∫ u in (0 : ℝ)..t, flow H u B

/-- The self-adjoint generator. The unitary for a step of length `d` is `exp(i d generator)`. -/
def generator (p : ℕ) (s : ℝ) (H B : A) : A :=
  ∫ t : ℝ, balancedKernel p s t • primitive H B t

theorem primitive_norm_le (hH : IsSelfAdjoint H) (B : A) (t : ℝ) :
    ‖primitive H B t‖ ≤ ‖B‖ * |t| := by
  simpa only [primitive, sub_zero] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun u ↦ flow H u B) fun u _ ↦ norm_flow_le B u hH)

theorem integrable_generator (hp : 1 ≤ p) (hs : 0 < s) (hH : IsSelfAdjoint H) (B : A) :
    Integrable fun t ↦ balancedKernel p s t • primitive H B t := by
  have h : Continuous (primitive H B) :=
    intervalIntegral.continuous_primitive (continuous_flow H B).intervalIntegrable 0
  refine ((integrable_moment hp hs 1).mul_const ‖B‖).mono'
    ((continuous_balancedKernel hp s).smul h).aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, pow_one, mul_assoc, mul_comm |t|]
  exact mul_le_mul_of_nonneg_left (primitive_norm_le hH B t) (abs_nonneg _)

theorem generator_norm_le (hp : 1 ≤ p) (hs : 0 < s) (hH : IsSelfAdjoint H) (B : A) :
    ‖generator p s H B‖ ≤ moment p s 1 * ‖B‖ := by
  rw [moment, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((integrable_moment hp hs 1).mul_const ‖B‖)
    (.of_forall fun t ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, pow_one, mul_assoc, mul_comm |t|]
  exact mul_le_mul_of_nonneg_left (primitive_norm_le hH B t) (abs_nonneg _)

theorem generator_selfAdjoint (p : ℕ) (s : ℝ) (hH : IsSelfAdjoint H) (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (generator p s H B) := by
  have h (t : ℝ) : star (primitive H B t) = primitive H B t := by
    have h1 := (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.intervalIntegral_comp_comm
      ((continuous_flow H B).intervalIntegrable (μ := volume) 0 t)
    change (∫ u in (0 : ℝ)..t, star (flow H u B)) = star (primitive H B t) at h1
    rw [← h1]
    simp only [star_flow _ _ hH, hB.star_eq, primitive]
  unfold IsSelfAdjoint generator
  rw [← starL'_apply (R := ℝ), ← ContinuousLinearEquiv.integral_comp_comm]
  simp only [starL'_apply, star_smul, star_trivial, h]

theorem generator_sum (hp : 1 ≤ p) (hs : 0 < s) (hH : IsSelfAdjoint H)
    {ι : Type*} (S : Finset ι) (F : ι → A) :
    generator p s H (∑ i ∈ S, F i) = ∑ i ∈ S, generator p s H (F i) := by
  have h (t : ℝ) : primitive H (∑ i ∈ S, F i) t = ∑ i ∈ S, primitive H (F i) t := by
    unfold primitive
    rw [← intervalIntegral.integral_finsetSum
      (fun i _ ↦ (continuous_flow H (F i)).intervalIntegrable _ _)]
    simp only [flow, Finset.mul_sum, Finset.sum_mul]
  unfold generator
  rw [← integral_finsetSum S (fun i _ ↦ integrable_generator hp hs hH (F i))]
  simp only [h, Finset.smul_sum]

/-- Truncating both arguments to a region gives a generator in the algebra of the region. -/
theorem generator_mem (hp : 1 ≤ p) (hs : 0 < s) (hH : IsSelfAdjoint H)
    {S : Subalgebra ℂ A} (hS : IsClosed (S : Set A)) (h₁ : H ∈ S) (h₂ : B ∈ S) :
    generator p s H B ∈ S := by
  let _ : CompleteSpace S := hS.completeSpace_coe
  let f := fun t ↦ balancedKernel p s t • primitive H B t
  have h (t : ℝ) : f t ∈ S := by
    unfold f primitive
    rw [← Complex.coe_smul]
    exact S.smul_mem (integral_mem hS (continuous_flow H B) (fun _ ↦ flow_mem _ hS h₁ h₂) _ _) _
  have hf : Integrable f := integrable_generator hp hs hH B
  have hg : Integrable fun t ↦ (⟨f t, h t⟩ : S) :=
    ⟨(Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff).mp hf.1, hf.2⟩
  have h3 := (S.toSubmodule.subtypeL.restrictScalars ℝ).integral_comp_comm hg
  change generator p s H B = _ at h3
  rw [h3]
  exact Subtype.property _

end ManyBody.SpectralFlow

end

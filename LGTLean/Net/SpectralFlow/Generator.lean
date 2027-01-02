/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.BalancedKernel
import LGTLean.Net.PeriodicAverage

/-!
# The generator of spectral flow

Let `H` and `B` be elements of a C*-algebra, `H` self-adjoint, and let
`flow H u B = exp (i u H) B exp (-i u H)` be the Heisenberg evolution. Let `w = balancedKernel p s`
be the normalized filter of index `p` and bandwidth `s`: it has integral one and its Fourier
transform vanishes outside `(-s, s)`. The generator of the spectral flow at `H` in the direction `B`
is

    generator p s H B = ∫ w(t) (∫₀ᵗ exp (i u H) B exp (-i u H) du) dt.

It is used to transport spectral subspaces along a path of Hamiltonians with the derivative `B`: the
unitary of a step of length `d` is `exp (i d · generator p s H B)`.

For `p ≥ 1`, `s > 0` and self-adjoint `H` we prove that the integral converges, that
`‖generator p s H B‖ ≤ m₁ ‖B‖` with the first absolute moment `m₁ = ∫ |w(t)| |t| dt`, that the
generator is self-adjoint if `B` is, that it is additive in `B`, and that it lies in every closed
unital subalgebra containing `H` and `B`.

## Main definitions

* `ManyBody.SpectralFlow.moment`: the absolute moments of the filter.
* `ManyBody.SpectralFlow.primitive`: the inner integral, from zero to `t`.
* `ManyBody.SpectralFlow.generator`: the generator.

## Main results

* `ManyBody.SpectralFlow.generator_norm_le`, `ManyBody.SpectralFlow.generator_selfAdjoint`,
  `ManyBody.SpectralFlow.generator_sum`, `ManyBody.SpectralFlow.generator_mem`.
-/

open MeasureTheory SpectralFilter LGT.PeriodicAverage

noncomputable section

namespace ManyBody.SpectralFlow

variable {A : Type*} [CStarAlgebra A] {p : ℕ} {s : ℝ} {H B : A}

/-- The absolute moment `∫ |w(t)| |t| ^ j dt` of the filter `w = balancedKernel p s`. -/
def moment (p : ℕ) (s : ℝ) (j : ℕ) : ℝ :=
  ∫ t : ℝ, |balancedKernel p s t| * |t| ^ j

theorem moment_nonneg (p : ℕ) (s : ℝ) (j : ℕ) : 0 ≤ moment p s j :=
  integral_nonneg fun _ ↦ by positivity

/-- The integral `∫₀ᵗ exp (i u H) B exp (-i u H) du` of the evolved operator `B`. -/
def primitive (H B : A) (t : ℝ) : A := ∫ u in (0 : ℝ)..t, flow H u B

/-- The generator `∫ w(t) (∫₀ᵗ exp (i u H) B exp (-i u H) du) dt` of the spectral flow, with the
filter `w = balancedKernel p s`. -/
def generator (p : ℕ) (s : ℝ) (H B : A) : A :=
  ∫ t : ℝ, balancedKernel p s t • primitive H B t

/-- For self-adjoint `H`, `‖∫₀ᵗ exp (i u H) B exp (-i u H) du‖ ≤ ‖B‖ |t|`. -/
theorem primitive_norm_le (hH : IsSelfAdjoint H) (B : A) (t : ℝ) :
    ‖primitive H B t‖ ≤ ‖B‖ * |t| := by
  simpa only [primitive, sub_zero] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun u ↦ flow H u B) fun u _ ↦ norm_flow_le B u hH)

/-- The integral that defines the generator converges absolutely, for `p ≥ 1`, `s > 0` and
self-adjoint `H`. -/
theorem integrable_generator (hp : 1 ≤ p) (hs : 0 < s) (hH : IsSelfAdjoint H) (B : A) :
    Integrable fun t ↦ balancedKernel p s t • primitive H B t := by
  have h : Continuous (primitive H B) :=
    intervalIntegral.continuous_primitive (continuous_flow H B).intervalIntegrable 0
  refine ((integrable_abs_balancedKernel_mul_pow hp hs 1).mul_const ‖B‖).mono'
    ((continuous_balancedKernel hp s).smul h).aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, pow_one, mul_assoc, mul_comm |t|]
  exact mul_le_mul_of_nonneg_left (primitive_norm_le hH B t) (abs_nonneg _)

/-- For `p ≥ 1`, `s > 0` and self-adjoint `H`, the norm of the generator is at most the first
absolute moment of the filter times `‖B‖`. -/
theorem generator_norm_le (hp : 1 ≤ p) (hs : 0 < s) (hH : IsSelfAdjoint H) (B : A) :
    ‖generator p s H B‖ ≤ moment p s 1 * ‖B‖ := by
  rw [moment, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((integrable_abs_balancedKernel_mul_pow hp hs 1).mul_const ‖B‖)
    (.of_forall fun t ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, pow_one, mul_assoc, mul_comm |t|]
  exact mul_le_mul_of_nonneg_left (primitive_norm_le hH B t) (abs_nonneg _)

/-- If `H` and `B` are self-adjoint, so is the generator. -/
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

/-- For `p ≥ 1`, `s > 0` and self-adjoint `H`, the generator is additive in the direction `B`, for
finite sums. -/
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

/-- Let `p ≥ 1`, `s > 0` and `H` self-adjoint. If `H` and `B` lie in a unital subalgebra that is
closed in norm, so does the generator. -/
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

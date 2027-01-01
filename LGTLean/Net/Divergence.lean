/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The divergence of a vector field on a finite-dimensional space

The divergence of a vector field is the trace of its derivative. For a `C¹` vector field `X` and a
compactly supported `C¹` function `F`, the integral of the derivative of `F` along `X` is minus the
integral of `F` times the divergence (`Laplace.integral_fderiv_apply_eq`). A linear isomorphism that
commutes with the vector field preserves the divergence.

The file mentions no gauge theory and belongs in QICLean or Mathlib; it moves there together with
`LGTLean.Net.LaplaceZeroSet`.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The divergence of a vector field: the trace of its derivative. -/
def divergence (X : E → E) (x : E) : ℝ := LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)

variable [FiniteDimensional ℝ E]

theorem divergence_eq_sum {X : E → E} (hX : ContDiff ℝ 1 X) (x : E) :
    divergence X x = ∑ k, fderiv ℝ (fun y ↦ LinearMap.toContinuousLinearMap
      ((Module.finBasis ℝ E).coord k) (X y)) x (Module.finBasis ℝ E k) := by
  classical
  rw [divergence, LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ E), Matrix.trace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h : fderiv ℝ (fun y ↦ LinearMap.toContinuousLinearMap
      ((Module.finBasis ℝ E).coord k) (X y)) x =
      (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord k)).comp (fderiv ℝ X x) :=
    ((LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord k)).hasFDerivAt.comp x
      (hX.differentiable one_ne_zero x).hasFDerivAt).fderiv
  rw [h, Matrix.diag_apply, LinearMap.toMatrix_apply]
  rfl

theorem continuous_divergence {X : E → E} (hX : ContDiff ℝ 1 X) : Continuous (divergence X) := by
  let T : (E →L[ℝ] E) →ₗ[ℝ] ℝ := (LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)
  exact (LinearMap.continuous_of_finiteDimensional T).comp (hX.continuous_fderiv one_ne_zero)

omit [FiniteDimensional ℝ E] in
theorem divergence_const_smul {X : E → E} (hX : ContDiff ℝ 1 X) (c : ℝ) (x : E) :
    divergence (fun y ↦ c • X y) x = c * divergence X x := by
  have h : fderiv ℝ (fun y ↦ c • X y) x = c • fderiv ℝ X x :=
    ((hX.differentiable one_ne_zero x).hasFDerivAt.const_smul c).fderiv
  rw [divergence, h, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, divergence]

omit [FiniteDimensional ℝ E] in
/-- The divergence is invariant under linear isomorphisms that commute with the vector field. -/
theorem divergence_apply_equiv {X : E → E} (hX : ContDiff ℝ 1 X) (R : E ≃L[ℝ] E)
    (hR : ∀ x, X (R x) = R (X x)) (x : E) : divergence X (R x) = divergence X x := by
  have h1 : HasFDerivAt (fun y ↦ X (R y)) ((fderiv ℝ X (R x)).comp (R : E →L[ℝ] E)) x :=
    (hX.differentiable one_ne_zero (R x)).hasFDerivAt.comp x R.hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ X (R y)) ((R : E →L[ℝ] E).comp (fderiv ℝ X x)) x := by
    simp only [hR]
    exact R.hasFDerivAt.comp x (hX.differentiable one_ne_zero x).hasFDerivAt
  have h3 := h1.unique h2
  have h4 : (fderiv ℝ X (R x) : E →ₗ[ℝ] E) =
      R.toLinearEquiv.conj (fderiv ℝ X x : E →ₗ[ℝ] E) := by
    ext y
    have := congrArg (fun A : E →L[ℝ] E ↦ A (R.symm y)) h3
    simpa [LinearEquiv.conj_apply] using this
  rw [divergence, h4, LinearMap.trace_conj', divergence]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Integration by parts** for a vector field and a compactly supported function. -/
theorem integral_fderiv_apply_eq {X : E → E} (hX : ContDiff ℝ 1 X) {F : E → ℝ}
    (hF : ContDiff ℝ 1 F) (hs : HasCompactSupport F) :
    ∫ x, fderiv ℝ F x (X x) ∂μ = -∫ x, divergence X x * F x ∂μ := by
  let b := Module.finBasis ℝ E
  let c : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun k ↦
    LinearMap.toContinuousLinearMap (b.coord k)
  let u : Fin (Module.finrank ℝ E) → E → ℝ := fun k x ↦ c k (X x)
  have hu : ∀ k, ContDiff ℝ 1 (u k) := fun k ↦ (c k).contDiff.comp hX
  have hc1 : ∀ k, Continuous fun x ↦ fderiv ℝ (u k) x (b k) := fun k ↦
    ((hu k).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc2 : ∀ k, Continuous fun x ↦ fderiv ℝ F x (b k) := fun k ↦
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hs2 : ∀ k, HasCompactSupport fun x ↦ fderiv ℝ F x (b k) := fun k ↦
    (hs.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ ↦ L (b k)) rfl
  have hi1 : ∀ k, Integrable (fun x ↦ fderiv ℝ (u k) x (b k) * F x) μ := fun k ↦
    ((hc1 k).mul hF.continuous).integrable_of_hasCompactSupport hs.mul_left
  have hi2 : ∀ k, Integrable (fun x ↦ u k x * fderiv ℝ F x (b k)) μ := fun k ↦
    ((hu k).continuous.mul (hc2 k)).integrable_of_hasCompactSupport (hs2 k).mul_left
  have hparts : ∀ k, ∫ x, u k x * fderiv ℝ F x (b k) ∂μ =
      -∫ x, fderiv ℝ (u k) x (b k) * F x ∂μ := fun k ↦
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hi1 k) (hi2 k)
      (((hu k).continuous.mul hF.continuous).integrable_of_hasCompactSupport hs.mul_left)
      (fun x _ ↦ (hu k).differentiable one_ne_zero x)
      (fun x _ ↦ hF.differentiable one_ne_zero x)
  have hsum : ∀ x, fderiv ℝ F x (X x) = ∑ k, u k x * fderiv ℝ F x (b k) := by
    intro x
    conv_lhs => rw [← b.sum_repr (X x)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [u, c]
  have hdiv : ∀ x, divergence X x * F x = ∑ k, fderiv ℝ (u k) x (b k) * F x := fun x ↦ by
    rw [divergence_eq_sum hX, Finset.sum_mul]
  simp only [hsum, hdiv]
  rw [integral_finsetSum _ fun k _ ↦ hi2 k, integral_finsetSum _ fun k _ ↦ hi1 k,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ hparts k

end Laplace

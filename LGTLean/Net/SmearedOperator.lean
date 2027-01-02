/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The integral of a family of contractions

Let `T_a` be operators on a complex normed space `K` with `‖T_a v‖ ≤ ‖v‖`, for `a` in a measure
space `(X, ν)`, such that `a ↦ T_a v` is strongly measurable for every `v`, and let `c : X → ℂ` be
integrable. The operator `v ↦ ∫ c(a) T_a v dν(a)` is bounded, with norm at most `∫ |c| dν`. If `K`
is complete, every bounded operator that commutes with all `T_a` commutes with it.

## Main definitions

* `ManyBody.smearedOp`: the operator `∫ c(a) T_a dν(a)`.

## Main results

* `ManyBody.commute_smearedOp`: commutation with the commutant of the `T_a`.
* `ManyBody.inner_smearedOp`: the matrix elements.
-/

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {X K : Type*} [MeasurableSpace X] {ν : Measure X} [NormedAddCommGroup K]
  [NormedSpace ℂ K]

/-- The function `a ↦ c(a) T_a v` is integrable if `c` is integrable and `T` is a strongly
measurable family of contractions. -/
theorem integrable_smul_contraction {T : X → K →L[ℂ] K}
    (hT : ∀ v, AEStronglyMeasurable (fun a ↦ T a v) ν) (hb : ∀ a v, ‖T a v‖ ≤ ‖v‖) {c : X → ℂ}
    (hc : Integrable c ν) (v : K) : Integrable (fun a ↦ c a • T a v) ν :=
  (hc.norm.mul_const ‖v‖).mono' (hc.aestronglyMeasurable.smul (hT v))
    (.of_forall fun a ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hb a v) (norm_nonneg _))

/-- **The operator `∫ c(a) T_a dν(a)`** of a strongly measurable family of contractions `T_a` and an
integrable function `c`. -/
def smearedOp (T : X → K →L[ℂ] K) (hT : ∀ v, AEStronglyMeasurable (fun a ↦ T a v) ν)
    (hb : ∀ a v, ‖T a v‖ ≤ ‖v‖) (c : X → ℂ) (hc : Integrable c ν) : K →L[ℂ] K :=
  LinearMap.mkContinuous
    { toFun v := ∫ a, c a • T a v ∂ν
      map_add' v w := by
        simp only [map_add, smul_add]
        exact integral_add (integrable_smul_contraction hT hb hc v)
          (integrable_smul_contraction hT hb hc w)
      map_smul' z v := by
        simp only [map_smul, RingHom.id_apply, smul_comm _ z]
        exact integral_smul z _ }
    (∫ a, ‖c a‖ ∂ν) fun v ↦ by
      rw [← integral_mul_const]
      refine norm_integral_le_of_norm_le (hc.norm.mul_const _) (.of_forall fun a ↦ ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hb a v) (norm_nonneg _)

theorem smearedOp_apply {T : X → K →L[ℂ] K} (hT : ∀ v, AEStronglyMeasurable (fun a ↦ T a v) ν)
    (hb : ∀ a v, ‖T a v‖ ≤ ‖v‖) {c : X → ℂ} (hc : Integrable c ν) (v : K) :
    smearedOp T hT hb c hc v = ∫ a, c a • T a v ∂ν :=
  rfl

/-- What commutes with every `T_a` commutes with `∫ c(a) T_a dν(a)`. -/
theorem commute_smearedOp [CompleteSpace K] {T : X → K →L[ℂ] K}
    (hT : ∀ v, AEStronglyMeasurable (fun a ↦ T a v) ν) (hb : ∀ a v, ‖T a v‖ ≤ ‖v‖) {c : X → ℂ}
    (hc : Integrable c ν) {B : K →L[ℂ] K} (hB : ∀ a, Commute B (T a)) :
    Commute B (smearedOp T hT hb c hc) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, smearedOp_apply, smearedOp_apply,
    ← ContinuousLinearMap.integral_comp_comm _ (integrable_smul_contraction hT hb hc v)]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  simp only [map_smul]
  exact congrArg (c a • ·) (DFunLike.congr_fun (hB a).eq v)

/-- The matrix elements of `∫ c(a) T_a dν(a)`. -/
theorem inner_smearedOp {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {T : X → K →L[ℂ] K} (hT : ∀ v, AEStronglyMeasurable (fun a ↦ T a v) ν)
    (hb : ∀ a v, ‖T a v‖ ≤ ‖v‖) {c : X → ℂ} (hc : Integrable c ν) (w v : K) :
    ⟪w, smearedOp T hT hb c hc v⟫_ℂ = ∫ a, c a * ⟪w, T a v⟫_ℂ ∂ν := by
  rw [smearedOp_apply, ← integral_inner (integrable_smul_contraction hT hb hc v)]
  simp only [inner_smul_right]

end ManyBody

end

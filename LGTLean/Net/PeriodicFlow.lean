/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FilteredFlow
import LGTLean.Net.PeriodicKernel
import LGTLean.Net.SchriefferWolff.UnboundedOperator

/-!
# Averages over the period of a unitary group with an unbounded generator

Let `V_t = e^{-itN}` be a strongly continuous unitary group with `V_{2π} = 1`, so that its
generator `N`, which may be unbounded, has integer spectrum. For a bounded operator `X` put
```
𝒟(X) = (2π)⁻¹ ∫₀^{2π} e^{itN} X e^{-itN} dt,
𝒮(X) = i (2π)⁻¹ ∫₀^{2π} (t - π) e^{itN} X e^{-itN} dt
```
with strong integrals. Then `‖𝒟(X)‖ ≤ ‖X‖`, `‖𝒮(X)‖ ≤ (π / 2) ‖X‖`, and both operators map the
domain of `N` to itself, where
```
[N, 𝒮(X)] = X - 𝒟(X),   [N, 𝒟(X)] = 0
```
(`ManyBody.UnitaryFlow.periodPrimitive_mem_graph`, `ManyBody.UnitaryFlow.periodAverage_mem_graph`).
For a bounded `N` these are the maps of `LGTLean.Net.PeriodicAverage`. The identities are proved on
pairs of vectors of the domain of `N` by integration by parts.

*Source.* arXiv:1509.05386, lines 1256–1284, for bounded operators.

The file states no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.UnitaryFlow.periodAverage`, `ManyBody.UnitaryFlow.periodPrimitive`.

## Main results

* `ManyBody.UnitaryFlow.norm_periodAverage_le`, `ManyBody.UnitaryFlow.norm_periodPrimitive_le`.
* `ManyBody.UnitaryFlow.periodAverage_mem_graph`, `ManyBody.UnitaryFlow.periodPrimitive_mem_graph`.
* `ManyBody.UnitaryFlow.periodAverage_periodAverage`,
  `ManyBody.UnitaryFlow.periodAverage_periodPrimitive` — `𝒟² = 𝒟`, `𝒟 𝒮 = 0`.
-/

open MeasureTheory Set
open scoped InnerProductSpace Real ContinuousLinearMap

noncomputable section

namespace ManyBody

namespace UnitaryFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-! ### Conjugation by the group is a homomorphism -/

section Conj

omit [CompleteSpace E]

variable (V : UnitaryFlow E) (t : ℝ)

theorem conj_add (X Y : E →L[ℂ] E) : V.conj t (X + Y) = V.conj t X + V.conj t Y := by
  simp only [conj, mul_add, add_mul]

theorem conj_smul (c : ℂ) (X : E →L[ℂ] E) : V.conj t (c • X) = c • V.conj t X := by
  simp only [conj, mul_smul_comm, smul_mul_assoc]

theorem conj_zero : V.conj t 0 = 0 := by
  rw [conj, mul_zero, zero_mul]

theorem conj_one : V.conj t 1 = 1 := by
  ext x
  rw [conj_apply, one_apply_eq_self, V.neg_apply_apply, one_apply_eq_self]

end Conj

/-! ### Filters: linearity and the adjoint -/

section Filter

variable (V : UnitaryFlow E) {f : ℝ → ℝ} (hf : Integrable f)

theorem filter_add (A B : E →L[ℂ] E) :
    V.filter hf (A + B) = V.filter hf A + V.filter hf B := by
  ext x
  rw [add_apply, filter_apply, filter_apply, filter_apply,
    ← integral_add (V.integrable_conj hf A x) (V.integrable_conj hf B x)]
  simp only [conj_apply, add_apply, map_add, smul_add]

theorem filter_smul (c : ℂ) (A : E →L[ℂ] E) : V.filter hf (c • A) = c • V.filter hf A := by
  ext x
  rw [smul_apply, filter_apply, filter_apply, ← integral_smul]
  simp only [conj_apply, smul_apply, map_smul, smul_comm c]

theorem star_filter (A : E →L[ℂ] E) :
    star (V.filter hf A) = V.filter hf (star A) := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, inner_filter, inner_filter, ← integral_conj]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [map_mul, Complex.conj_ofReal, inner_conj_symm]
  rw [← V.inner_conj, ← inner_conj_symm, ← V.inner_conj, inner_conj_symm,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

end Filter

/-! ### The two averages -/

/-- A continuous weight on one period. -/
theorem integrable_periodWeight {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable ((Ioc 0 (2 * π)).indicator g) :=
  (integrable_indicator_iff measurableSet_Ioc).mpr
    ((hg.integrableOn_Icc (a := 0) (b := 2 * π)).mono_set Ioc_subset_Icc_self)

variable (V : UnitaryFlow E)

/-- **The average over one period**, `𝒟(X) = (2π)⁻¹ ∫₀^{2π} e^{itN} X e^{-itN} dt`. -/
def periodAverage : (E →L[ℂ] E) →ₗ[ℂ] E →L[ℂ] E where
  toFun := V.filter (integrable_periodWeight (continuous_const (y := (2 * π)⁻¹)))
  map_add' := V.filter_add _
  map_smul' := V.filter_smul _

/-- **The primitive of the remainder**,
`𝒮(X) = i (2π)⁻¹ ∫₀^{2π} (t - π) e^{itN} X e^{-itN} dt`. -/
def periodPrimitive : (E →L[ℂ] E) →ₗ[ℂ] E →L[ℂ] E where
  toFun X := Complex.I • V.filter (integrable_periodWeight
    (g := fun t ↦ (2 * π)⁻¹ * (t - π)) (by fun_prop)) X
  map_add' X Y := by rw [filter_add, smul_add]
  map_smul' c X := by rw [filter_smul, smul_comm, RingHom.id_apply]

theorem periodAverage_eq (X : E →L[ℂ] E) : V.periodAverage X =
    V.filter (integrable_periodWeight (continuous_const (y := (2 * π)⁻¹))) X := rfl

theorem periodPrimitive_eq (X : E →L[ℂ] E) : V.periodPrimitive X =
    Complex.I • V.filter (integrable_periodWeight
      (g := fun t ↦ (2 * π)⁻¹ * (t - π)) (by fun_prop)) X := rfl

variable {V}

theorem integral_periodWeight_mul (g : ℝ → ℝ) (φ : ℝ → ℂ) :
    ∫ t : ℝ, (((Ioc 0 (2 * π)).indicator g t : ℝ) : ℂ) * φ t =
      ∫ t in (0 : ℝ)..2 * π, (g t : ℂ) * φ t := by
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Ioc 0 (2 * π)
  · simp only [indicator_of_mem ht]
  · simp only [indicator_of_notMem ht, Complex.ofReal_zero, zero_mul]

theorem inner_periodAverage (X : E →L[ℂ] E) (x y : E) : ⟪x, V.periodAverage X y⟫_ℂ =
    (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, ⟪V t x, X (V t y)⟫_ℂ := by
  rw [periodAverage_eq, inner_filter, integral_periodWeight_mul,
    intervalIntegral.integral_const_mul]
  simp only [V.inner_conj]
  push_cast
  rfl

theorem inner_periodPrimitive (X : E →L[ℂ] E) (x y : E) : ⟪x, V.periodPrimitive X y⟫_ℂ =
    Complex.I * ((2 * π : ℂ)⁻¹ *
      ∫ t in (0 : ℝ)..2 * π, ((t - π : ℝ) : ℂ) * ⟪V t x, X (V t y)⟫_ℂ) := by
  rw [periodPrimitive_eq, smul_apply, inner_smul_right, inner_filter, integral_periodWeight_mul,
    ← intervalIntegral.integral_const_mul]
  simp only [V.inner_conj]
  have h1 (t : ℝ) : Complex.I * (((2 * π)⁻¹ * (t - π) : ℝ) * ⟪x, V.conj t X y⟫_ℂ) =
      Complex.I * (2 * π : ℂ)⁻¹ * (((t - π : ℝ) : ℂ) * ⟪x, V.conj t X y⟫_ℂ) := by
    push_cast
    ring
  simp only [← intervalIntegral.integral_const_mul, h1, mul_assoc]

/-- The average does not increase the norm. -/
theorem norm_periodAverage_le (X : E →L[ℂ] E) : ‖V.periodAverage X‖ ≤ ‖X‖ := by
  refine (V.norm_filter_le
    (integrable_periodWeight (continuous_const (y := (2 * π)⁻¹))) X).trans_eq ?_
  have h1 (t : ℝ) : |(Ioc 0 (2 * π)).indicator (fun _ ↦ (2 * π)⁻¹) t| =
      (Ioc 0 (2 * π)).indicator (fun _ ↦ (2 * π)⁻¹) t :=
    abs_of_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) _)
  simp only [h1]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_inv_cancel₀ Real.two_pi_pos.ne',
    one_mul]

/-- `‖𝒮(X)‖ ≤ (π / 2) ‖X‖`. -/
theorem norm_periodPrimitive_le (X : E →L[ℂ] E) : ‖V.periodPrimitive X‖ ≤ π / 2 * ‖X‖ := by
  rw [periodPrimitive_eq, norm_smul, Complex.norm_I, one_mul]
  refine (V.norm_filter_le _ X).trans_eq ?_
  have h1 (t : ℝ) : |(Ioc 0 (2 * π)).indicator (fun t ↦ (2 * π)⁻¹ * (t - π)) t| =
      (Ioc 0 (2 * π)).indicator (fun t ↦ (2 * π)⁻¹ * |t - π|) t := by
    by_cases ht : t ∈ Ioc 0 (2 * π)
    · simp only [indicator_of_mem ht]
      rw [abs_mul, abs_of_nonneg (by positivity)]
    · simp only [indicator_of_notMem ht, abs_zero]
  simp only [h1]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_const_mul, LGT.PeriodicAverage.integral_abs_sub_pi]
  congr 1
  field_simp

theorem star_periodAverage (X : E →L[ℂ] E) :
    star (V.periodAverage X) = V.periodAverage (star X) :=
  V.star_filter (integrable_periodWeight (continuous_const (y := (2 * π)⁻¹))) X

theorem star_periodPrimitive (X : E →L[ℂ] E) :
    star (V.periodPrimitive X) = -V.periodPrimitive (star X) := by
  rw [periodPrimitive_eq, star_smul, star_filter, periodPrimitive_eq, Complex.star_def,
    Complex.conj_I, neg_smul]

/-- What commutes with all `e^{itN} X e^{-itN}` commutes with `𝒟(X)`. -/
theorem commute_periodAverage {C X : E →L[ℂ] E} (h : ∀ t, Commute C (V.conj t X)) :
    Commute C (V.periodAverage X) :=
  V.commute_filter (integrable_periodWeight (continuous_const (y := (2 * π)⁻¹))) X h

/-- What commutes with all `e^{itN} X e^{-itN}` commutes with `𝒮(X)`. -/
theorem commute_periodPrimitive {C X : E →L[ℂ] E} (h : ∀ t, Commute C (V.conj t X)) :
    Commute C (V.periodPrimitive X) :=
  (V.commute_filter _ X h).smul_right _

/-! ### Periodic groups -/

omit [CompleteSpace E] in
theorem continuous_inner_apply (X : E →L[ℂ] E) (x y : E) :
    Continuous fun t ↦ ⟪V t x, X (V t y)⟫_ℂ :=
  (V.continuous x).inner (X.continuous.comp (V.continuous y))

variable (hper : ∀ x, V (2 * π) x = x)
include hper

omit [CompleteSpace E] in
theorem periodic_inner_apply (X : E →L[ℂ] E) (x y : E) :
    Function.Periodic (fun t ↦ ⟪V t x, X (V t y)⟫_ℂ) (2 * π) := fun t ↦ by
  simp only [V.map_add, hper]

/-- The average commutes with the group. -/
theorem inner_apply_periodAverage (X : E →L[ℂ] E) (s : ℝ) (x y : E) :
    ⟪V s x, V.periodAverage X (V s y)⟫_ℂ = ⟪x, V.periodAverage X y⟫_ℂ := by
  rw [inner_periodAverage, inner_periodAverage]
  congr 1
  simp only [← V.map_add]
  rw [intervalIntegral.integral_comp_add_right (fun t ↦ ⟪V t x, X (V t y)⟫_ℂ), zero_add,
    add_comm (2 * π), (periodic_inner_apply hper X x y).intervalIntegral_add_eq s 0, zero_add]

/-- `𝒟` is a projection. -/
theorem periodAverage_periodAverage (X : E →L[ℂ] E) :
    V.periodAverage (V.periodAverage X) = V.periodAverage X := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [inner_periodAverage]
  simp only [inner_apply_periodAverage hper]
  rw [intervalIntegral.integral_const, sub_zero, ← Complex.coe_smul, smul_eq_mul, ← mul_assoc]
  push_cast
  rw [inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_mul]

/-- `𝒟 𝒮 = 0`. -/
theorem periodAverage_periodPrimitive (X : E →L[ℂ] E) :
    V.periodAverage (V.periodPrimitive X) = 0 := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [inner_periodAverage, zero_apply, inner_zero_right]
  simp only [inner_periodPrimitive, intervalIntegral.integral_const_mul]
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_))
  have hc : Continuous (Function.uncurry fun s t : ℝ ↦
      ((t - π : ℝ) : ℂ) * ⟪V t (V s x), X (V t (V s y))⟫_ℂ) := by
    simp only [← V.map_add]
    have h1 := (continuous_inner_apply (V := V) X x y).comp
      (continuous_snd.add continuous_fst : Continuous fun z : ℝ × ℝ ↦ z.2 + z.1)
    exact (Complex.continuous_ofReal.comp (continuous_snd.sub continuous_const)).mul h1
  rw [intervalIntegral_intervalIntegral_swap
    ((hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))]
  have h2 (t : ℝ) : ∫ s in (0 : ℝ)..2 * π, ((t - π : ℝ) : ℂ) * ⟪V t (V s x), X (V t (V s y))⟫_ℂ =
      ((t - π : ℝ) : ℂ) * ∫ s in (0 : ℝ)..2 * π, ⟪V s x, X (V s y)⟫_ℂ := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    simp only [← V.map_add]
    rw [intervalIntegral.integral_comp_add_left (fun s ↦ ⟪V s x, X (V s y)⟫_ℂ), add_zero,
      (periodic_inner_apply hper X x y).intervalIntegral_add_eq t 0, zero_add]
  simp only [h2]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    LGT.PeriodicAverage.integral_sub_pi_eq_zero, Complex.ofReal_zero, zero_mul]

omit [CompleteSpace E] hper in
/-- The derivative of a matrix element in the Heisenberg picture. -/
theorem hasDerivAt_inner_of_mem_graph (X : E →L[ℂ] E) {u v x y : E}
    (hu : (u, v) ∈ V.generator.graph) (hx : (x, y) ∈ V.generator.graph) (t : ℝ) :
    HasDerivAt (fun t ↦ ⟪V t u, X (V t x)⟫_ℂ)
      (Complex.I * (⟪V t v, X (V t x)⟫_ℂ - ⟪V t u, X (V t y)⟫_ℂ)) t := by
  have h1 := hasDerivAt_of_mem (V.mem_graph_generator.mp hu) t
  have h2 := (X.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_of_mem (V.mem_graph_generator.mp hx) t)
  refine (h1.inner ℂ h2).congr_deriv ?_
  simp only [map_smul, ContinuousLinearMap.coe_restrictScalars', Function.comp_apply,
    inner_smul_right, inner_smul_left, map_neg, Complex.conj_I]
  ring

/-- **The average commutes with `N`**: it maps the domain of `N` to itself and `[N, 𝒟(X)] = 0`
there. -/
theorem periodAverage_mem_graph (X : E →L[ℂ] E) :
    (V.periodAverage X, 0) ∈ (operatorDerivation V.generator).graph := by
  rw [mem_graph_operatorDerivation V.dense_domain_generator]
  intro x y hx
  rw [V.isSelfAdjoint_generator.mem_graph_iff_inner]
  intro u v hu
  rw [zero_apply, add_zero, inner_periodAverage, inner_periodAverage]
  congr 1
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_inner_of_mem_graph X hu hx t)
    ((continuous_const.mul ((continuous_inner_apply X v x).sub
      (continuous_inner_apply X u y))).intervalIntegrable 0 (2 * π))
  rw [hper, hper, V.map_zero, V.map_zero, sub_self, intervalIntegral.integral_const_mul,
    mul_eq_zero_iff_left Complex.I_ne_zero, intervalIntegral.integral_sub
      ((continuous_inner_apply X v x).intervalIntegrable _ _)
      ((continuous_inner_apply X u y).intervalIntegrable _ _), sub_eq_zero] at h1
  exact h1

/-- **The commutator equation** for an unbounded `N`: `𝒮(X)` maps the domain of `N` to itself and
`[N, 𝒮(X)] = X - 𝒟(X)` there. -/
theorem periodPrimitive_mem_graph (X : E →L[ℂ] E) :
    (V.periodPrimitive X, X - V.periodAverage X) ∈ (operatorDerivation V.generator).graph := by
  rw [mem_graph_operatorDerivation V.dense_domain_generator]
  intro x y hx
  rw [V.isSelfAdjoint_generator.mem_graph_iff_inner]
  intro u v hu
  rw [inner_add_right, sub_apply, inner_sub_right, inner_periodPrimitive, inner_periodPrimitive,
    inner_periodAverage]
  have hv := continuous_inner_apply (V := V) X v x
  have hy := continuous_inner_apply (V := V) X u y
  have hw : Continuous fun t : ℝ ↦ ((t - π : ℝ) : ℂ) := by fun_prop
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ ((t - π : ℝ) : ℂ)) 1 t := by
    simpa using ((hasDerivAt_id t).sub_const π).ofReal_comp
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * π)
    (fun t _ ↦ hd t) (fun t _ ↦ hasDerivAt_inner_of_mem_graph X hu hx t)
    (continuous_const.intervalIntegrable _ _)
    ((continuous_const.mul (hv.sub hy)).intervalIntegrable _ _)
  have h2 : ∫ t in (0 : ℝ)..2 * π, ((t - π : ℝ) : ℂ) *
      (Complex.I * (⟪V t v, X (V t x)⟫_ℂ - ⟪V t u, X (V t y)⟫_ℂ)) =
      Complex.I * ((∫ t in (0 : ℝ)..2 * π, ((t - π : ℝ) : ℂ) * ⟪V t v, X (V t x)⟫_ℂ) -
        ∫ t in (0 : ℝ)..2 * π, ((t - π : ℝ) : ℂ) * ⟪V t u, X (V t y)⟫_ℂ) := by
    have h3 := intervalIntegral.integral_sub
      ((hw.mul hv).intervalIntegrable (μ := volume) 0 (2 * π))
      ((hw.mul hy).intervalIntegrable 0 (2 * π))
    simp only [Pi.mul_apply] at h3
    rw [← h3, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [h2, hper, hper, V.map_zero, V.map_zero] at h1
  simp only [one_mul] at h1
  have hpi : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [← sub_eq_iff_eq_add', ← mul_sub, ← mul_sub, mul_left_comm, h1]
  push_cast
  field_simp
  ring

end UnitaryFlow

end ManyBody

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The modulus of continuity of a square-integrable function under translations

For a function `f` on a group with an invariant probability measure let
`shiftSq f V = ∫ (f (V U) - f U)²` (`LGT.TransferMatrix.shiftSq`). It is subadditive up to constants,
`shiftSq f (V ^ m) ≤ m² shiftSq f V`, and its mean over a density `w` that is large on a small set
`B` bounds it at every point of `B` (`LGT.TransferMatrix.shiftSq_le_of_mean`). Together these turn a
bound of a nonlocal quadratic form `∫ w(V) shiftSq f V` into a modulus of continuity in `L²`. No
representation theory is used.

The statements mention no gauge theory; they are kept here while their only use is the transfer
matrix, and are to be moved to QICLean.
-/

open MeasureTheory Filter

noncomputable section

namespace LGT.TransferMatrix

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {f : G → ℝ}

variable (μ) in
/-- The squared `L²` distance between `f` and its translate by `V`. -/
def shiftSq (f : G → ℝ) (V : G) : ℝ := ∫ U, (f (V * U) - f U) ^ 2 ∂μ

theorem shiftSq_nonneg (V : G) : 0 ≤ shiftSq μ f V := integral_nonneg fun _ ↦ sq_nonneg _

omit [MeasurableInv G] [IsProbabilityMeasure μ] in
theorem integrable_translate_sq (hf : Measurable f) (hf2 : Integrable (fun U ↦ f U ^ 2) μ) (V : G) :
    Integrable (fun U ↦ f (V * U) ^ 2) μ ∧
      ∫ U, f (V * U) ^ 2 ∂μ = ∫ U, f U ^ 2 ∂μ :=
  ⟨(measurePreserving_mul_left μ V).integrable_comp_of_integrable hf2,
    integral_mul_left_eq_self (fun U ↦ f U ^ 2) V⟩

omit [MeasurableInv G] [IsProbabilityMeasure μ] in
theorem integrable_sub_sq (hf : Measurable f) (hf2 : Integrable (fun U ↦ f U ^ 2) μ) (V W : G) :
    Integrable (fun U ↦ (f (V * U) - f (W * U)) ^ 2) μ := by
  refine (((integrable_translate_sq hf hf2 V).1.const_mul 2).add
    ((integrable_translate_sq hf hf2 W).1.const_mul 2)).mono'
      (((hf.comp (measurable_const_mul V)).sub (hf.comp (measurable_const_mul W))).pow_const
        2).aestronglyMeasurable (Eventually.of_forall fun U ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change _ ≤ 2 * f (V * U) ^ 2 + 2 * f (W * U) ^ 2
  nlinarith [sq_nonneg (f (V * U) + f (W * U))]

omit [MeasurableInv G] [IsProbabilityMeasure μ] in
theorem integral_sub_sq (V W : G) :
    ∫ U, (f (V * (W * U)) - f (W * U)) ^ 2 ∂μ = shiftSq μ f V :=
  integral_mul_left_eq_self (fun U ↦ (f (V * U) - f U) ^ 2) W

omit [MeasurableInv G] [IsProbabilityMeasure μ] in
theorem shiftSq_le (hf : Measurable f) (hf2 : Integrable (fun U ↦ f U ^ 2) μ) (V : G) :
    shiftSq μ f V ≤ 4 * ∫ U, f U ^ 2 ∂μ := by
  have h1 := integrable_translate_sq hf hf2 V
  have h2 := integrable_sub_sq hf hf2 V 1
  simp only [one_mul] at h2
  calc _ ≤ ∫ U, (2 * f (V * U) ^ 2 + 2 * f U ^ 2) ∂μ :=
        integral_mono h2 ((h1.1.const_mul 2).add (hf2.const_mul 2)) fun U ↦ by
          change (f (V * U) - f U) ^ 2 ≤ 2 * f (V * U) ^ 2 + 2 * f U ^ 2
          nlinarith [sq_nonneg (f (V * U) + f U)]
    _ = _ := by
        rw [integral_add (h1.1.const_mul 2) (hf2.const_mul 2), integral_const_mul,
          integral_const_mul, h1.2]
        ring

theorem measurable_shiftSq (hf : Measurable f) : Measurable (shiftSq μ f) := by
  have h : Measurable fun p : G × G ↦ (f (p.1 * p.2) - f p.2) ^ 2 :=
    ((hf.comp measurable_mul).sub (hf.comp measurable_snd)).pow_const 2
  exact (h.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

omit [IsProbabilityMeasure μ] in
theorem shiftSq_inv (V : G) : shiftSq μ f V⁻¹ = shiftSq μ f V := by
  rw [shiftSq, ← integral_mul_left_eq_self _ V, shiftSq]
  refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
  simp only [inv_mul_cancel_left]
  ring

omit [IsProbabilityMeasure μ] in
theorem shiftSq_le_mul (hf : Measurable f) (hf2 : Integrable (fun U ↦ f U ^ 2) μ) (V W : G) :
    shiftSq μ f V ≤ 2 * shiftSq μ f (V * W) + 2 * shiftSq μ f W := by
  have h1 : ∫ U, (f (V * U) - f (W⁻¹ * U)) ^ 2 ∂μ = shiftSq μ f (V * W) := by
    rw [← integral_mul_left_eq_self _ W, shiftSq]
    simp only [inv_mul_cancel_left, mul_assoc]
  have h2 := integrable_sub_sq hf hf2 V W⁻¹
  have h3 := integrable_sub_sq hf hf2 W⁻¹ 1
  have h4 := integrable_sub_sq hf hf2 V 1
  simp only [one_mul] at h3 h4
  rw [← h1, ← shiftSq_inv W, shiftSq, shiftSq, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h2.const_mul 2) (h3.const_mul 2)]
  refine integral_mono h4 ((h2.const_mul 2).add (h3.const_mul 2)) fun U ↦ ?_
  change (f (V * U) - f U) ^ 2 ≤
    2 * (f (V * U) - f (W⁻¹ * U)) ^ 2 + 2 * (f (W⁻¹ * U) - f U) ^ 2
  nlinarith [sq_nonneg ((f (V * U) - f (W⁻¹ * U)) - (f (W⁻¹ * U) - f U))]

omit [MeasurableInv G] [IsProbabilityMeasure μ] in
/-- The modulus of a power grows at most quadratically. -/
theorem shiftSq_pow_le (hf : Measurable f) (hf2 : Integrable (fun U ↦ f U ^ 2) μ) (V : G) (m : ℕ) :
    shiftSq μ f (V ^ m) ≤ (m : ℝ) ^ 2 * shiftSq μ f V := by
  have hi : ∀ i ∈ Finset.range m,
      Integrable (fun U ↦ (f (V ^ (i + 1) * U) - f (V ^ i * U)) ^ 2) μ := fun i _ ↦
    integrable_sub_sq hf hf2 _ _
  have h1 : ∀ i, ∫ U, (f (V ^ (i + 1) * U) - f (V ^ i * U)) ^ 2 ∂μ = shiftSq μ f V := fun i ↦ by
    rw [← integral_sub_sq V (V ^ i)]
    simp only [pow_succ', mul_assoc]
  have h2 := integrable_sub_sq hf hf2 (V ^ m) 1
  simp only [one_mul] at h2
  calc shiftSq μ f (V ^ m) ≤
        ∫ U, (m : ℝ) * ∑ i ∈ Finset.range m, (f (V ^ (i + 1) * U) - f (V ^ i * U)) ^ 2 ∂μ := by
        refine integral_mono h2 ((integrable_finsetSum _ hi).const_mul _) fun U ↦ ?_
        change (f (V ^ m * U) - f U) ^ 2 ≤ _
        have e : f (V ^ m * U) - f U =
            ∑ i ∈ Finset.range m, (f (V ^ (i + 1) * U) - f (V ^ i * U)) := by
          rw [Finset.sum_range_sub fun i ↦ f (V ^ i * U), pow_zero, one_mul]
        rw [e]
        have h := sq_sum_le_card_mul_sum_sq (s := Finset.range m)
          (f := fun i ↦ f (V ^ (i + 1) * U) - f (V ^ i * U))
        rwa [Finset.card_range] at h
    _ = _ := by
        rw [integral_const_mul, integral_finsetSum _ hi, Finset.sum_congr rfl fun i _ ↦ h1 i,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- **A mean of the modulus bounds the modulus near the identity.** If the density `w` is at least
`c / μ(B)` on a set that contains `B` and `B B`, the modulus on `B` is at most `4 / c` times its mean
over `w`. -/
theorem shiftSq_le_of_mean (hf : Measurable f) (hf2 : Integrable (fun U ↦ f U ^ 2) μ) {w : G → ℝ}
    (hw : Integrable w μ) (hw0 : ∀ V, 0 ≤ w V) {B : Set G} (hB : MeasurableSet B) {c : ℝ}
    (hc : 0 < c) (hμB : 0 < μ.real B) (h1 : ∀ V ∈ B, c ≤ w V * μ.real B)
    (h2 : ∀ V ∈ B, ∀ W ∈ B, c ≤ w (V * W) * μ.real B) {V : G} (hV : V ∈ B) :
    shiftSq μ f V ≤ 4 / c * ∫ W, w W * shiftSq μ f W ∂μ := by
  set s := shiftSq μ f with hs
  have hs0 : ∀ W, 0 ≤ s W := fun W ↦ shiftSq_nonneg W
  have hsm : Measurable s := measurable_shiftSq hf
  have hws : Integrable (fun W ↦ w W * s W) μ := by
    refine (hw.mul_const (4 * ∫ U, f U ^ 2 ∂μ)).mono' (hw.aestronglyMeasurable.mul
      hsm.aestronglyMeasurable) (Eventually.of_forall fun W ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 W) (hs0 W))]
    exact mul_le_mul_of_nonneg_left (shiftSq_le hf hf2 W) (hw0 W)
  have hws' : Integrable (fun W ↦ w (V * W) * s (V * W)) μ :=
    (measurePreserving_mul_left μ V).integrable_comp_of_integrable hws
  set b := μ.real B with hb
  have hle : ∀ W, B.indicator (fun _ ↦ s V) W ≤
      2 * (b / c) * (w (V * W) * s (V * W)) + 2 * (b / c) * (w W * s W) := fun W ↦ by
    by_cases hW : W ∈ B
    · rw [Set.indicator_of_mem hW]
      have e1 : ∀ Z, c ≤ w Z * b → s Z ≤ b / c * (w Z * s Z) := fun Z hZ ↦ by
        have := mul_le_mul_of_nonneg_right hZ (hs0 Z)
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]
        linarith
      have e2 := e1 _ (h2 V hV W hW)
      have e3 := e1 _ (h1 W hW)
      have e4 := shiftSq_le_mul hf hf2 V W
      linarith
    · rw [Set.indicator_of_notMem hW]
      have := hw0 W; have := hw0 (V * W); have := hs0 W; have := hs0 (V * W)
      positivity
  have h3 := integral_mono ((integrable_const (s V)).indicator hB)
    ((hws'.const_mul (2 * (b / c))).add (hws.const_mul (2 * (b / c)))) hle
  rw [integral_indicator_const _ hB] at h3
  have h4 : ∫ W, (2 * (b / c) * (w (V * W) * s (V * W)) + 2 * (b / c) * (w W * s W)) ∂μ =
      4 * (b / c) * ∫ W, w W * s W ∂μ := by
    rw [integral_add (hws'.const_mul _) (hws.const_mul _), integral_const_mul, integral_const_mul,
      integral_mul_left_eq_self (fun W ↦ w W * s W) V]
    ring
  have h5 : b * s V ≤ 4 * (b / c) * ∫ W, w W * s W ∂μ := by
    rw [← h4]; exact h3
  refine le_of_mul_le_mul_left (h5.trans_eq ?_) hμB
  ring

end LGT.TransferMatrix

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.KernelCoupling
import LGTLean.Net.VariableRates
import Mathlib.MeasureTheory.Measure.Count

/-!
# Mean products for finitely many values

On a finite set `X` with the uniform measure (`LGT.uniform`) the mean product of a function with a
new value of a variable (`LGT.updateGain`) is a sum with the average `LGT.VariableRates.mean`.

* `LGT.toReal_updateGain`, `LGT.toReal_setLIntegral_sq`: the integrals as sums.
* `LGT.VariableRates.IsTop.sum_mul_op_le`: **the eigenvalue with a positive eigenvector bounds the
  quadratic form of the operator.**
-/

open MeasureTheory Function Finset
open scoped ENNReal

noncomputable section

namespace LGT

namespace VariableRates.IsTop

variable {E X : Type*} [Fintype E] [DecidableEq E] [Fintype X] [Nonempty X] {z : E → ℝ}
  {U φ : (E → X) → ℝ} {l : ℝ}

/-- **The quadratic form is at most the eigenvalue** with a positive eigenvector. -/
theorem sum_mul_op_le (hφ : IsTop z U l φ) (hz : ∀ e, 0 ≤ z e)
    (f : (E → X) → ℝ) : ∑ x, f x * op z U f x ≤ l * ∑ x, f x ^ 2 := by
  have hq : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  set w : (E → X) → ℝ := fun x ↦ f x ^ 2 / φ x with hw
  have hamgm : ∀ x y, f x * f y ≤ (w x * φ y + φ x * w y) / 2 := fun x y ↦ by
    have h1 := hφ.pos x
    have h2 := hφ.pos y
    have h3 : (w x * φ y + φ x * w y) / 2 - f x * f y =
        (f x * φ y - f y * φ x) ^ 2 / (2 * (φ x * φ y)) := by
      rw [hw]; field_simp; ring
    have h4 : 0 ≤ (f x * φ y - f y * φ x) ^ 2 / (2 * (φ x * φ y)) := by positivity
    linarith
  have hmean : ∀ e, ∑ x, f x * mean e f x ≤ ∑ x, w x * mean e φ x := fun e ↦ by
    have h1 : ∀ x, f x * mean e f x ≤ (w x * mean e φ x + φ x * mean e w x) / 2 := fun x ↦ by
      simp only [mean]
      have h3 : (Fintype.card X : ℝ)⁻¹ * ∑ g, f x * f (update x e g) ≤ (Fintype.card X : ℝ)⁻¹ *
          ∑ g, (w x * φ (update x e g) + φ x * w (update x e g)) / 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun g _ ↦ hamgm _ _) (by positivity)
      rw [← mul_sum, ← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum] at h3
      linarith
    refine (sum_le_sum fun x _ ↦ h1 x).trans (le_of_eq ?_)
    have h2 := sum_mul_mean (G := X) e φ w
    rw [← sum_div, sum_add_distrib, h2]
    ring
  have h1 : ∀ g : (E → X) → ℝ, ∀ u : (E → X) → ℝ, ∑ x, u x * op z U g x =
      ∑ e, z e * ∑ x, u x * mean e g x + ∑ x, U x * (u x * g x) := fun g u ↦ by
    simp only [op, mul_add, sum_add_distrib, mul_sum]
    rw [sum_comm]
    exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)
      (sum_congr rfl fun _ _ ↦ by ring)
  have h2 : ∀ x, w x * φ x = f x * f x := fun x ↦ by
    have := (hφ.pos x).ne'
    rw [hw]; field_simp
  calc _ = _ := h1 f f
    _ ≤ ∑ e, z e * ∑ x, w x * mean e φ x + ∑ x, U x * (w x * φ x) := by
        simp only [h2]
        exact add_le_add_left (sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (hmean e) (hz e)) _
    _ = ∑ x, w x * op z U φ x := (h1 φ w).symm
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [hφ.op_eq, mul_left_comm, h2, sq]

end VariableRates.IsTop

/-- **The uniform measure** on a finite set. -/
def uniform (X : Type*) [Fintype X] [MeasurableSpace X] : Measure X :=
  (Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count

variable {I X : Type*} [Fintype I] [Fintype X] [Nonempty X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X]

instance : IsProbabilityMeasure (uniform X) := ⟨by
  rw [uniform, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)⟩

omit [Nonempty X] in
theorem uniform_singleton (x : X) : uniform X {x} = (Fintype.card X : ℝ≥0∞)⁻¹ := by
  rw [uniform, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

omit [Nonempty X] in
theorem uniform_apply (p : X → Prop) [DecidablePred p] :
    uniform X {x | p x} = (Fintype.card X : ℝ≥0∞)⁻¹ * #(univ.filter p) := by
  rw [uniform, smul_apply, smul_eq_mul, Measure.count_apply MeasurableSet.of_discrete,
    Set.encard_eq_coe_toFinset_card]
  congr 3
  simp

omit [Nonempty X] in
theorem lintegral_uniform (u : X → ℝ≥0∞) :
    ∫⁻ x, u x ∂uniform X = (Fintype.card X : ℝ≥0∞)⁻¹ * ∑ x, u x := by
  rw [lintegral_fintype, mul_comm, sum_mul]
  exact sum_congr rfl fun x _ ↦ by rw [uniform_singleton]

theorem lintegral_pi_uniform [DecidableEq I] (u : (I → X) → ℝ≥0∞) :
    ∫⁻ x, u x ∂(Measure.pi fun _ ↦ uniform X) =
      ((Fintype.card X : ℝ≥0∞)⁻¹) ^ Fintype.card I * ∑ x, u x := by
  rw [lintegral_fintype, mul_comm, sum_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Measure.pi_singleton]
  simp only [uniform_singleton, prod_const, card_univ]

variable (I X) in
/-- The weight of a configuration. -/
def configWeight : ℝ := ((Fintype.card X : ℝ)⁻¹) ^ Fintype.card I

omit [MeasurableSpace X] [DiscreteMeasurableSpace X] in
theorem configWeight_pos : 0 < configWeight I X := by
  have : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  unfold configWeight; positivity

theorem toReal_lintegral_pi [DecidableEq I] {u : (I → X) → ℝ} (hu : ∀ x, 0 ≤ u x) :
    (∫⁻ x, ENNReal.ofReal (u x) ∂(Measure.pi fun _ ↦ uniform X)).toReal =
      configWeight I X * ∑ x, u x := by
  rw [lintegral_pi_uniform, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hu x,
    ENNReal.toReal_ofReal (sum_nonneg fun x _ ↦ hu x)]
  rfl

variable [DecidableEq I] {f : (I → X) → ℝ}

theorem toReal_lintegral_sq (hf : ∀ x, 0 ≤ f x) :
    (∫⁻ x, ENNReal.ofReal (f x) ^ 2 ∂(Measure.pi fun _ ↦ uniform X)).toReal =
      configWeight I X * ∑ x, f x ^ 2 := by
  rw [← toReal_lintegral_pi fun x ↦ sq_nonneg (f x)]
  simp only [ENNReal.ofReal_pow (hf _)]

theorem toReal_setLIntegral_sq (hf : ∀ x, 0 ≤ f x) (S : Set (I → X)) [DecidablePred (· ∈ S)] :
    (∫⁻ x in S, ENNReal.ofReal (f x) ^ 2 ∂(Measure.pi fun _ ↦ uniform X)).toReal =
      configWeight I X * ∑ x, if x ∈ S then f x ^ 2 else 0 := by
  rw [← toReal_lintegral_pi fun x ↦ by split_ifs; exacts [sq_nonneg _, le_rfl],
    ← lintegral_indicator MeasurableSet.of_discrete]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  by_cases h : x ∈ S
  · rw [Set.indicator_of_mem h, ite_eq_left h, ENNReal.ofReal_pow (hf _)]
  · rw [Set.indicator_of_notMem h, ite_eq_right h, ENNReal.ofReal_zero]

theorem toReal_updateGain (hf : ∀ x, 0 ≤ f x) (i : I) :
    (updateGain (uniform X) i fun x ↦ ENNReal.ofReal (f x)).toReal =
      configWeight I X * ∑ x, f x * VariableRates.mean i f x := by
  have hq : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∀ x, 0 ≤ VariableRates.mean i f x := fun x ↦
    mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ hf _)
  rw [← toReal_lintegral_pi fun x ↦ mul_nonneg (hf x) (h1 x), updateGain]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [lintegral_uniform, ← mul_sum, ENNReal.ofReal_mul (hf x), VariableRates.mean,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hq, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hf _, mul_left_comm]

end LGT

end

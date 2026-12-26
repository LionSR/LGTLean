/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Convolution powers of a positive function on a finite group

Let `G` be a finite group and `w : G → ℝ` a function with average one and `w ≥ c`. With the
normalized convolution `(w * h)(g) = |G|⁻¹ ∑ x, w x h(x⁻¹ g)`, the powers of `w` converge to the
constant function one exponentially and uniformly on the group:
```
|w^{*(n+1)}(g) - 1| ≤ (1 - c)^n max |w - 1|.
```
No commutativity and no invariance of `w` under conjugation or inversion is assumed.

In two space-time dimensions `w` is the Boltzmann factor of a plaquette, and the integration over
the links inside a rectangle gives a convolution power with one factor for each plaquette, which is
Migdal's recursion (`LGTLean/Gauge/RectangleIntegration.lean`).

This file mentions no gauge theory and belongs in QICLean.

Source: A. A. Migdal, *Recursion equations in gauge field theories*, Sov. Phys. JETP 42 (1975)
413; the bound is Doeblin's.

## Main statements

* `LGT.ConvolutionPower.abs_convPow_succ_sub_one_le` — convergence to the constant function.
* `LGT.ConvolutionPower.convPow_succ_mem_Icc` — bounds by the extreme values of `w`.
-/

open Finset

namespace LGT.ConvolutionPower

variable {G : Type*} [Fintype G]

/-- The average of a function over the group. -/
noncomputable def mean (h : G → ℝ) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ x, h x

theorem mean_const [Nonempty G] (r : ℝ) : mean (fun _ : G ↦ r) = r := by
  simp [mean]

theorem mean_sub (f h : G → ℝ) : mean (f - h) = mean f - mean h := by
  simp [mean, sum_sub_distrib, mul_sub]

theorem mean_mono {f h : G → ℝ} (hfh : ∀ g, f g ≤ h g) : mean f ≤ mean h :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun g _ ↦ hfh g) (by positivity)

variable [Group G]

/-- The convolution `|G|⁻¹ ∑ x, w x h(x⁻¹ g)` for the normalized counting measure. -/
noncomputable def conv (w h : G → ℝ) (g : G) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ x, w x * h (x⁻¹ * g)

/-- A convolution is an average of translates. -/
theorem conv_eq_mean (w h : G → ℝ) (g : G) : conv w h g = mean fun x ↦ w x * h (x⁻¹ * g) :=
  rfl

theorem mean_conv (w h : G → ℝ) : mean (conv w h) = mean w * mean h := by
  have key : ∀ x, ∑ g, w x * h (x⁻¹ * g) = w x * ∑ g, h g := fun x ↦ by
    rw [← mul_sum]
    exact congrArg _ (Equiv.sum_comp (Equiv.mulLeft x⁻¹) h)
  simp only [mean, conv, ← mul_sum]
  rw [sum_comm]
  simp only [key, ← sum_mul]
  ring

/-- Convolution with a function of average one and values at least `c` contracts the functions of
average zero by `1 - c` in the supremum norm. -/
theorem abs_conv_le {w h : G → ℝ} {c B : ℝ} (hw : ∀ g, c ≤ w g) (hmean : mean w = 1)
    (hh : mean h = 0) (hB : ∀ g, |h g| ≤ B) (g : G) : |conv w h g| ≤ (1 - c) * B := by
  have htrans : mean (fun x ↦ h (x⁻¹ * g)) = 0 := by
    rw [← hh, mean, mean]
    exact congrArg _ (Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulRight g)) h)
  have hsub : conv w h g = mean fun x ↦ (w x - c) * h (x⁻¹ * g) := by
    have h₁ : (fun x ↦ (w x - c) * h (x⁻¹ * g)) =
        (fun x ↦ w x * h (x⁻¹ * g)) - fun x ↦ c * h (x⁻¹ * g) := by
      funext x
      simp only [Pi.sub_apply, sub_mul]
    have h₂ : mean (fun x ↦ c * h (x⁻¹ * g)) = 0 := by
      rw [mean, ← mul_sum, mul_left_comm]
      exact (congrArg _ htrans).trans (mul_zero c)
    rw [h₁, mean_sub, h₂, sub_zero, conv_eq_mean]
  have habs : |mean fun x ↦ (w x - c) * h (x⁻¹ * g)| ≤ mean fun x ↦ (w x - c) * B := by
    rw [mean, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card G : ℝ)⁻¹)]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_))
      (by positivity)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hw x))]
    exact mul_le_mul_of_nonneg_left (hB _) (sub_nonneg.mpr (hw x))
  have hval : mean (fun x ↦ (w x - c) * B) = (1 - c) * B := by
    have h₃ : mean (fun x ↦ w x - c) = 1 - c := by
      rw [← hmean, ← mean_const (G := G) c, ← mean_sub, mean_const]
      rfl
    rw [← h₃, mean, mean, ← sum_mul, mul_assoc]
  rw [hsub]
  exact habs.trans hval.le

variable [DecidableEq G]

/-- The convolution powers of `w`. The power zero is the unit of the normalized convolution, `|G|`
times the indicator function of the identity. -/
noncomputable def convPow (w : G → ℝ) : ℕ → G → ℝ
  | 0 => fun g ↦ if g = 1 then (Fintype.card G : ℝ) else 0
  | n + 1 => conv w (convPow w n)

theorem convPow_succ (w : G → ℝ) (n : ℕ) : convPow w (n + 1) = conv w (convPow w n) :=
  rfl

theorem convPow_one (w : G → ℝ) : convPow w 1 = w := by
  funext g
  have h : ∀ x, w x * convPow w 0 (x⁻¹ * g) =
      if x = g then w g * (Fintype.card G : ℝ) else 0 := fun x ↦ by
    by_cases hx : x = g
    · simp [convPow, hx]
    · simp [convPow, hx, inv_mul_eq_one]
  rw [convPow_succ, conv, sum_congr rfl fun x _ ↦ h x, sum_ite_eq' univ g]
  have hc : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [field]

theorem mean_convPow (w : G → ℝ) (n : ℕ) : mean (convPow w n) = mean w ^ n := by
  induction n with
  | zero => simp [mean, convPow]
  | succ n ih => rw [convPow_succ, mean_conv, ih, pow_succ']

theorem convPow_nonneg {w : G → ℝ} (hw : ∀ g, 0 ≤ w g) (n : ℕ) (g : G) : 0 ≤ convPow w n g := by
  induction n generalizing g with
  | zero =>
    simp only [convPow]
    split_ifs <;> positivity
  | succ n ih => exact mul_nonneg (by positivity) (sum_nonneg fun x _ ↦ mul_nonneg (hw x) (ih _))

/-- **The convolution powers of a function between `α ≥ 0` and `β`**, divided by the powers of its
mean value, are between `α` and `β`. -/
theorem convPow_succ_mem_Icc {w : G → ℝ} {α β : ℝ} (hα : 0 ≤ α) (hw : ∀ g, α ≤ w g ∧ w g ≤ β)
    (n : ℕ) (g : G) : convPow w (n + 1) g ∈ Set.Icc (α * mean w ^ n) (β * mean w ^ n) := by
  have h0 := convPow_nonneg (fun g ↦ hα.trans (hw g).1) n
  have key : ∀ r : ℝ, mean (fun x ↦ r * convPow w n (x⁻¹ * g)) = r * mean w ^ n := fun r ↦ by
    rw [← mean_convPow, mean, mean, ← mul_sum, mul_left_comm]
    exact congrArg (fun t ↦ r * ((Fintype.card G : ℝ)⁻¹ * t))
      (Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulRight g)) (convPow w n))
  rw [convPow_succ, conv_eq_mean, ← key, ← key]
  exact ⟨mean_mono fun x ↦ mul_le_mul_of_nonneg_right (hw x).1 (h0 _),
    mean_mono fun x ↦ mul_le_mul_of_nonneg_right (hw x).2 (h0 _)⟩

/-- **Convergence of convolution powers.** If `w` has average one, `w ≥ c` and `|w - 1| ≤ M`, then
`|w^{*(n+1)} - 1| ≤ (1 - c)^n M` at every point of the group. -/
theorem abs_convPow_succ_sub_one_le {w : G → ℝ} {c M : ℝ} (hw : ∀ g, c ≤ w g)
    (hmean : mean w = 1) (hM : ∀ g, |w g - 1| ≤ M) (n : ℕ) (g : G) :
    |convPow w (n + 1) g - 1| ≤ (1 - c) ^ n * M := by
  induction n generalizing g with
  | zero => simpa [convPow_one] using hM g
  | succ n ih =>
    have hz : mean (fun g ↦ convPow w (n + 1) g - 1) = 0 := by
      have := mean_sub (convPow w (n + 1)) fun _ ↦ 1
      rw [mean_convPow, hmean, one_pow, mean_const, sub_self] at this
      exact this
    have h := abs_conv_le hw hmean hz ih g
    have hs : conv w (fun g ↦ convPow w (n + 1) g - 1) g = convPow w (n + 1 + 1) g - 1 := by
      have h₁ : (fun x ↦ w x * (convPow w (n + 1) (x⁻¹ * g) - 1)) =
          (fun x ↦ w x * convPow w (n + 1) (x⁻¹ * g)) - w := by
        funext x
        simp only [Pi.sub_apply, mul_sub, mul_one]
      rw [conv_eq_mean, h₁, mean_sub, hmean, convPow_succ w (n + 1), conv_eq_mean]
    rw [hs] at h
    rwa [pow_succ', mul_assoc]

omit [DecidableEq G] in
theorem conv_assoc (f h k : G → ℝ) : conv (conv f h) k = conv f (conv h k) := by
  funext g
  have h₁ : ∀ x, conv f h x * k (x⁻¹ * g) =
      ∑ y, (Fintype.card G : ℝ)⁻¹ * (f y * (h (y⁻¹ * x) * k (x⁻¹ * g))) := fun x ↦ by
    rw [conv, mul_assoc, sum_mul, mul_sum]
    exact sum_congr rfl fun y _ ↦ by ring
  have h₂ : ∀ y, ∑ x, (Fintype.card G : ℝ)⁻¹ * (f y * (h (y⁻¹ * x) * k (x⁻¹ * g))) =
      f y * conv h k (y⁻¹ * g) := fun y ↦ by
    rw [conv, ← Equiv.sum_comp (Equiv.mulLeft y), mul_sum, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, mul_inv_rev, mul_assoc]
    ring
  rw [conv, conv, sum_congr rfl fun x _ ↦ h₁ x, sum_comm, sum_congr rfl fun y _ ↦ h₂ y]

/-- The power zero is a left unit. -/
theorem conv_convPow_zero (w h : G → ℝ) : conv (convPow w 0) h = h := by
  funext g
  have hc : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [conv, convPow, hc]

theorem conv_convPow (w : G → ℝ) (m n : ℕ) :
    conv (convPow w m) (convPow w n) = convPow w (m + n) := by
  induction m with
  | zero => rw [conv_convPow_zero, Nat.zero_add]
  | succ m ih => rw [convPow_succ, conv_assoc, ih, Nat.add_right_comm, convPow_succ]

/-- A convolution power of a convolution power. -/
theorem convPow_convPow (w : G → ℝ) (m n : ℕ) : convPow (convPow w m) n = convPow w (m * n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [convPow_succ, ih, conv_convPow, Nat.mul_succ, Nat.add_comm]

theorem convPow_const_mul (w : G → ℝ) (κ : ℝ) (n : ℕ) (g : G) :
    convPow (fun x ↦ κ * w x) n g = κ ^ n * convPow w n g := by
  induction n generalizing g with
  | zero => simp [convPow]
  | succ n ih =>
    simp only [convPow_succ, conv, ih, mul_sum]
    exact sum_congr rfl fun x _ ↦ by ring

/-- The convolution powers of a class function are class functions. -/
theorem convPow_conj {w : G → ℝ} (hw : ∀ g h, w (h * g * h⁻¹) = w g) (n : ℕ) (g h : G) :
    convPow w n (h * g * h⁻¹) = convPow w n g := by
  induction n generalizing g with
  | zero => simp [convPow]
  | succ n ih =>
    rw [convPow_succ, conv, conv, ← Equiv.sum_comp (MulAut.conj h).toEquiv]
    refine congrArg _ (sum_congr rfl fun x _ ↦ ?_)
    have hx : (h * x * h⁻¹)⁻¹ * (h * g * h⁻¹) = h * (x⁻¹ * g) * h⁻¹ := by group
    simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply]
    rw [hw, hx, ih]

end LGT.ConvolutionPower

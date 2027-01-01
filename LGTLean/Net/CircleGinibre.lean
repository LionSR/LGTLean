/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CircleHeatKernel
import LGTLean.Net.Ginibre

/-!
# The cosine and the heat kernel of the circle in Ginibre's inequality

* `cos θ`, `e^{J cos θ}`, `J ≥ 0`, and the heat kernel `p_s(θ) = Σ_n e^{-s n²} e^{i n θ}` are
  admissible functions (`LGT.isGinibreFun_re`, `LGT.isGinibreFun_exp_re`,
  `LGT.isGinibreFun_circleHeat`).
* `e^{J cos θ}`, `J ≥ 0`, and `p_s` are admissible weights (`LGT.isGinibreWeight_exp_re`,
  `LGT.isGinibreWeight_circleHeat`).

The logarithm of `p_s` is not a combination of cosines with nonnegative coefficients. That `p_s` is
admissible follows from the identity (`LGT.circleHeat_mul_circleHeat`)

`p_s(x y) p_s(x y⁻¹) = p_{2s}(x²) p_{2s}(y²) + q_s(x) q_s(y)`,
`q_s(z) = Σ_a e^{-s (2a + 1)²/2} z^{2a + 1}`,

which is the sum over `n`, `m` in the order of `n + m` and `n - m`, two integers of the same parity.

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory Finset Filter
open scoped ComplexConjugate Topology

noncomputable section

namespace LGT

/-! ### Functions on the circle -/

theorem re_mul_inv (x y : Circle) :
    ((x * y⁻¹ : Circle) : ℂ).re = (x : ℂ).re * (y : ℂ).re + (x : ℂ).im * (y : ℂ).im := by
  rw [Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem re_mul (x y : Circle) :
    ((x * y : Circle) : ℂ).re = (x : ℂ).re * (y : ℂ).re - (x : ℂ).im * (y : ℂ).im := by
  rw [Circle.coe_mul, Complex.mul_re]

theorem isPosKernel_re : IsPosKernel fun x y : Circle ↦ (x : ℂ).re * (y : ℂ).re :=
  .self_mul fun x : Circle ↦ (x : ℂ).re

theorem isPosKernel_im : IsPosKernel fun x y : Circle ↦ (x : ℂ).im * (y : ℂ).im :=
  .self_mul fun x : Circle ↦ (x : ℂ).im

/-- The cosine. -/
theorem isGinibreFun_re : IsGinibreFun fun x : Circle ↦ (x : ℂ).re := by
  constructor
  · convert isPosKernel_im.smul zero_le_two using 3 with x y
    rw [re_mul_inv, re_mul]
    ring
  · convert isPosKernel_re.smul zero_le_two using 3 with x y
    rw [re_mul_inv, re_mul]
    ring

/-- The exponential of a cosine is a function of Ginibre's inequality. -/
theorem isGinibreFun_exp_re {J : ℝ} (hJ : 0 ≤ J) :
    IsGinibreFun fun x : Circle ↦ Real.exp (J * (x : ℂ).re) := by
  have hc := isPosKernel_re.smul hJ
  have hs := isPosKernel_im.smul hJ
  have e1 : ∀ x y : Circle, Real.exp (J * ((x * y⁻¹ : Circle) : ℂ).re) =
      Real.exp (J * ((x : ℂ).re * (y : ℂ).re)) * Real.exp (J * ((x : ℂ).im * (y : ℂ).im)) :=
    fun x y ↦ by rw [re_mul_inv, ← Real.exp_add, mul_add]
  have e2 : ∀ x y : Circle, Real.exp (J * ((x * y : Circle) : ℂ).re) =
      Real.exp (J * ((x : ℂ).re * (y : ℂ).re)) * Real.exp (-(J * ((x : ℂ).im * (y : ℂ).im))) :=
    fun x y ↦ by rw [re_mul, ← Real.exp_add, mul_sub, sub_eq_add_neg]
  constructor
  · convert (hc.exp.mul hs.sinh).smul zero_le_two using 3 with x y
    rw [e1, e2, Real.sinh_eq]
    ring
  · have h1 : IsPosKernel fun x y : Circle ↦ Real.cosh (J * ((x : ℂ).im * (y : ℂ).im)) :=
      .of_hasSum (K := fun n x y ↦ (((2 * n).factorial : ℝ)⁻¹) *
        (J * ((x : ℂ).im * (y : ℂ).im)) ^ (2 * n)) (fun n ↦ (hs.pow _).smul (by positivity))
        fun x y ↦ by
          have h2 := Real.hasSum_cosh (J * ((x : ℂ).im * (y : ℂ).im))
          simpa only [div_eq_inv_mul] using h2
    convert (hc.exp.mul h1).smul zero_le_two using 3 with x y
    rw [e1, e2, Real.cosh_eq]
    ring

/-- The exponential of a cosine is a weight of Ginibre's inequality. -/
theorem isGinibreWeight_exp_re {J : ℝ} (hJ : 0 ≤ J) :
    IsGinibreWeight fun x : Circle ↦ Real.exp (J * (x : ℂ).re) := by
  have h1 := ((isPosKernel_re.smul hJ).smul zero_le_two).exp
  rw [IsGinibreWeight]
  convert h1 using 3 with x y
  rw [← Real.exp_add, re_mul_inv, re_mul]
  congr 1
  ring

/-! ### The heat kernel -/

theorem hasSum_circleHeat_re {s : ℝ} (hs : 0 < s) (z : Circle) :
    HasSum (fun n : ℤ ↦ Real.exp (-(s * (n : ℝ) ^ 2)) * ((z ^ n : Circle) : ℂ).re)
      (circleHeat s z) := by
  have h := Complex.hasSum_re (hasSum_circleHeat hs z)
  rw [Complex.ofReal_re] at h
  convert h using 2 with n
  rw [Complex.re_ofReal_mul, Circle.coe_zpow]

/-- The heat kernel is a function of Ginibre's inequality. -/
theorem isGinibreFun_circleHeat {s : ℝ} (hs : 0 < s) : IsGinibreFun (circleHeat s) := by
  constructor
  · refine IsPosKernel.of_hasSum (K := fun (n : ℤ) (x y : Circle) ↦
      Real.exp (-(s * (n : ℝ) ^ 2)) * (((x ^ n * (y ^ n)⁻¹ : Circle) : ℂ).re -
        ((x ^ n * y ^ n : Circle) : ℂ).re)) (fun n ↦ ?_) fun x y ↦ ?_
    · exact (isGinibreFun_re.sub.comp fun x : Circle ↦ x ^ n).smul (Real.exp_pos _).le
    · have h := (hasSum_circleHeat_re hs (x * y⁻¹)).sub (hasSum_circleHeat_re hs (x * y))
      simpa only [mul_zpow, inv_zpow, ← mul_sub] using h
  · refine IsPosKernel.of_hasSum (K := fun (n : ℤ) (x y : Circle) ↦
      Real.exp (-(s * (n : ℝ) ^ 2)) * (((x ^ n * (y ^ n)⁻¹ : Circle) : ℂ).re +
        ((x ^ n * y ^ n : Circle) : ℂ).re)) (fun n ↦ ?_) fun x y ↦ ?_
    · exact (isGinibreFun_re.add.comp fun x : Circle ↦ x ^ n).smul (Real.exp_pos _).le
    · have h := (hasSum_circleHeat_re hs (x * y⁻¹)).add (hasSum_circleHeat_re hs (x * y))
      simpa only [mul_zpow, inv_zpow, ← mul_add] using h

/-- Pairs of integers by the parity of their sum. -/
def parityEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ :=
  Equiv.ofBijective (Sum.elim (fun p ↦ (p.1 + p.2, p.1 - p.2)) fun p ↦ (p.1 + p.2 + 1, p.1 - p.2))
    ⟨by
      rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨a', b'⟩ | ⟨a', b'⟩) h <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
      · obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by omega
        rfl
      · omega
      · omega
      · obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by omega
        rfl, by
      rintro ⟨n, m⟩
      rcases Int.emod_two_eq_zero_or_one (n + m) with h | h
      · exact ⟨.inl ((n + m) / 2, (n - m) / 2), Prod.ext (by simp only [Sum.elim_inl]; omega)
          (by simp only [Sum.elim_inl]; omega)⟩
      · exact ⟨.inr ((n + m - 1) / 2, (n - m - 1) / 2), Prod.ext
          (by simp only [Sum.elim_inr]; omega) (by simp only [Sum.elim_inr]; omega)⟩⟩

/-- The odd part of the heat kernel, `Σ_a e^{-s (2a + 1)²/2} z^{2a + 1}`. -/
def circleHeatOdd (s : ℝ) (z : Circle) : ℂ :=
  ∑' a : ℤ, (Real.exp (-(s * (2 * (a : ℝ) + 1) ^ 2 / 2)) : ℂ) * (z : ℂ) ^ (2 * a + 1)

theorem summable_circleHeatOdd {s : ℝ} (hs : 0 < s) (z : Circle) :
    Summable fun a : ℤ ↦ ‖(Real.exp (-(s * (2 * (a : ℝ) + 1) ^ 2 / 2)) : ℂ) *
      (z : ℂ) ^ (2 * a + 1)‖ := by
  have h1 : Function.Injective fun a : ℤ ↦ 2 * a + 1 := fun a b h ↦ by
    simp only at h
    omega
  have h2 := (summable_exp_int_sq (half_pos hs)).comp_injective h1
  refine h2.congr fun a ↦ ?_
  rw [norm_mul, norm_circle_zpow, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Function.comp_apply]
  congr 1
  push_cast
  ring

theorem conj_circleHeatOdd (s : ℝ) (z : Circle) :
    conj (circleHeatOdd s z) = circleHeatOdd s z := by
  rw [circleHeatOdd, Complex.conj_tsum, ← (Equiv.subLeft (-1 : ℤ)).tsum_eq]
  refine tsum_congr fun a ↦ ?_
  have h1 : conj ((z : ℂ) ^ (2 * (-1 - a) + 1)) = (z : ℂ) ^ (2 * a + 1) := by
    rw [← Circle.coe_zpow, ← Circle.coe_inv_eq_conj, ← zpow_neg, Circle.coe_zpow]
    congr 1
    ring
  rw [Equiv.subLeft_apply, map_mul, Complex.conj_ofReal, h1]
  congr 3
  push_cast
  ring

/-- **The product of two heat kernels** separates in the product and the quotient. -/
theorem circleHeat_mul_circleHeat {s : ℝ} (hs : 0 < s) (x y : Circle) :
    circleHeat s (x * y) * circleHeat s (x * y⁻¹) =
      circleHeat (2 * s) (x ^ (2 : ℤ)) * circleHeat (2 * s) (y ^ (2 : ℤ)) +
        (circleHeatOdd s x).re * (circleHeatOdd s y).re := by
  have hre : ∀ z, ((circleHeatOdd s z).re : ℂ) = circleHeatOdd s z := fun z ↦
    Complex.conj_eq_iff_re.1 (conj_circleHeatOdd s z)
  have h2s : 0 < 2 * s := by linarith
  have hprod : ∀ {f g : ℤ → ℂ} {a b : ℂ}, Summable (fun n ↦ ‖f n‖) → Summable (fun n ↦ ‖g n‖) →
      HasSum f a → HasSum g b → HasSum (fun p : ℤ × ℤ ↦ f p.1 * g p.2) (a * b) :=
    fun hf hg ha hb ↦ ha.mul hb (summable_mul_of_summable_norm hf hg)
  have h1 := hprod (summable_norm_circleHeat hs (x * y)) (summable_norm_circleHeat hs (x * y⁻¹))
    (hasSum_circleHeat hs (x * y)) (hasSum_circleHeat hs (x * y⁻¹))
  have h2 := hprod (summable_norm_circleHeat h2s (x ^ (2 : ℤ)))
    (summable_norm_circleHeat h2s (y ^ (2 : ℤ))) (hasSum_circleHeat h2s _)
    (hasSum_circleHeat h2s _)
  have h3 := hprod (summable_circleHeatOdd hs x) (summable_circleHeatOdd hs y)
    (summable_circleHeatOdd hs x).of_norm.hasSum (summable_circleHeatOdd hs y).of_norm.hasSum
  rw [← parityEquiv.hasSum_iff] at h1
  have hx := Circle.coe_ne_zero x
  have hy := Circle.coe_ne_zero y
  have hexp : ∀ r r' t t' : ℝ, r + r' = t + t' →
      (Real.exp r : ℂ) * Real.exp r' = (Real.exp t : ℂ) * Real.exp t' := fun r r' t t' h ↦ by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add, h]
  have hpow : ∀ n m : ℤ, ((x * y : Circle) : ℂ) ^ n * ((x * y⁻¹ : Circle) : ℂ) ^ m =
      (x : ℂ) ^ (n + m) * (y : ℂ) ^ (n - m) := fun n m ↦ by
    rw [Circle.coe_mul, Circle.coe_mul, Circle.coe_inv, mul_zpow, mul_zpow, inv_zpow, ← zpow_neg,
      zpow_add₀ hx, sub_eq_add_neg, zpow_add₀ hy]
    ring
  have h4 := h1.unique (HasSum.sum (a := (circleHeat (2 * s) (x ^ (2 : ℤ)) : ℂ) *
      circleHeat (2 * s) (y ^ (2 : ℤ))) (b := circleHeatOdd s x * circleHeatOdd s y)
    (hasSum_of_eq (fun p ↦ ?_) h2) (hasSum_of_eq (fun p ↦ ?_) h3))
  · rw [← hre x, ← hre y] at h4
    exact_mod_cast h4
  · obtain ⟨a, b⟩ := p
    change (Real.exp (-(s * ((a + b : ℤ) : ℝ) ^ 2)) : ℂ) * ((x * y : Circle) : ℂ) ^ (a + b) *
      ((Real.exp (-(s * ((a - b : ℤ) : ℝ) ^ 2)) : ℂ) * ((x * y⁻¹ : Circle) : ℂ) ^ (a - b)) =
      (Real.exp (-(2 * s * (a : ℝ) ^ 2)) : ℂ) * ((x ^ (2 : ℤ) : Circle) : ℂ) ^ a *
        ((Real.exp (-(2 * s * (b : ℝ) ^ 2)) : ℂ) * ((y ^ (2 : ℤ) : Circle) : ℂ) ^ b)
    have h5 := hexp (-(s * ((a + b : ℤ) : ℝ) ^ 2)) (-(s * ((a - b : ℤ) : ℝ) ^ 2))
      (-(2 * s * (a : ℝ) ^ 2)) (-(2 * s * (b : ℝ) ^ 2)) (by push_cast; ring)
    have h6 := hpow (a + b) (a - b)
    rw [show a + b + (a - b) = 2 * a by ring, show a + b - (a - b) = 2 * b by ring] at h6
    rw [mul_mul_mul_comm, h5, h6, Circle.coe_zpow, Circle.coe_zpow, ← zpow_mul, ← zpow_mul]
    ring
  · obtain ⟨a, b⟩ := p
    change (Real.exp (-(s * ((a + b + 1 : ℤ) : ℝ) ^ 2)) : ℂ) *
      ((x * y : Circle) : ℂ) ^ (a + b + 1) *
      ((Real.exp (-(s * ((a - b : ℤ) : ℝ) ^ 2)) : ℂ) * ((x * y⁻¹ : Circle) : ℂ) ^ (a - b)) =
      (Real.exp (-(s * (2 * (a : ℝ) + 1) ^ 2 / 2)) : ℂ) * (x : ℂ) ^ (2 * a + 1) *
        ((Real.exp (-(s * (2 * (b : ℝ) + 1) ^ 2 / 2)) : ℂ) * (y : ℂ) ^ (2 * b + 1))
    have h5 := hexp (-(s * ((a + b + 1 : ℤ) : ℝ) ^ 2)) (-(s * ((a - b : ℤ) : ℝ) ^ 2))
      (-(s * (2 * (a : ℝ) + 1) ^ 2 / 2)) (-(s * (2 * (b : ℝ) + 1) ^ 2 / 2)) (by push_cast; ring)
    have h6 := hpow (a + b + 1) (a - b)
    rw [show a + b + 1 + (a - b) = 2 * a + 1 by ring,
      show a + b + 1 - (a - b) = 2 * b + 1 by ring] at h6
    rw [mul_mul_mul_comm, h5, h6]
    ring

/-- **The heat kernel is a weight of Ginibre's inequality.** -/
theorem isGinibreWeight_circleHeat {s : ℝ} (hs : 0 < s) : IsGinibreWeight (circleHeat s) := by
  rw [IsGinibreWeight]
  simp only [circleHeat_mul_circleHeat hs]
  exact (IsPosKernel.self_mul fun x : Circle ↦ circleHeat (2 * s) (x ^ (2 : ℤ))).add
    (.self_mul fun x ↦ (circleHeatOdd s x).re)

end LGT

end

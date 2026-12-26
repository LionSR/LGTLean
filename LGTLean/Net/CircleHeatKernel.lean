/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PhaseReflection
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Group.Circle

/-!
# The heat kernel of the circle

`p_s(z) = Σ_{n ∈ ℤ} e^{-s n²} z^n` for `z ∈ U(1)` and `s > 0` (`LGT.circleHeat`).

* `p_s ≥ 0` (`LGT.circleHeat_nonneg`), by the Poisson summation formula.
* `∫ p_s(b ū) u^j du = e^{-s j²} b^j` (`LGT.integral_circleHeat_mul_zpow`).
* **`p_s(x ȳ)` is a kernel of heat type** for the phase `x`, with `Λ = e^{2s}`
  (`LGT.isPhaseKernel_circleHeat`): with the square root `p_{s/2}`,
  `e^s ∫ p_{s/2}(x ū) p_{s/2}(y ū) u² du = x y p_s(x ȳ)`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace LGT

/-- **The heat kernel of the circle**, `p_s(z) = Σ_n e^{-s n²} z^n`. -/
def circleHeat (s : ℝ) (z : Circle) : ℝ :=
  (∑' n : ℤ, (Real.exp (-(s * n ^ 2)) : ℂ) * (z : ℂ) ^ n).re

theorem hasSum_of_eq {ι : Type*} {f g : ι → ℂ} {a : ℂ} (h : ∀ n, f n = g n) (hg : HasSum g a) :
    HasSum f a := (funext h : f = g) ▸ hg

theorem summable_exp_int_sq {s : ℝ} (hs : 0 < s) :
    Summable fun n : ℤ ↦ Real.exp (-(s * (n : ℝ) ^ 2)) := by
  have h1 : Summable fun n : ℕ ↦ Real.exp (-(s * (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_)
      (Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos hs))
    refine Real.exp_le_exp.2 ?_
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow two_ne_zero n
    nlinarith
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using h1
  · simpa using h1

theorem continuous_circle_zpow (n : ℤ) : Continuous fun z : Circle ↦ (z : ℂ) ^ n := by
  have h : Continuous fun z : Circle ↦ ((z ^ n : Circle) : ℂ) :=
    continuous_subtypeVal.comp (continuous_zpow n)
  exact h.congr fun z ↦ Circle.coe_zpow z n

theorem norm_circle_zpow (z : Circle) (n : ℤ) : ‖(z : ℂ) ^ n‖ = 1 := by
  rw [norm_zpow, Circle.norm_coe, one_zpow]

theorem summable_norm_circleHeat {s : ℝ} (hs : 0 < s) (z : Circle) :
    Summable fun n : ℤ ↦ ‖(Real.exp (-(s * (n : ℝ) ^ 2)) : ℂ) * (z : ℂ) ^ n‖ := by
  refine (summable_exp_int_sq hs).congr fun n ↦ ?_
  rw [norm_mul, norm_circle_zpow, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- **The Poisson summation formula** gives a nonnegative value. -/
theorem exists_tsum_circle_eq {s : ℝ} (hs : 0 < s) (z : Circle) :
    ∃ r : ℝ, 0 ≤ r ∧ ∑' n : ℤ, (Real.exp (-(s * (n : ℝ) ^ 2)) : ℂ) * (z : ℂ) ^ n = r := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  have hπ := Real.pi_pos
  have hπ' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hπ.ne'
  obtain ⟨a, ha0, rfl⟩ : ∃ a : ℝ, 0 < a ∧ s = Real.pi * a :=
    ⟨s / Real.pi, div_pos hs hπ, (mul_div_cancel₀ _ hπ.ne').symm⟩
  have h1 := Complex.tsum_exp_neg_quadratic (a := (a : ℂ)) (by simpa using ha0)
    ((θ : ℂ) * Complex.I / (2 * Real.pi))
  have h2 : ∀ n : ℤ, (Real.exp (-(Real.pi * a * (n : ℝ) ^ 2)) : ℂ) *
      ((Circle.exp θ : Circle) : ℂ) ^ n =
      Complex.exp (-Real.pi * a * n ^ 2 + 2 * Real.pi * (θ * Complex.I / (2 * Real.pi)) * n) :=
    fun n ↦ by
      have h3 : 2 * (Real.pi : ℂ) * (θ * Complex.I / (2 * Real.pi)) = θ * Complex.I := by
        field_simp
      rw [Circle.coe_exp, ← Complex.exp_intCast_mul, Complex.ofReal_exp, ← Complex.exp_add, h3]
      congr 1
      push_cast
      ring
  have h4 : ∀ n : ℤ, Complex.exp (-Real.pi / a * (n + Complex.I * (θ * Complex.I /
      (2 * Real.pi))) ^ 2) = (Real.exp (-Real.pi / a * (n - θ / (2 * Real.pi)) ^ 2) : ℂ) :=
    fun n ↦ by
      have h3 : Complex.I * (θ * Complex.I / (2 * Real.pi)) = -(θ / (2 * Real.pi)) := by
        linear_combination (θ / (2 * Real.pi) : ℂ) * Complex.I_mul_I
      rw [h3, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
  have h5 : (a : ℂ) ^ (1 / 2 : ℂ) = ((a ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow ha0.le]
    norm_num
  refine ⟨1 / a ^ (1 / 2 : ℝ) * ∑' n : ℤ, Real.exp (-Real.pi / a * (n - θ / (2 * Real.pi)) ^ 2),
    mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ (Real.exp_pos _).le), ?_⟩
  rw [tsum_congr h2, h1, tsum_congr h4, h5, ← Complex.ofReal_tsum, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_one]

theorem ofReal_circleHeat {s : ℝ} (hs : 0 < s) (z : Circle) :
    (circleHeat s z : ℂ) = ∑' n : ℤ, (Real.exp (-(s * (n : ℝ) ^ 2)) : ℂ) * (z : ℂ) ^ n := by
  obtain ⟨r, -, h⟩ := exists_tsum_circle_eq hs z
  rw [circleHeat, h, Complex.ofReal_re]

theorem hasSum_circleHeat {s : ℝ} (hs : 0 < s) (z : Circle) :
    HasSum (fun n : ℤ ↦ (Real.exp (-(s * (n : ℝ) ^ 2)) : ℂ) * (z : ℂ) ^ n) (circleHeat s z) := by
  rw [ofReal_circleHeat hs]
  exact (summable_norm_circleHeat hs z).of_norm.hasSum

theorem circleHeat_nonneg {s : ℝ} (hs : 0 < s) (z : Circle) : 0 ≤ circleHeat s z := by
  obtain ⟨r, hr, h⟩ := exists_tsum_circle_eq hs z
  rwa [circleHeat, h, Complex.ofReal_re]

theorem continuous_circleHeat {s : ℝ} (hs : 0 < s) : Continuous (circleHeat s) := by
  refine Complex.continuous_re.comp (continuous_tsum (fun n ↦ ?_) (summable_exp_int_sq hs)
    fun n z ↦ ?_)
  · exact continuous_const.mul (continuous_circle_zpow n)
  · rw [norm_mul, norm_circle_zpow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]

variable {μ : Measure Circle} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem integral_circle_zpow (n : ℤ) :
    ∫ z : Circle, (z : ℂ) ^ n ∂μ = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    simp
  · set w := Circle.exp (Real.pi / n) with hw
    have h1 : (w : ℂ) ^ n = -1 := by
      rw [hw, Circle.coe_exp, ← Complex.exp_intCast_mul]
      have h2 : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
      push_cast
      rw [show (n : ℂ) * (Real.pi / n * Complex.I) = Real.pi * Complex.I by field_simp,
        Complex.exp_pi_mul_I]
    have h3 := integral_mul_left_eq_self (μ := μ) (fun z : Circle ↦ (z : ℂ) ^ n) w
    simp only [Circle.coe_mul, mul_zpow, h1, neg_one_mul, integral_neg] at h3
    exact self_eq_neg.1 h3.symm

omit [μ.IsMulLeftInvariant] in
/-- The integral of the heat kernel with a function, term by term. -/
theorem hasSum_integral_circleHeat {s : ℝ} (hs : 0 < s) {f : Circle → ℂ} (hf : Continuous f)
    (a : Circle) : HasSum (fun n : ℤ ↦ (Real.exp (-(s * (n : ℝ) ^ 2)) : ℂ) * (a : ℂ) ^ n *
      ∫ u : Circle, f u * (u : ℂ) ^ (-n) ∂μ) (∫ u, (circleHeat s (a * u⁻¹) : ℂ) * f u ∂μ) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hterm : ∀ (n : ℤ) (u : Circle), (Real.exp (-(s * (n : ℝ) ^ 2)) : ℂ) *
      ((a * u⁻¹ : Circle) : ℂ) ^ n * f u =
        (Real.exp (-(s * (n : ℝ) ^ 2)) : ℂ) * (a : ℂ) ^ n * (f u * (u : ℂ) ^ (-n)) := fun n u ↦ by
    rw [Circle.coe_mul, Circle.coe_inv, mul_zpow, inv_zpow, zpow_neg]
    ring
  have hz : ∀ n : ℤ, Continuous fun u : Circle ↦ (u : ℂ) ^ n := continuous_circle_zpow
  have h1 := hasSum_integral_of_dominated_convergence (μ := μ)
    (F := fun (n : ℤ) (u : Circle) ↦ (Real.exp (-(s * (n : ℝ) ^ 2)) : ℂ) *
      ((a * u⁻¹ : Circle) : ℂ) ^ n * f u) (f := fun u ↦ (circleHeat s (a * u⁻¹) : ℂ) * f u)
    (fun n _ ↦ Real.exp (-(s * (n : ℝ) ^ 2)) * C) (fun n ↦ by
      simp only [hterm]
      exact (continuous_const.mul (hf.mul (hz _))).aestronglyMeasurable)
    (fun n ↦ .of_forall fun u ↦ by
      rw [norm_mul, norm_mul, norm_circle_zpow, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hC u (Set.mem_univ u)) (Real.exp_pos _).le)
    (.of_forall fun u ↦ (summable_exp_int_sq hs).mul_right C) (integrable_const _)
    (.of_forall fun u ↦ (hasSum_circleHeat hs (a * u⁻¹)).mul_right (f u))
  simp only [hterm, integral_const_mul] at h1
  exact h1

/-- **The Fourier coefficients of the heat kernel.** -/
theorem integral_circleHeat_mul_zpow {s : ℝ} (hs : 0 < s) (b : Circle) (j : ℤ) :
    ∫ u, (circleHeat s (b * u⁻¹) : ℂ) * (u : ℂ) ^ j ∂μ =
      (Real.exp (-(s * (j : ℝ) ^ 2)) : ℂ) * (b : ℂ) ^ j := by
  have hz : Continuous fun u : Circle ↦ (u : ℂ) ^ j :=
    continuous_circle_zpow j
  refine (hasSum_integral_circleHeat hs hz b).unique ?_
  have h1 : ∀ n : ℤ, ∫ u : Circle, (u : ℂ) ^ j * (u : ℂ) ^ (-n) ∂μ = if n = j then 1 else 0 :=
    fun n ↦ by
      simp only [← zpow_add₀ (Circle.coe_ne_zero _)]
      rw [integral_circle_zpow]
      exact if_congr (by omega) rfl rfl
  simp only [h1, mul_ite, mul_one, mul_zero]
  have h2 := hasSum_single (f := fun n : ℤ ↦ if n = j then
    (Real.exp (-(s * (n : ℝ) ^ 2)) : ℂ) * (b : ℂ) ^ n else 0) j fun n hn ↦ ite_eq_right hn
  rwa [ite_eq_left rfl] at h2

/-- The convolution of two heat kernels with a power. -/
theorem hasSum_integral_circleHeat_mul {s : ℝ} (hs : 0 < s) (a b : Circle) (k : ℤ) :
    HasSum (fun n : ℤ ↦ (Real.exp (-(s * (n : ℝ) ^ 2)) : ℂ) * (a : ℂ) ^ n *
      ((Real.exp (-(s * ((k - n : ℤ) : ℝ) ^ 2)) : ℂ) * (b : ℂ) ^ (k - n)))
      (∫ u, ((circleHeat s (a * u⁻¹) * circleHeat s (b * u⁻¹) : ℝ) : ℂ) * (u : ℂ) ^ k ∂μ) := by
  have hf : Continuous fun u : Circle ↦ (circleHeat s (b * u⁻¹) : ℂ) * (u : ℂ) ^ k :=
    (Complex.continuous_ofReal.comp ((continuous_circleHeat hs).comp
      (continuous_const.mul continuous_inv))).mul
        (continuous_circle_zpow k)
  have h1 := hasSum_integral_circleHeat (μ := μ) hs hf a
  have h2 : ∀ n : ℤ, ∫ u : Circle, (circleHeat s (b * u⁻¹) : ℂ) * (u : ℂ) ^ k * (u : ℂ) ^ (-n) ∂μ =
      (Real.exp (-(s * ((k - n : ℤ) : ℝ) ^ 2)) : ℂ) * (b : ℂ) ^ (k - n) := fun n ↦ by
    rw [← integral_circleHeat_mul_zpow (μ := μ) hs b (k - n)]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [mul_assoc, ← zpow_add₀ (Circle.coe_ne_zero u), sub_eq_add_neg]
  have h3 : ∫ u, ((circleHeat s (a * u⁻¹) * circleHeat s (b * u⁻¹) : ℝ) : ℂ) * (u : ℂ) ^ k ∂μ =
      ∫ u, (circleHeat s (a * u⁻¹) : ℂ) * ((circleHeat s (b * u⁻¹) : ℂ) * (u : ℂ) ^ k) ∂μ :=
    integral_congr_ae (.of_forall fun u ↦ by
      dsimp only
      rw [Complex.ofReal_mul, mul_assoc])
  rw [h3]
  exact hasSum_of_eq (fun n ↦ by rw [h2]) h1

/-- **The heat kernel of the circle is a kernel of heat type.** -/
theorem isPhaseKernel_circleHeat {s : ℝ} (hs : 0 < s) :
    IsPhaseKernel μ (fun x y ↦ circleHeat s (x * y⁻¹)) (fun x u ↦ circleHeat (s / 2) (x * u⁻¹))
      (fun x ↦ (x : ℂ)) (fun u ↦ (Real.exp s : ℂ) * (u : ℂ) ^ (2 : ℤ)) (Real.exp (2 * s)) := by
  have hs2 : 0 < s / 2 := half_pos hs
  have hc := continuous_circleHeat hs2
  have hexp : ∀ (n k : ℤ) (r : ℝ), -(s / 2 * (n : ℝ) ^ 2) + -(s / 2 * (k : ℝ) ^ 2) = r →
      (Real.exp (-(s / 2 * (n : ℝ) ^ 2)) : ℂ) * (Real.exp (-(s / 2 * (k : ℝ) ^ 2)) : ℂ) =
        (Real.exp r : ℂ) := fun n k r h ↦ by
    rw [← Complex.ofReal_mul, ← Real.exp_add, h]
  have hfac : ∀ x y : Circle, ∫ u, ((circleHeat (s / 2) (x * u⁻¹) *
      circleHeat (s / 2) (y * u⁻¹) : ℝ) : ℂ) ∂μ = circleHeat s (x * y⁻¹) := fun x y ↦ by
    have h1 := hasSum_integral_circleHeat_mul (μ := μ) hs2 x y 0
    simp only [zpow_zero, mul_one] at h1
    refine h1.unique (hasSum_of_eq (fun n ↦ ?_) (hasSum_circleHeat hs (x * y⁻¹)))
    rw [zero_sub, Circle.coe_mul, Circle.coe_inv, mul_zpow, inv_zpow, ← zpow_neg]
    linear_combination ((x : ℂ) ^ n * (y : ℂ) ^ (-n)) * hexp n (-n) (-(s * (n : ℝ) ^ 2)) (by
      push_cast; ring)
  refine ⟨⟨?_, ?_, fun x y ↦ ?_, fun x y ↦ circleHeat_nonneg hs _, fun x ↦ ?_⟩, ?_, Circle.norm_coe,
    ?_, fun u ↦ ?_, fun x y ↦ ?_⟩
  · exact (hc.comp (continuous_fst.mul continuous_snd.inv)).measurable
  · obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨C, fun x u ↦ hC _ (Set.mem_univ _)⟩
  · have h1 := hfac x y
    rw [integral_complex_ofReal, Complex.ofReal_inj] at h1
    exact h1.symm
  · have h1 := integral_circleHeat_mul_zpow (μ := μ) hs x 0
    simp only [zpow_zero, mul_one] at h1
    rw [integral_complex_ofReal] at h1
    have h2 : ((∫ u, circleHeat s (x * u⁻¹) ∂μ : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := h1.trans (by simp)
    exact Complex.ofReal_inj.1 h2
  · exact (continuous_subtypeVal : Continuous fun z : Circle ↦ (z : ℂ)).measurable
  · exact (continuous_const.mul (continuous_circle_zpow 2)).measurable
  · rw [norm_mul, norm_circle_zpow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    norm_num
  · have h1 := (hasSum_integral_circleHeat_mul (μ := μ) hs2 x y 2).mul_left (Real.exp s : ℂ)
    have h2 := (hasSum_circleHeat hs (x * y⁻¹)).mul_left ((x : ℂ) * y)
    rw [← (Equiv.addRight (1 : ℤ)).hasSum_iff] at h1
    have h3 : ∫ u, ((circleHeat (s / 2) (x * u⁻¹) * circleHeat (s / 2) (y * u⁻¹) : ℝ) : ℂ) *
        ((Real.exp s : ℂ) * (u : ℂ) ^ (2 : ℤ)) ∂μ = (Real.exp s : ℂ) *
          ∫ u, ((circleHeat (s / 2) (x * u⁻¹) * circleHeat (s / 2) (y * u⁻¹) : ℝ) : ℂ) *
            (u : ℂ) ^ (2 : ℤ) ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun u ↦ by ring)
    rw [h3]
    refine h1.unique (hasSum_of_eq (fun n ↦ ?_) h2)
    have h4 := hexp (n + 1) (2 - (n + 1)) (-s + -(s * (n : ℝ) ^ 2)) (by push_cast; ring)
    have h5 : (Real.exp s : ℂ) * (Real.exp (-s + -(s * (n : ℝ) ^ 2)) : ℂ) =
        (Real.exp (-(s * (n : ℝ) ^ 2)) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    have h6 : (x : ℂ) ^ (n + 1) = x ^ n * x := zpow_add_one₀ (Circle.coe_ne_zero x) n
    have h7 : (y : ℂ) ^ (2 - (n + 1)) = y * y ^ (-n) := by
      rw [show 2 - (n + 1) = 1 + -n by ring, zpow_add₀ (Circle.coe_ne_zero y), zpow_one]
    change (Real.exp s : ℂ) * ((Real.exp (-(s / 2 * ((n + 1 : ℤ) : ℝ) ^ 2)) : ℂ) *
      (x : ℂ) ^ (n + 1) * ((Real.exp (-(s / 2 * ((2 - (n + 1) : ℤ) : ℝ) ^ 2)) : ℂ) *
        (y : ℂ) ^ (2 - (n + 1)))) = _
    rw [Circle.coe_mul, Circle.coe_inv, mul_zpow, inv_zpow, ← zpow_neg, h6, h7, ← h5, ← h4]
    ring

end LGT

end

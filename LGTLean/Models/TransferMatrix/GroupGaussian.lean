/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.DeterminantDensity
import LGTLean.Models.Orbifold.HamiltonianAverage

/-!
# Gaussian weights on the special unitary group

For the Haar probability measure `ν` of `SU(N)` and the Gaussian weight `exp(-‖u - 1‖² / (2 s²))` in
the Frobenius norm, the integral of the weight is comparable with the measure of the ball of radius
`s`, uniformly in `s > 0`, and the fourth moment of `‖u - 1‖` is at most `C s⁴`
(`LGT.TransferMatrix.exists_gaussian_bounds`). No coordinates of the group are used: the ball is
compared with balls of the space of matrices by an exchange of integrals.
-/

open Matrix MeasureTheory Set Filter Module
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.TransferMatrix

open Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The distance of a group element from the identity. -/
def dist1 (u : specialUnitaryGroup n ℂ) : ℝ := ‖(u : Matrix n n ℂ) - 1‖

theorem dist1_nonneg (u : specialUnitaryGroup n ℂ) : 0 ≤ dist1 u := norm_nonneg _

theorem continuous_dist1 : Continuous (dist1 (n := n)) :=
  (continuous_subtypeVal.sub continuous_const).norm

theorem dist1_mul_le (u v : specialUnitaryGroup n ℂ) : dist1 (u * v) ≤ dist1 u + dist1 v := by
  have e : ((u * v : specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1 =
      (u : Matrix n n ℂ) * ((v : Matrix n n ℂ) - 1) + ((u : Matrix n n ℂ) - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one]; exact (sub_add_sub_cancel _ _ _).symm
  rw [dist1, e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_unitary_mul (unitary_left u), add_comm]
  exact le_rfl

theorem dist1_inv_mul (u v : specialUnitaryGroup n ℂ) :
    dist1 (u⁻¹ * v) = ‖(v : Matrix n n ℂ) - u‖ := by
  have e : ((u⁻¹ * v : specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1 =
      (u : Matrix n n ℂ)ᴴ * ((v : Matrix n n ℂ) - u) := by
    rw [Matrix.mul_sub, unitary_left]; rfl
  rw [dist1, e, norm_unitary_mul (by rw [conjTranspose_conjTranspose]; exact unitary_right u)]

/-- The ball of the group. -/
def groupBall (r : ℝ) : Set (specialUnitaryGroup n ℂ) := {u | dist1 u ≤ r}

theorem isClosed_groupBall (r : ℝ) : IsClosed (groupBall (n := n) r) :=
  isClosed_le continuous_dist1 continuous_const

/-- The Gaussian weight of width `s`. -/
def gaussian (s : ℝ) (u : specialUnitaryGroup n ℂ) : ℝ := Real.exp (-(dist1 u ^ 2 / (2 * s ^ 2)))

theorem gaussian_pos (s : ℝ) (u : specialUnitaryGroup n ℂ) : 0 < gaussian s u := Real.exp_pos _

theorem continuous_gaussian (s : ℝ) : Continuous (gaussian (n := n) s) :=
  Real.continuous_exp.comp ((continuous_dist1.pow 2).div_const _).neg

variable [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

theorem integrable_of_continuous_group {g : specialUnitaryGroup n ℂ → ℝ} (hg : Continuous g) :
    Integrable g ν :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The elements of the group in a ball of the space of matrices are in a translate of a ball of
the group. -/
theorem measureReal_near_le (y : Matrix n n ℂ) {s : ℝ} :
    ν.real {u | ‖y - (u : Matrix n n ℂ)‖ ≤ s / 2} ≤ ν.real (groupBall s) := by
  rcases eq_empty_or_nonempty {u : specialUnitaryGroup n ℂ | ‖y - (u : Matrix n n ℂ)‖ ≤ s / 2}
    with h | ⟨u₀, hu₀⟩
  · rw [h, measureReal_empty]; exact measureReal_nonneg
  · have hsub : {u : specialUnitaryGroup n ℂ | ‖y - (u : Matrix n n ℂ)‖ ≤ s / 2} ⊆
        (fun u ↦ u₀⁻¹ * u) ⁻¹' groupBall s := fun u hu ↦ by
      change dist1 (u₀⁻¹ * u) ≤ s
      rw [dist1_inv_mul]
      have e : (u : Matrix n n ℂ) - u₀ = (y - u₀) - (y - u) := by abel
      rw [e]
      have h1 : ‖y - (u₀ : Matrix n n ℂ)‖ ≤ s / 2 := hu₀
      have h2 : ‖y - (u : Matrix n n ℂ)‖ ≤ s / 2 := hu
      linarith [norm_sub_le (y - (u₀ : Matrix n n ℂ)) (y - u)]
    refine (measureReal_mono hsub).trans_eq ?_
    rw [Measure.real, measure_preimage_mul, Measure.real]

/-- The Gaussian integral over the matrices scales with the dimension. -/
theorem integral_gaussian_matrix (μ : Measure (Matrix n n ℂ)) [μ.IsAddHaarMeasure] {s : ℝ}
    (hs : 0 < s) : ∫ y : Matrix n n ℂ, Real.exp (-(‖y - 1‖ ^ 2 / (4 * s ^ 2))) ∂μ =
      s ^ finrank ℝ (Matrix n n ℂ) * ∫ y : Matrix n n ℂ, Real.exp (-(1 / 4 * ‖y‖ ^ 2)) ∂μ := by
  rw [integral_sub_right_eq_self (fun y : Matrix n n ℂ ↦ Real.exp (-(‖y‖ ^ 2 / (4 * s ^ 2)))) 1]
  have h := Measure.integral_comp_smul μ
    (fun y : Matrix n n ℂ ↦ Real.exp (-(1 / 4 * ‖y‖ ^ 2))) s⁻¹
  have e : ∀ y : Matrix n n ℂ, Real.exp (-(1 / 4 * ‖s⁻¹ • y‖ ^ 2)) =
      Real.exp (-(‖y‖ ^ 2 / (4 * s ^ 2))) := fun y ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
    congr 1; field_simp
  simp only [e] at h
  rw [h, smul_eq_mul, inv_pow, inv_inv, abs_of_pos (pow_pos hs _)]

/-- **The Gaussian integral is at most a multiple of the measure of the ball.** -/
theorem exists_integral_gaussian_le : ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s →
    ∫ u, gaussian s u ∂ν ≤ C * ν.real (groupBall (n := n) s) := by
  let μ : Measure (Matrix n n ℂ) := Measure.addHaar
  set D := finrank ℝ (Matrix n n ℂ) with hD
  set I : ℝ := ∫ y : Matrix n n ℂ, Real.exp (-(1 / 4 * ‖y‖ ^ 2)) ∂μ with hI
  have hIint := integrable_exp_neg_mul_norm_sq (n := n) μ (a := 1 / 4) (by norm_num)
  have : NeZero μ := ⟨NeZero.ne μ⟩
  have hI0 : 0 < I := integral_exp_pos hIint
  set v := μ.real (Metric.closedBall (0 : Matrix n n ℂ) 1) with hv
  have hv0 : 0 < v := ENNReal.toReal_pos (Metric.measure_closedBall_pos μ _ one_pos).ne'
    measure_closedBall_lt_top.ne
  refine ⟨Real.exp (1 / 8) * I * 2 ^ D / v, by positivity, fun s hs ↦ ?_⟩
  have hs2 : 0 < s / 2 := half_pos hs
  let g : Matrix n n ℂ → ℝ := fun y ↦ Real.exp (1 / 8) * Real.exp (-(‖y - 1‖ ^ 2 / (4 * s ^ 2)))
  have hgc : Continuous g := by
    have : Continuous fun y : Matrix n n ℂ ↦ ‖y - 1‖ := (continuous_id.sub continuous_const).norm
    exact continuous_const.mul (Real.continuous_exp.comp ((this.pow 2).div_const _).neg)
  have hg0 : ∀ y, 0 ≤ g y := fun y ↦ by positivity
  have hgi : Integrable g μ := by
    have h1 := (integrable_exp_neg_mul_norm_sq (n := n) μ (a := 1 / (4 * s ^ 2))
      (by positivity)).comp_sub_right 1
    refine (h1.const_mul (Real.exp (1 / 8))).congr (Eventually.of_forall fun y ↦ ?_)
    simp only [g]; congr 2; ring_nf
  let T : Set (specialUnitaryGroup n ℂ × Matrix n n ℂ) :=
    {p | ‖p.2 - (p.1 : Matrix n n ℂ)‖ ≤ s / 2}
  have hT : MeasurableSet T := (isClosed_le (continuous_snd.sub
    (continuous_subtypeVal.comp continuous_fst)).norm continuous_const).measurableSet
  let Φ : specialUnitaryGroup n ℂ × Matrix n n ℂ → ℝ := T.indicator fun p ↦ g p.2
  have hΦ : Integrable Φ (ν.prod μ) := (hgi.comp_snd ν).indicator hT
  -- every group element
  have h1 : ∀ u, gaussian s u * μ.real (Metric.closedBall (u : Matrix n n ℂ) (s / 2)) ≤
      ∫ y, Φ (u, y) ∂μ := fun u ↦ by
    have hsec : ∀ y, Φ (u, y) = (Metric.closedBall (u : Matrix n n ℂ) (s / 2)).indicator g y :=
      fun y ↦ by
        by_cases hy : y ∈ Metric.closedBall (u : Matrix n n ℂ) (s / 2)
        · have hy' : (u, y) ∈ T := by rwa [mem_closedBall_iff_norm] at hy
          rw [indicator_of_mem hy]; exact indicator_of_mem hy' _
        · have hy' : (u, y) ∉ T := by rwa [mem_closedBall_iff_norm] at hy
          rw [indicator_of_notMem hy]; exact indicator_of_notMem hy' _
    simp only [hsec]
    rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ measurableSet_closedBall]
    refine integral_mono ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne))
        (hgi.indicator measurableSet_closedBall) fun y ↦ ?_
    by_cases hy : y ∈ Metric.closedBall (u : Matrix n n ℂ) (s / 2)
    · rw [indicator_of_mem hy, indicator_of_mem hy]
      rw [mem_closedBall_iff_norm] at hy
      simp only [g, gaussian]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h2 : ‖y - 1‖ ≤ s / 2 + dist1 u := by
        have e : y - 1 = (y - u) + ((u : Matrix n n ℂ) - 1) := by abel
        rw [e]; exact (norm_add_le _ _).trans (add_le_add hy le_rfl)
      have h3 : ‖y - 1‖ ^ 2 ≤ 2 * dist1 u ^ 2 + s ^ 2 / 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) h2 2
        nlinarith [sq_nonneg (s / 2 - dist1 u)]
      have h4 : ‖y - 1‖ ^ 2 / (4 * s ^ 2) ≤ dist1 u ^ 2 / (2 * s ^ 2) + 1 / 8 := by
        rw [div_le_iff₀ (by positivity)]
        have : (dist1 u ^ 2 / (2 * s ^ 2) + 1 / 8) * (4 * s ^ 2) =
            2 * dist1 u ^ 2 + s ^ 2 / 2 := by field_simp; ring
        rw [this]; exact h3
      linarith
    · rw [indicator_of_notMem hy, indicator_of_notMem hy]
  -- every matrix
  have h2 : ∀ y, ∫ u, Φ (u, y) ∂ν ≤ ν.real (groupBall s) * g y := fun y ↦ by
    have hsec : ∀ u, Φ (u, y) =
        {u : specialUnitaryGroup n ℂ | ‖y - (u : Matrix n n ℂ)‖ ≤ s / 2}.indicator
          (fun _ ↦ g y) u := fun u ↦ rfl
    have hm : MeasurableSet {u : specialUnitaryGroup n ℂ | ‖y - (u : Matrix n n ℂ)‖ ≤ s / 2} :=
      (isClosed_le (continuous_const.sub continuous_subtypeVal).norm
        continuous_const).measurableSet
    simp only [hsec]
    rw [integral_indicator_const _ hm, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (measureReal_near_le ν y) (hg0 y)
  have h3 : ∀ u : specialUnitaryGroup n ℂ,
      μ.real (Metric.closedBall (u : Matrix n n ℂ) (s / 2)) = (s / 2) ^ D * v := fun u ↦
    Measure.addHaar_real_closedBall' μ _ hs2.le
  have h4 : (∫ u, gaussian s u ∂ν) * ((s / 2) ^ D * v) ≤
      ν.real (groupBall (n := n) s) * (Real.exp (1 / 8) * (s ^ D * I)) := by
    calc _ = ∫ u, gaussian s u * μ.real (Metric.closedBall (u : Matrix n n ℂ) (s / 2)) ∂ν := by
          simp only [h3]; rw [integral_mul_const]
      _ ≤ ∫ u, ∫ y, Φ (u, y) ∂μ ∂ν := by
          refine integral_mono ?_ hΦ.integral_prod_left h1
          simp only [h3]
          exact (integrable_of_continuous_group ν (continuous_gaussian s)).mul_const _
      _ = ∫ y, ∫ u, Φ (u, y) ∂ν ∂μ := integral_integral_swap hΦ
      _ ≤ ∫ y, ν.real (groupBall s) * g y ∂μ :=
          integral_mono hΦ.integral_prod_right (hgi.const_mul _) h2
      _ = _ := by
          rw [integral_const_mul, integral_const_mul, integral_gaussian_matrix μ hs]
  have hsD : 0 < s ^ D := pow_pos hs _
  have h5 : (s / 2) ^ D * v * ∫ u, gaussian s u ∂ν ≤ (s / 2) ^ D * v *
      (Real.exp (1 / 8) * I * 2 ^ D / v * ν.real (groupBall (n := n) s)) := by
    rw [mul_comm]
    refine h4.trans_eq ?_
    rw [div_pow]; field_simp
  exact le_of_mul_le_mul_left h5 (by positivity)

theorem groupBall_pos {s : ℝ} (hs : 0 < s) : 0 < ν.real (groupBall (n := n) s) := by
  have h1 : IsOpen {u : specialUnitaryGroup n ℂ | dist1 u < s} :=
    isOpen_lt continuous_dist1 continuous_const
  have h2 : (0 : ENNReal) < ν {u : specialUnitaryGroup n ℂ | dist1 u < s} :=
    h1.measure_pos ν ⟨1, by
      change dist1 (1 : specialUnitaryGroup n ℂ) < s
      have : dist1 (1 : specialUnitaryGroup n ℂ) = 0 := by
        rw [dist1]; exact norm_eq_zero.2 (sub_self _)
      rw [this]; exact hs⟩
  exact ENNReal.toReal_pos (h2.trans_le (measure_mono fun u (hu : dist1 u < s) ↦ hu.le)).ne'
    (measure_ne_top _ _)

/-- The Gaussian weight at a bounded multiple of the width. -/
theorem exp_le_gaussian {s : ℝ} (hs : 0 < s) {c : ℝ} {u : specialUnitaryGroup n ℂ}
    (hu : dist1 u ≤ c * s) : Real.exp (-(c ^ 2 / 2)) ≤ gaussian s u := by
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ (c * s) ^ 2 := pow_le_pow_left₀ (dist1_nonneg u) hu 2
    _ = _ := by ring

/-- The measure of a ball times the Gaussian weight at its boundary bounds the integral below. -/
theorem mul_measureReal_le {s : ℝ} (hs : 0 < s) (c : ℝ) :
    Real.exp (-(c ^ 2 / 2)) * ν.real (groupBall (n := n) (c * s)) ≤ ∫ u, gaussian s u ∂ν := by
  have hm := (isClosed_groupBall (n := n) (c * s)).measurableSet
  rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ hm]
  refine integral_mono ((integrable_const _).indicator hm)
    (integrable_of_continuous_group ν (continuous_gaussian s)) fun u ↦ ?_
  by_cases hu : u ∈ groupBall (c * s)
  · rw [indicator_of_mem hu]; exact exp_le_gaussian hs hu
  · rw [indicator_of_notMem hu]; exact (gaussian_pos s u).le

/-- **The normalized Gaussian weight**: it is bounded below on the ball of radius `2 s` by a
multiple of the inverse measure of the ball of radius `s`, and its fourth moment is `O(s⁴)`. -/
theorem exists_gaussian_bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : ℝ, 0 < s →
    (∀ u : specialUnitaryGroup n ℂ, dist1 u ≤ 2 * s →
      c * ∫ u, gaussian s u ∂ν ≤ gaussian s u * ν.real (groupBall (n := n) s)) ∧
    ∫ u, dist1 u ^ 4 * gaussian s u ∂ν ≤ C * s ^ 4 * ∫ u, gaussian s u ∂ν := by
  obtain ⟨C, hC, h⟩ := exists_integral_gaussian_le ν
  refine ⟨Real.exp (-2) / C, 64 * (C * Real.exp 1), by positivity,
    by positivity, fun s hs ↦ ⟨fun u hu ↦ ?_, ?_⟩⟩
  · have h1 := exp_le_gaussian hs hu
    have h2 : Real.exp (-(2 ^ 2 / 2)) = Real.exp (-2) := by norm_num
    rw [h2] at h1
    calc _ ≤ Real.exp (-2) / C * (C * ν.real (groupBall (n := n) s)) :=
          mul_le_mul_of_nonneg_left (h s hs) (by positivity)
      _ = Real.exp (-2) * ν.real (groupBall (n := n) s) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 measureReal_nonneg
  · have hr : 0 < √2 * s := by positivity
    have hsq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have h1 : ∀ u : specialUnitaryGroup n ℂ,
        dist1 u ^ 4 * gaussian s u ≤ 64 * s ^ 4 * gaussian (√2 * s) u := fun u ↦ by
      set x := dist1 u ^ 2 / (4 * s ^ 2) with hx
      have hx0 : 0 ≤ x := by positivity
      have e1 : gaussian s u = Real.exp (-x) * Real.exp (-x) := by
        rw [gaussian, ← Real.exp_add]; congr 1; rw [hx]; field_simp; ring
      have e2 : gaussian (√2 * s) u = Real.exp (-x) := by
        rw [gaussian, mul_pow, hsq]; congr 1; rw [hx]; field_simp; ring
      have e3 : dist1 u ^ 4 = 16 * s ^ 4 * x ^ 2 := by rw [hx]; field_simp; ring
      have h3 : x ^ 2 * Real.exp (-x) ≤ 4 := by
        have h4 := Real.quadratic_le_exp_of_nonneg hx0
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
        nlinarith
      rw [e1, e2, e3]
      have h5 := Real.exp_pos (-x)
      calc _ = 16 * s ^ 4 * Real.exp (-x) * (x ^ 2 * Real.exp (-x)) := by ring
        _ ≤ 16 * s ^ 4 * Real.exp (-x) * 4 := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    have hi1 : Integrable (fun u : specialUnitaryGroup n ℂ ↦ dist1 u ^ 4 * gaussian s u) ν :=
      integrable_of_continuous_group ν ((continuous_dist1.pow 4).mul (continuous_gaussian s))
    have hi2 : Integrable (gaussian (n := n) (√2 * s)) ν :=
      integrable_of_continuous_group ν (continuous_gaussian _)
    have h2 := integral_mono hi1 (hi2.const_mul (64 * s ^ 4)) h1
    rw [integral_const_mul] at h2
    have h3 := h _ hr
    have h4 := mul_measureReal_le ν hs √2
    rw [hsq] at h4
    set Z := ∫ u, gaussian s u ∂ν
    set b := ν.real (groupBall (n := n) (√2 * s))
    have h7 : b ≤ Real.exp 1 * Z := by
      have e : Real.exp 1 * Real.exp (-(2 / 2)) = 1 := by rw [← Real.exp_add]; norm_num
      have := mul_le_mul_of_nonneg_left h4 (Real.exp_pos 1).le
      rwa [← mul_assoc, e, one_mul] at this
    calc _ ≤ 64 * s ^ 4 * (C * (Real.exp 1 * Z)) :=
          h2.trans (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h7 hC.le))
            (by positivity))
      _ = _ := by ring

end LGT.TransferMatrix

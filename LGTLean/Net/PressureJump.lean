/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A jump of the slope of the pressure from the coexistence of two values

Let `ν_n` be finite measures on `[0, 1]`, `V_n → ∞` along a filter such as that of the large
natural numbers or that of an iterated limit, and

`Z_n(a) = ∫ e^{a V_n y} dν_n(y)`.

`y` stands for the density of an observable in a volume `V_n`, and `a` for its coupling. Assume that
on an interval `(A, B)` the pressure `V_n⁻¹ log Z_n(a)` has a limit `g(a)`, and that the density is
nearly `0` or nearly `1`: `⟨y (1 - y)⟩_a ≤ η²/2` in the law `Z_n(a)⁻¹ e^{a V_n y} ν_n`, for large
`n` and `0 < η < 1/2`.

* `LGT.PressureJump.slope_ge_or_le`: at every `a` the slopes of `g` to the right are at least
  `1 - η`, or those to the left are at most `η`.
* `LGT.PressureJump.exists_jump`: **so there is one point `c` such that all slopes of `g` before `c`
  are at most `η`, and all slopes after `c` are at least `1 - η`.**

*Proof.* The law gives at least the weight `1/4` to `y ≥ 1 - η` or to `y ≤ η`. In the first case
`Z_n(a + δ) ≥ e^{δ V_n (1 - η)} Z_n(a) / 4`, in the second `Z_n(a - δ) ≥ e^{-δ V_n η} Z_n(a) / 4`.
One of the cases occurs for infinitely many `n`. Neither differentiability nor convexity is used.

The file mentions no gauge theory; it belongs in QICLean.
-/

open Filter MeasureTheory Set Topology

noncomputable section

namespace LGT.PressureJump

/-- The partition function `∫ e^{a V y} dν(y)`. -/
def partition (ν : Measure ℝ) (V a : ℝ) : ℝ := ∫ y, Real.exp (a * V * y) ∂ν

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {V a η : ℝ}

theorem integrable_mul (hν : ∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f ν := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hf.continuousOn
  exact .of_bound hf.aestronglyMeasurable C (hν.mono hC)

theorem partition_pos (hν : ∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1) (h0 : ν ≠ 0) : 0 < partition ν V a := by
  have : NeZero ν := ⟨h0⟩
  exact integral_exp_pos (integrable_mul hν (by fun_prop))

/-- **One of the two values has at least the weight `1/4`.** -/
theorem quarter_le_or (hν : ∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1) (hη : 0 < η) (hη1 : η < 1 / 2)
    (h : ∫ y, y * (1 - y) * Real.exp (a * V * y) ∂ν ≤ η ^ 2 / 2 * partition ν V a) :
    partition ν V a / 4 ≤ ∫ y in Ici (1 - η), Real.exp (a * V * y) ∂ν ∨
      partition ν V a / 4 ≤ ∫ y in Iic η, Real.exp (a * V * y) ∂ν := by
  set w : ℝ → ℝ := fun y ↦ Real.exp (a * V * y) with hw
  have hwi : Integrable w ν := integrable_mul hν (by fun_prop)
  have hZ : 0 ≤ partition ν V a := integral_nonneg fun y ↦ (Real.exp_pos _).le
  -- the three parts
  have h1 : ∀ᵐ y ∂ν, w y ≤ (Ici (1 - η)).indicator w y + (Iic η).indicator w y +
      2 / η * (y * (1 - y) * w y) := hν.mono fun y hy ↦ by
    have hwy : 0 < w y := Real.exp_pos _
    have h3 : 0 ≤ y * (1 - y) := mul_nonneg hy.1 (by linarith [hy.2])
    have h4 : 0 ≤ 2 / η * (y * (1 - y) * w y) := by positivity
    by_cases h5 : 1 - η ≤ y
    · rw [indicator_of_mem (mem_Ici.2 h5), indicator_of_notMem (by rw [mem_Iic]; linarith)]
      linarith
    by_cases h6 : y ≤ η
    · rw [indicator_of_notMem (by rwa [mem_Ici]), indicator_of_mem (mem_Iic.2 h6)]
      linarith
    · rw [indicator_of_notMem (by rwa [mem_Ici]), indicator_of_notMem (by rwa [mem_Iic])]
      push Not at h5 h6
      have h7 : 1 ≤ 2 / η * (y * (1 - y)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hη]
        nlinarith [mul_pos (sub_pos.2 h6) (sub_pos.2 h5)]
      calc w y = 1 * w y := (one_mul _).symm
        _ ≤ 2 / η * (y * (1 - y)) * w y := mul_le_mul_of_nonneg_right h7 hwy.le
        _ = _ := by ring
  have hi1 : Integrable ((Ici (1 - η)).indicator w) ν := hwi.indicator measurableSet_Ici
  have hi2 : Integrable ((Iic η).indicator w) ν := hwi.indicator measurableSet_Iic
  have hi3 : Integrable (fun y ↦ 2 / η * (y * (1 - y) * w y)) ν :=
    integrable_mul hν (by fun_prop)
  have h2 : partition ν V a ≤ ∫ y in Ici (1 - η), w y ∂ν + ∫ y in Iic η, w y ∂ν +
      2 / η * ∫ y, y * (1 - y) * w y ∂ν := by
    refine (integral_mono_ae hwi ((hi1.add hi2).add hi3) h1).trans_eq ?_
    rw [integral_add' (hi1.add hi2) hi3, integral_add' hi1 hi2, integral_const_mul,
      integral_indicator measurableSet_Ici, integral_indicator measurableSet_Iic]
  have h3 : 2 / η * ∫ y, y * (1 - y) * w y ∂ν ≤ partition ν V a / 2 := by
    calc _ ≤ 2 / η * (η ^ 2 / 2 * partition ν V a) := by gcongr
      _ = η * partition ν V a := by field_simp
      _ ≤ _ := by nlinarith
  by_contra! h4
  linarith [h4.1, h4.2]

/-- The weight of the large values gives a lower bound at a larger coupling. -/
theorem partition_add_ge (hν : ∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1) (hV : 0 ≤ V) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : partition ν V a / 4 ≤ ∫ y in Ici (1 - η), Real.exp (a * V * y) ∂ν) :
    Real.exp (δ * V * (1 - η)) * (partition ν V a / 4) ≤ partition ν V (a + δ) := by
  have hi : ∀ a, Integrable (fun y ↦ Real.exp (a * V * y)) ν := fun a ↦
    integrable_mul hν (by fun_prop)
  calc _ ≤ Real.exp (δ * V * (1 - η)) * ∫ y in Ici (1 - η), Real.exp (a * V * y) ∂ν := by gcongr
    _ = ∫ y in Ici (1 - η), Real.exp (δ * V * (1 - η)) * Real.exp (a * V * y) ∂ν :=
      (integral_const_mul _ _).symm
    _ ≤ ∫ y in Ici (1 - η), Real.exp ((a + δ) * V * y) ∂ν := by
      refine setIntegral_mono_on ((hi a).const_mul _).integrableOn (hi _).integrableOn
        measurableSet_Ici fun y hy ↦ ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left (mem_Ici.1 hy) (mul_nonneg hδ hV)
      linarith
    _ ≤ _ := setIntegral_le_integral (hi _) (.of_forall fun y ↦ (Real.exp_pos _).le)

/-- The weight of the small values gives a lower bound at a smaller coupling. -/
theorem partition_sub_ge (hν : ∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1) (hV : 0 ≤ V) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : partition ν V a / 4 ≤ ∫ y in Iic η, Real.exp (a * V * y) ∂ν) :
    Real.exp (-(δ * V * η)) * (partition ν V a / 4) ≤ partition ν V (a - δ) := by
  have hi : ∀ a, Integrable (fun y ↦ Real.exp (a * V * y)) ν := fun a ↦
    integrable_mul hν (by fun_prop)
  calc _ ≤ Real.exp (-(δ * V * η)) * ∫ y in Iic η, Real.exp (a * V * y) ∂ν := by gcongr
    _ = ∫ y in Iic η, Real.exp (-(δ * V * η)) * Real.exp (a * V * y) ∂ν :=
      (integral_const_mul _ _).symm
    _ ≤ ∫ y in Iic η, Real.exp ((a - δ) * V * y) ∂ν := by
      refine setIntegral_mono_on ((hi a).const_mul _).integrableOn (hi _).integrableOn
        measurableSet_Iic fun y hy ↦ ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left (mem_Iic.1 hy) (mul_nonneg hδ hV)
      linarith
    _ ≤ _ := setIntegral_le_integral (hi _) (.of_forall fun y ↦ (Real.exp_pos _).le)

section Limit

variable {ι : Type*} {F : Filter ι} [F.NeBot] {ν : ι → Measure ℝ} [∀ n, IsFiniteMeasure (ν n)]
  {V : ι → ℝ} {g : ℝ → ℝ} {A B η : ℝ}

/-- A bound for infinitely many `n` in the limit. -/
theorem le_limit_of_frequently (hν : ∀ n, ∀ᵐ y ∂ν n, y ∈ Icc (0 : ℝ) 1) (h0 : ∀ n, ν n ≠ 0)
    (hV : Tendsto V F atTop) {a a' x : ℝ}
    (ha : Tendsto (fun n ↦ (V n)⁻¹ * Real.log (partition (ν n) (V n) a)) F (𝓝 (g a)))
    (ha' : Tendsto (fun n ↦ (V n)⁻¹ * Real.log (partition (ν n) (V n) a')) F (𝓝 (g a')))
    (h : ∃ᶠ n in F, Real.exp (x * V n) * (partition (ν n) (V n) a / 4) ≤
      partition (ν n) (V n) a') : x ≤ g a' - g a := by
  have h1 : Tendsto (fun n ↦ (V n)⁻¹ * Real.log (partition (ν n) (V n) a') -
      (V n)⁻¹ * Real.log (partition (ν n) (V n) a) + (V n)⁻¹ * Real.log 4) F
        (𝓝 (g a' - g a)) := by
    simpa using (ha'.sub ha).add (hV.inv_tendsto_atTop.mul_const (Real.log 4))
  refine ge_of_tendsto_of_frequently h1 ?_
  refine (h.and_eventually (hV.eventually_gt_atTop 0)).mono fun n ⟨h2, hVn⟩ ↦ ?_
  have hZ := partition_pos (V := V n) (a := a) (hν n) (h0 n)
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_div hZ.ne' four_ne_zero] at h3
  rw [← mul_sub, ← mul_add, inv_mul_eq_div, le_div_iff₀ hVn]
  linarith

/-- **At every point the slopes to the right are large or the slopes to the left are small.** -/
theorem slope_ge_or_le (hν : ∀ n, ∀ᵐ y ∂ν n, y ∈ Icc (0 : ℝ) 1) (h0 : ∀ n, ν n ≠ 0)
    (hV : Tendsto V F atTop) (hη : 0 < η) (hη1 : η < 1 / 2)
    (hg : ∀ a ∈ Ioo A B,
      Tendsto (fun n ↦ (V n)⁻¹ * Real.log (partition (ν n) (V n) a)) F (𝓝 (g a)))
    {a : ℝ} (ha : a ∈ Ioo A B)
    (h : ∀ᶠ n in F, ∫ y, y * (1 - y) * Real.exp (a * V n * y) ∂ν n ≤
      η ^ 2 / 2 * partition (ν n) (V n) a) :
    (∀ y ∈ Ioo a B, (1 - η) * (y - a) ≤ g y - g a) ∨ ∀ x ∈ Ioo A a, g a - g x ≤ η * (a - x) := by
  have h1 : ∃ᶠ n in F,
      partition (ν n) (V n) a / 4 ≤ ∫ y in Ici (1 - η), Real.exp (a * V n * y) ∂ν n ∨
        partition (ν n) (V n) a / 4 ≤ ∫ y in Iic η, Real.exp (a * V n * y) ∂ν n :=
    (h.mono fun n hn ↦ quarter_le_or (hν n) hη hη1 hn).frequently
  rcases frequently_or_distrib.1 h1 with h2 | h2
  · refine .inl fun y hy ↦ le_limit_of_frequently hν h0 hV (hg a ha)
      (hg y ⟨ha.1.trans hy.1, hy.2⟩) ?_
    refine (h2.and_eventually (hV.eventually_ge_atTop 0)).mono fun n ⟨h3, hVn⟩ ↦ ?_
    have h4 := partition_add_ge (hν n) hVn (sub_nonneg.2 hy.1.le) h3
    rwa [add_sub_cancel, show (y - a) * V n * (1 - η) = (1 - η) * (y - a) * V n by ring] at h4
  · refine .inr fun x hx ↦ ?_
    have h5 : -(η * (a - x)) ≤ g x - g a := le_limit_of_frequently hν h0 hV (hg a ha)
      (hg x ⟨hx.1, hx.2.trans ha.2⟩) (by
        refine (h2.and_eventually (hV.eventually_ge_atTop 0)).mono fun n ⟨h3, hVn⟩ ↦ ?_
        have h4 := partition_sub_ge (hν n) hVn (sub_nonneg.2 hx.2.le) h3
        rwa [sub_sub_cancel, show -((a - x) * V n * η) = -(η * (a - x)) * V n by ring] at h4)
    linarith

/-- **The jump.** There is one point `c` such that all slopes of the pressure before `c` are at most
`η`, and all slopes after `c` are at least `1 - η`. -/
theorem exists_jump (hν : ∀ n, ∀ᵐ y ∂ν n, y ∈ Icc (0 : ℝ) 1) (h0 : ∀ n, ν n ≠ 0)
    (hV : Tendsto V F atTop) (hη : 0 < η) (hη1 : η < 1 / 2) (hAB : A < B)
    (hg : ∀ a ∈ Ioo A B,
      Tendsto (fun n ↦ (V n)⁻¹ * Real.log (partition (ν n) (V n) a)) F (𝓝 (g a)))
    (h : ∀ a ∈ Ioo A B, ∀ᶠ n in F, ∫ y, y * (1 - y) * Real.exp (a * V n * y) ∂ν n ≤
      η ^ 2 / 2 * partition (ν n) (V n) a) :
    ∃ c ∈ Icc A B, (∀ x y, A < x → x < y → y < c → g y - g x ≤ η * (y - x)) ∧
      ∀ x y, c < x → x < y → y < B → (1 - η) * (y - x) ≤ g y - g x := by
  -- the points with large slopes to the right, and `B`
  set U : Set ℝ := insert B {a | a ∈ Ioo A B ∧ ∀ y ∈ Ioo a B, (1 - η) * (y - a) ≤ g y - g a}
    with hU
  have hbdd : BddBelow U := ⟨A, by
    rintro a (rfl | ha)
    exacts [hAB.le, ha.1.1.le]⟩
  have hBU : B ∈ U := mem_insert _ _
  have hcB : sInf U ≤ B := csInf_le hbdd hBU
  have hAc : A ≤ sInf U := le_csInf ⟨B, hBU⟩ fun a ha ↦ by
    rcases ha with rfl | ha
    exacts [hAB.le, ha.1.1.le]
  refine ⟨sInf U, ⟨hAc, hcB⟩, fun x y hx hxy hy ↦ ?_, fun x y hx hxy hy ↦ ?_⟩
  · have hyI : y ∈ Ioo A B := ⟨hx.trans hxy, hy.trans_le hcB⟩
    rcases slope_ge_or_le hν h0 hV hη hη1 hg hyI (h y hyI) with h1 | h1
    · exact absurd (csInf_le hbdd (mem_insert_of_mem B ⟨hyI, h1⟩)) (not_le.2 hy)
    · exact h1 x ⟨hx, hxy⟩
  · have hxI : x ∈ Ioo A B := ⟨hAc.trans_lt hx, hxy.trans hy⟩
    rcases slope_ge_or_le hν h0 hV hη hη1 hg hxI (h x hxI) with h1 | h1
    · exact h1 y ⟨hxy, hy⟩
    · -- a point of `U` before `x` contradicts small slopes to the left of `x`
      obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt ⟨B, hBU⟩ hx
      rcases ha with rfl | ha
      · exact absurd hax (not_lt.2 hxI.2.le)
      · have h2 := ha.2 x ⟨hax, hxI.2⟩
        have h3 := h1 a ⟨ha.1.1, hax⟩
        nlinarith [sub_pos.2 hax]

end Limit

end LGT.PressureJump

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ExponentialMoment
import LGTLean.Reduction.BlochLimit
import LGTLean.Reduction.DispersionError

/-!
# Continuing the error in the dispersion from real momentum grids

A constant offset of a finite-volume energy need not converge. Subtract the
value at the centre of a disc to remove it. First take the limit on the real
diameter, using the grid and the Lipschitz bound. Uniform holomorphic bounds
give convergence on the complex half-disc by iterated divided differences.
In particular, a small error in the hopping approximation stays small there.
-/

open Filter ManyBody MeasureTheory Metric Set Topology UnitAddTorus

noncomputable section

namespace LGT

private theorem norm_cos_le_three {z : ℂ} (hz : |z.im| ≤ 1) : ‖Complex.cos z‖ ≤ 3 := by
  have h₁ : ‖Complex.exp (z * Complex.I)‖ ≤ 3 := by
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr (by simpa using (abs_le'.mp hz).2)).trans Real.exp_one_lt_three.le
  have h₂ : ‖Complex.exp (-z * Complex.I)‖ ≤ 3 := by
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr (by simpa using (abs_le'.mp hz).1)).trans Real.exp_one_lt_three.le
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    ((norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by norm_num)))

private def angularLine (k : Fin 2 → ℝ) (j : Fin 2) (z : ℂ) : Fin 2 → ℂ :=
  (fun i ↦ (k i : ℂ)) + Pi.single j z

private theorem angularLine_real (k : Fin 2 → ℝ) (j : Fin 2) (x : ℝ) :
    angularLine k j x = fun i ↦ ((k + (Pi.single j x : Fin 2 → ℝ)) i : ℂ) := by
  ext i
  by_cases hi : i = j <;> simp [angularLine, hi]

private theorem differentiable_angularLine (k : Fin 2 → ℝ) (j : Fin 2) :
    Differentiable ℂ (angularLine k j) := by
  refine differentiable_pi.mpr fun i ↦ ?_
  by_cases hi : i = j
  · subst i
    simp only [angularLine, Pi.add_apply, Pi.single_eq_same]
    fun_prop
  · simp [angularLine, Pi.single_eq_of_ne hi]

private theorem angularLine_mem (k : Fin 2 → ℝ) (j : Fin 2) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (1 / 16)) :
    angularLine k j z ∈ momentumStrip (1 / 16) := by
  have hi : |z.im| < 1 / 16 := (Complex.abs_im_le_norm _).trans_lt (by simpa using hz)
  fin_cases j <;> simpa [angularLine, momentumStrip, Fin.sum_univ_two] using hi

private def hoppingTerm (h : ℝ) (k : Fin 2 → ℂ) : ℂ :=
  2 * h * (Complex.cos (k 0) + Complex.cos (k 1))

private theorem hoppingTerm_le (h : ℝ) {k : Fin 2 → ℂ} (hk : ∑ j, |(k j).im| ≤ 1 / 8) :
    ‖hoppingTerm h k‖ ≤ 12 * |h| := by
  rw [Fin.sum_univ_two] at hk
  have hs : ‖Complex.cos (k 0) + Complex.cos (k 1)‖ ≤ 6 :=
    (norm_add_le _ _).trans ((add_le_add
      (norm_cos_le_three (by linarith [abs_nonneg (k 1).im]))
      (norm_cos_le_three (by linarith [abs_nonneg (k 0).im]))).trans_eq (by norm_num))
  rw [hoppingTerm, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

section Limit

variable {I : Type*} {l : Filter I}
  {ε : I → (Fin 2 → ℂ) → ℂ} {F : (Fin 2 → ℂ) → ℂ}
  {m : I → ℂ} {h C : ℝ}

private theorem tendsto_on_axis (hε : ∀ i, Differentiable ℂ (ε i)) (hC : 0 ≤ C)
    (hb : ∀ i, ∀ k : Fin 2 → ℂ, ∑ j, |(k j).im| ≤ 1 / 8 → ‖ε i k - m i‖ ≤ C)
    (ht : ∀ k : Fin 2 → ℝ, ∃ p : I → Fin 2 → ℝ, Tendsto p l (𝓝 k) ∧
      Tendsto (fun i ↦ ε i fun j ↦ p i j) l (𝓝 (F fun j ↦ k j))) (k : Fin 2 → ℝ) :
    Tendsto (fun i ↦ ε i fun j ↦ k j) l (𝓝 (F fun j ↦ k j)) := by
  obtain ⟨p, hp, h₁⟩ := ht k
  refine h₁.congr_dist (tendsto_of_tendsto_of_tendsto_of_le_of_le
    (h := fun i ↦ 32 * C * ‖p i - k‖) tendsto_const_nhds ?_ (fun _ ↦ dist_nonneg) ?_)
  · simpa using ((hp.sub_const k).norm.const_mul (32 * C))
  · intro i
    simpa only [dist_eq_norm_sub, sub_sub_sub_cancel_right] using
      norm_increment_le_of_strip ((hε i).sub_const (m i)) hC (hb i) (p i) k

private theorem tendsto_complex_increments
    (hε : ∀ i, Differentiable ℂ (ε i)) (hC : 0 ≤ C)
    (hb : ∀ i, ∀ k : Fin 2 → ℂ, ∑ j, |(k j).im| ≤ 1 / 8 → ‖ε i k - m i‖ ≤ C)
    (ht : ∀ k : Fin 2 → ℝ, ∃ p : I → Fin 2 → ℝ, Tendsto p l (𝓝 k) ∧
      Tendsto (fun i ↦ ε i fun j ↦ p i j) l (𝓝 (F fun j ↦ k j)))
    (hF : DifferentiableOn ℂ F (momentumStrip (1 / 16))) {b : ℂ} {K : ℝ}
    (hK : ∀ k ∈ momentumStrip (1 / 16), ‖F k - b‖ ≤ K)
    (k : Fin 2 → ℝ) (j : Fin 2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / 32)) :
    Tendsto (fun i ↦ ε i (angularLine k j z) - ε i (angularLine k j 0)) l
      (𝓝 (F (angularLine k j z) - F (angularLine k j 0))) := by
  let w := angularLine k j
  have hd := differentiable_angularLine k j
  let f := fun i x ↦ ε i (w x) - ε i (w 0) - (F (w x) - F (w 0))
  have he (x : ℝ) : Tendsto (fun i ↦ ε i (w x)) l (𝓝 (F (w x))) := by
    simp only [w, angularLine_real]
    exact tendsto_on_axis hε hC hb ht _
  have h₀ : Tendsto (fun i ↦ ε i (w 0)) l (𝓝 (F (w 0))) := by simpa using he 0
  have h₁ : Tendsto (fun i ↦ f i z) l (𝓝 0) := by
    apply tendsto_zero_on_halfDisc (R := 1 / 16) (B := 2 * C + 2 * K)
      (by norm_num) _ _ _ (by rw [Metric.mem_ball, dist_zero_right] at hz; linarith)
    · intro i
      exact (((hε i).comp hd).differentiableOn.sub_const _).sub
        ((hF.comp hd.differentiableOn (fun _ ↦ angularLine_mem k j)).sub_const _)
    · intro i x hx
      have hs (v) (hv : v ∈ ball (0 : ℂ) (1 / 16)) :
          ‖ε i (w v) - m i‖ ≤ C ∧ ‖F (w v) - b‖ ≤ K := by
        have hw := angularLine_mem k j hv
        exact ⟨hb i _ (hw.le.trans (by norm_num : (1 : ℝ) / 16 ≤ 1 / 8)), hK _ hw⟩
      have h₂ := hs x hx
      have h₃ := hs 0 (mem_ball_self (by norm_num))
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [two_mul, ← sub_sub_sub_cancel_right _ _ (m i)]
        exact (norm_sub_le _ _).trans (add_le_add h₂.1 h₃.1)
      · rw [two_mul, ← sub_sub_sub_cancel_right _ _ b]
        exact (norm_sub_le _ _).trans (add_le_add h₂.2 h₃.2)
    · intro x _
      simpa [f] using ((he x).sub h₀).sub_const (F (w x) - F (w 0))
  simpa [f, w] using h₁.add_const (F (w z) - F (w 0))

private theorem hoppingTerm_sub_angularLine (h : ℝ) (k : Fin 2 → ℝ) (j : Fin 2) (z : ℂ) :
    hoppingTerm h (angularLine k j z) - hoppingTerm h (angularLine k j 0) =
      2 * h * Complex.cos (k j + z) - 2 * h * Complex.cos (k j) := by
  fin_cases j <;> simp [angularLine, hoppingTerm] <;> ring

/-- The nearest-neighbour term accounts for the variation along a complex
momentum line up to a bound on increments of the analytic remainder. -/
def HasCosineShift (E : UnitAddTorus (Fin 2) → ℝ) (j : Fin 2) (h C : ℝ) : Prop :=
  ∃ B A, IsAnalyticShift E j (1 / 32) B A ∧
    ∀ t, ∀ z ∈ ball (0 : ℂ) (1 / 32),
      ‖(A t z + 2 * h * Complex.cos (physicalMomentum t j + z)) -
        (A t 0 + 2 * h * Complex.cos (physicalMomentum t j))‖ ≤ C

private theorem angularLine_shift
    (hF : DifferentiableOn ℂ F (momentumStrip (1 / 16)))
    (hp : ∀ k (n : Fin 2 → ℤ), F (fun i ↦ k i + 2 * Real.pi * n i) = F k)
    (hr : ∀ k : Fin 2 → ℝ, (F fun i ↦ k i).im = 0) {b : ℂ} {K : ℝ}
    (hK : ∀ k ∈ momentumStrip (1 / 16), ‖F k - b‖ ≤ K) (j : Fin 2) :
    IsAnalyticShift (fun t ↦ (F fun i ↦ physicalMomentum t i).re) j (1 / 32) (2 * K)
      (fun t z ↦ F (angularLine (physicalMomentum t) j z)) := by
  have hw (k) (z) (hz : z ∈ ball (0 : ℂ) (1 / 32)) :=
    angularLine_mem k j (ball_subset_ball (by norm_num : (1 : ℝ) / 32 ≤ 1 / 16) hz)
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · intro t x
    have he (k : Fin 2 → ℝ) : ((F fun i ↦ k i).re : ℂ) = F fun i ↦ k i :=
      Complex.ext rfl (hr k).symm
    obtain ⟨n, hn⟩ := physicalMomentum_add_shift t j x
    rw [he, funext hn, angularLine_real]
    push_cast
    rw [hp]
  · intro z hz
    have h₁ : Continuous (fun k : Fin 2 → ℝ ↦ F (angularLine k j z)) :=
      hF.continuousOn.comp_continuous (by unfold angularLine; fun_prop) (fun k ↦ hw k z hz)
    exact h₁.measurable.comp measurable_physicalMomentum
  · intro t
    exact hF.comp (differentiable_angularLine _ _).differentiableOn (hw _)
  · intro t z hz
    rw [two_mul, ← sub_sub_sub_cancel_right _ _ b]
    exact (norm_sub_le _ _).trans (add_le_add (hK _ (hw _ z hz))
      (hK _ (hw _ 0 (mem_ball_self (by norm_num)))))

/-- The cubic error from finite tori holds for increments along complex
lines of the limiting dispersion, after doubling the error bound. -/
theorem hasCosineShift_of_limit [l.NeBot]
    (hε : ∀ i, Differentiable ℂ (ε i)) (hC : 0 ≤ C)
    (hb : ∀ i, ∀ k : Fin 2 → ℂ, ∑ j, |(k j).im| ≤ 1 / 8 →
      ‖ε i k - (m i - 2 * h * (Complex.cos (k 0) + Complex.cos (k 1)))‖ ≤ C)
    (ht : ∀ k : Fin 2 → ℝ, ∃ p : I → Fin 2 → ℝ, Tendsto p l (𝓝 k) ∧
      Tendsto (fun i ↦ ε i fun j ↦ p i j) l (𝓝 (F fun j ↦ k j)))
    (hF : DifferentiableOn ℂ F (momentumStrip (1 / 16)))
    (hp : ∀ k (n : Fin 2 → ℤ), F (fun i ↦ k i + 2 * Real.pi * n i) = F k)
    (hr : ∀ k : Fin 2 → ℝ, (F fun i ↦ k i).im = 0) {b : ℂ} {K : ℝ}
    (hK : ∀ k ∈ momentumStrip (1 / 16), ‖F k - b‖ ≤ K) (j : Fin 2) :
    HasCosineShift (fun t ↦ (F fun i ↦ physicalMomentum t i).re) j h (2 * C) := by
  have h₁ (i) (k : Fin 2 → ℂ) (hk : ∑ j, |(k j).im| ≤ 1 / 8) :
      ‖ε i k - m i‖ ≤ C + 12 * |h| := by
    have he : ε i k - m i = ε i k - (m i - hoppingTerm h k) - hoppingTerm h k := by ring
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (hb i k hk) (hoppingTerm_le h hk))
  refine ⟨_, _, angularLine_shift hF hp hr hK j, fun t z hz ↦ ?_⟩
  let k := physicalMomentum t
  let w := angularLine k j
  have ht' := tendsto_complex_increments hε (by positivity) h₁ ht hF hK k j hz
  have he : (F (w z) + 2 * h * Complex.cos (k j + z)) -
      (F (w 0) + 2 * h * Complex.cos (k j)) =
      F (w z) - F (w 0) + (hoppingTerm h (w z) - hoppingTerm h (w 0)) := by
    rw [hoppingTerm_sub_angularLine]
    ring
  rw [he]
  refine le_of_tendsto' (ht'.add_const _).norm fun i ↦ ?_
  have hh (a) (ha : a ∈ ball (0 : ℂ) (1 / 32)) :
      ‖ε i (w a) - (m i - hoppingTerm h (w a))‖ ≤ C :=
    hb i _ ((angularLine_mem k j
      (ball_subset_ball (by norm_num : (1 : ℝ) / 32 ≤ 1 / 16) ha)).le.trans (by norm_num : (1 : ℝ) / 16 ≤ 1 / 8))
  have h₂ := (norm_sub_le _ _).trans (add_le_add (hh _ hz)
    (hh 0 (mem_ball_self (by norm_num))))
  rw [two_mul]
  convert h₂ using 2
  ring

end Limit

end LGT

end

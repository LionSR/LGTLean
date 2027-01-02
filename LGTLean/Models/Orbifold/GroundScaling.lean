/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.HamiltonianLower
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The ground energy of the orbifold potential grows at most linearly

For complex `N × N` matrices `Y_l` on finitely many links let
`massPotential κ Y = ∑_l (‖Y_l Y_lᴴ - 1‖² + κ |det Y_l - 1|²)`, and let `groundEnergy μ W` be the
infimum of the Rayleigh quotients of `-½ Δ + W` over the compactly supported real `C¹` functions
that are not zero in `L²(μ)`, for an additive Haar measure `μ` on the families of matrices
(`HamiltonianForm.lean`). For `κ ≥ 0` there is a constant `C` with

  `groundEnergy μ (t² massPotential κ) ≤ C t` for all `t ≥ 1`.

*Proof.* The potential is at most `B ‖Y - 1‖²` for `‖Y - 1‖ ≤ 1`. Take a smooth function supported
in the ball of radius one and rescale it to `Y ↦ ψ(√t (Y - 1))`: both the kinetic and the potential
energy are then `O(t)`.

## Main definitions

* `LGT.Orbifold.bump`, `LGT.Orbifold.rescale`: a smooth bump function and the rescaled function.

## Main results

* `LGT.Orbifold.exists_massPotential_le_sq`: the quadratic bound of the potential near `1`.
* `LGT.Orbifold.exists_groundEnergy_le`: the bound of the ground energy.
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [Fintype L] [DecidableEq L]

/-- A smooth function equal to one on the ball of radius `r` around `c` and supported in the ball of
radius `2 r`. -/
def bump (c : L → Matrix n n ℂ) {r : ℝ} (hr : 0 < r) : ContDiffBump c where
  rIn := r
  rOut := 2 * r
  rIn_pos := hr
  rIn_lt_rOut := by linarith

theorem isTest_bump (c : L → Matrix n n ℂ) {r : ℝ} (hr : 0 < r) :
    IsTest (fun Y ↦ bump c hr Y) where
  contDiff := (bump c hr).contDiff
  hasCompactSupport := (bump c hr).hasCompactSupport

/-- For `κ ≥ 0` there is `B ≥ 0` with `∑_l V(Y_l) ≤ B ‖Y - 1‖²` whenever `‖Y - 1‖ ≤ 1`, in the
supremum norm over the links. -/
theorem exists_massPotential_le_sq {κ : ℝ} (hκ : 0 ≤ κ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ Y : L → Matrix n n ℂ, ‖Y - fun _ ↦ 1‖ ≤ 1 →
      massPotential κ Y ≤ B * ‖Y - fun _ ↦ 1‖ ^ 2 := by
  let e : L → Matrix n n ℂ := fun _ ↦ 1
  let b := bump e one_pos
  let f : (L → Matrix n n ℂ) → ℝ := fun Y ↦ b Y * massPotential κ Y
  have hV : ContDiff ℝ 2 (massPotential (n := n) (L := L) κ) :=
    Laplace.contDiff_sumPotential (contDiff_linkPotential κ)
  have hf : ContDiff ℝ 2 f := b.contDiff.mul hV
  have hs : HasCompactSupport f := b.hasCompactSupport.mul_right
  obtain ⟨B, hB0, hB⟩ := Laplace.exists_taylor_bound hf hs
  have hz : massPotential κ e = 0 := Finset.sum_eq_zero fun l _ ↦
    linkPotential_eq_zero (one_mem _)
  have hfe : f e = 0 := by simp only [f, hz, mul_zero]
  have hmin : IsLocalMin f e := Eventually.of_forall fun Y ↦ by
    rw [hfe]
    exact mul_nonneg b.nonneg (massPotential_nonneg hκ Y)
  refine ⟨B, hB0, fun Y hY ↦ ?_⟩
  have h1 := hB e Y
  rw [hfe, hmin.fderiv_eq_zero, sub_zero, _root_.zero_apply, sub_zero] at h1
  have h2 : b Y = 1 := b.one_of_mem_closedBall (by
    rw [mem_closedBall_iff_norm]; exact hY)
  have h3 : f Y = massPotential κ Y := by simp only [f, h2, one_mul]
  rw [h3] at h1
  exact (le_abs_self _).trans h1

variable {μ : Measure (L → Matrix n n ℂ)} [μ.IsAddHaarMeasure]

/-- The rescaled function `Y ↦ ψ(r (Y - 1))`. -/
def rescale (r : ℝ) (ψ : (L → Matrix n n ℂ) → ℝ) (Y : L → Matrix n n ℂ) : ℝ :=
  ψ (r • (Y - fun _ ↦ 1))

theorem isTest_rescale {ψ : (L → Matrix n n ℂ) → ℝ} (h : IsTest ψ) {r : ℝ} (hr : r ≠ 0) :
    IsTest (rescale r ψ) where
  contDiff := h.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul r)
  hasCompactSupport := by
    have h1 := h.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero r hr)
    exact h1.comp_homeomorph (Homeomorph.subRight (fun _ : L ↦ (1 : Matrix n n ℂ)))

/-- The gradient of `Y ↦ ψ(r (Y - 1))` is `r (∇ψ)(r (Y - 1))`. -/
theorem grad_rescale {ψ : (L → Matrix n n ℂ) → ℝ} (h : ContDiff ℝ 1 ψ) (r : ℝ)
    (Y : L → Matrix n n ℂ) :
    grad (rescale r ψ) Y = r • grad ψ (r • (Y - fun _ ↦ 1)) := by
  have h1 : HasFDerivAt (fun Y : L → Matrix n n ℂ ↦ r • (Y - fun _ ↦ 1))
      (r • ContinuousLinearMap.id ℝ (L → Matrix n n ℂ)) Y :=
    ((hasFDerivAt_id Y).sub_const _).const_smul r
  have h2 := ((h.differentiable one_ne_zero (r • (Y - fun _ ↦ 1))).hasFDerivAt.comp Y h1).fderiv
  have h3 : fderiv ℝ (rescale r ψ) Y = r • fderiv ℝ ψ (r • (Y - fun _ ↦ 1)) := by
    refine h2.trans ?_
    ext X
    simp
  funext l
  simp only [grad, Pi.smul_apply]
  rw [h3, map_smul, map_smul]

/-- Substitution: `∫ g(r (Y - 1)) dμ(Y) = r^{-d} ∫ g dμ` for `r > 0`, where `d` is the real
dimension of the space of the links. -/
theorem integral_rescale (g : (L → Matrix n n ℂ) → ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ Y, g (r • (Y - fun _ ↦ 1)) ∂μ =
      (r ^ Module.finrank ℝ (L → Matrix n n ℂ))⁻¹ * ∫ Y, g Y ∂μ := by
  rw [integral_sub_right_eq_self (fun Y ↦ g (r • Y)) (fun _ : L ↦ (1 : Matrix n n ℂ)),
    Measure.integral_comp_smul_of_nonneg μ g r (hR := hr.le), smul_eq_mul]

/-- **The ground energy is `O(t)`**: for `κ ≥ 0` there is a compactly supported `C¹` function with
positive `L²` norm, and there is `C ≥ 0` such that the ground energy of `-½ Δ + t² massPotential κ`
is at most `C t` for all `t ≥ 1`. -/
theorem exists_groundEnergy_le {κ : ℝ} (hκ : 0 ≤ κ) :
    (∃ ψ : (L → Matrix n n ℂ) → ℝ, IsTest ψ ∧ 0 < normSqF μ ψ) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
        groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y) ≤ C * t := by
  obtain ⟨B, hB0, hB⟩ := exists_massPotential_le_sq (n := n) (L := L) hκ
  let b₀ := bump (0 : L → Matrix n n ℂ) (half_pos one_pos : (0 : ℝ) < 1 / 2)
  let ψ : (L → Matrix n n ℂ) → ℝ := fun Y ↦ b₀ Y
  have hψ : IsTest ψ := isTest_bump 0 _
  have hψ1 : ∀ Y : L → Matrix n n ℂ, 1 < ‖Y‖ → ψ Y = 0 := fun Y hY ↦ by
    refine b₀.zero_of_le_dist ?_
    rw [dist_zero_right]
    change 2 * (1 / 2 : ℝ) ≤ ‖Y‖
    linarith
  have hN : 0 < normSqF μ ψ := by
    rw [normSqF, integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hψ.integrable_sq]
    refine (Metric.measure_ball_pos μ (0 : L → Matrix n n ℂ) (half_pos one_pos)).trans_le
      (measure_mono fun Y hY ↦ ?_)
    have : ψ Y = 1 := b₀.one_of_mem_closedBall
      (Metric.ball_subset_closedBall hY)
    simp [this]
  refine ⟨⟨ψ, hψ, hN⟩, ?_⟩
  set A := ∫ Y, (1 / 2 * sqF (grad ψ Y) + B * ψ Y ^ 2) ∂μ with hA
  have hA0 : 0 ≤ A := formOf_nonneg (W := fun _ ↦ B) (fun _ ↦ hB0) ψ
  refine ⟨A / normSqF μ ψ, by positivity, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := by linarith
  set r := √t with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 ht0
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 ht
  have hr2 : r ^ 2 = t := Real.sq_sqrt ht0.le
  have hT := isTest_rescale hψ hr0.ne'
  set d := (r ^ Module.finrank ℝ (L → Matrix n n ℂ))⁻¹ with hd
  have hd0 : 0 < d := by positivity
  have hNr : normSqF μ (rescale r ψ) = d * normSqF μ ψ :=
    integral_rescale (fun Y ↦ ψ Y ^ 2) hr0
  have hVc := continuous_massPotential (n := n) (L := L) κ
  refine groundEnergy_le (fun Y ↦ mul_nonneg (sq_nonneg t) (massPotential_nonneg hκ Y)) hT
    (by rw [hNr]; positivity) ?_
  have hi : Integrable (fun Y ↦ 1 / 2 * sqF (grad ψ Y) + B * ψ Y ^ 2) μ :=
    hψ.integrable_form (W := fun _ ↦ B) continuous_const
  have hir : Integrable (fun Y ↦ t * (1 / 2 * sqF (grad ψ (r • (Y - fun _ ↦ 1))) +
      B * ψ (r • (Y - fun _ ↦ 1)) ^ 2)) μ := by
    have h1 := (hi.comp_smul hr0.ne').comp_sub_right (fun _ : L ↦ (1 : Matrix n n ℂ))
    exact h1.const_mul t
  have h1 : formOf μ (fun Y ↦ t ^ 2 * massPotential κ Y) (rescale r ψ) ≤ t * (d * A) := by
    have h2 := integral_rescale (μ := μ) (fun Y ↦ 1 / 2 * sqF (grad ψ Y) + B * ψ Y ^ 2) hr0
    rw [hA, hd, ← h2, ← integral_const_mul]
    refine integral_mono (hT.integrable_form (continuous_const.mul hVc)) hir fun Y ↦ ?_
    simp only
    rw [grad_rescale hψ.contDiff, sqF_smul, hr2]
    have h3 : t ^ 2 * massPotential κ Y * rescale r ψ Y ^ 2 ≤
        t * (B * ψ (r • (Y - fun _ ↦ 1)) ^ 2) := by
      rcases le_or_gt ‖r • (Y - fun _ ↦ (1 : Matrix n n ℂ))‖ 1 with h | h
      · have h4 : r * ‖Y - fun _ ↦ (1 : Matrix n n ℂ)‖ ≤ 1 := by
          rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hr0] at h
        have hn := norm_nonneg (Y - fun _ ↦ (1 : Matrix n n ℂ))
        have h5 : ‖Y - fun _ ↦ (1 : Matrix n n ℂ)‖ ≤ 1 := by nlinarith
        have h6 : t * massPotential κ Y ≤ B := by
          have h7 : t * ‖Y - fun _ ↦ (1 : Matrix n n ℂ)‖ ^ 2 ≤ 1 := by
            rw [← hr2, ← mul_pow]; exact pow_le_one₀ (by positivity) h4
          calc _ ≤ t * (B * ‖Y - fun _ ↦ (1 : Matrix n n ℂ)‖ ^ 2) := by gcongr; exact hB Y h5
            _ = B * (t * ‖Y - fun _ ↦ (1 : Matrix n n ℂ)‖ ^ 2) := by ring
            _ ≤ B * 1 := by gcongr
            _ = B := mul_one _
        have h8 : 0 ≤ t * ψ (r • (Y - fun _ ↦ 1)) ^ 2 := by positivity
        rw [rescale]
        nlinarith [mul_le_mul_of_nonneg_right h6 h8]
      · rw [rescale, hψ1 _ h]; simp
    linarith
  refine h1.trans (le_of_eq ?_)
  rw [hNr]
  field_simp

end LGT.Orbifold

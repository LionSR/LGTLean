/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TransferMatrix.HeatFamily

/-!
# Bounds on the loop kernel at small times

For a heat family `p` on `SU(N)` (`LGT.TransferMatrix.IsHeatFamily`) and `s ≤ 1`, with the loop
kernel `K_s(x, y) = ∫ p_s(x u y⁻¹ u⁻¹) dν(u) ≤ p_s(1)`:

* `K_s ≥ p_s(1) / 2` on a ball of radius `ε √s`, whose measure is at least `c / p_s(1)`;
* `p_s(u) ‖u - 1‖² ≤ C s p_s(1)`

(`LGT.TransferMatrix.IsHeatFamily.exists_estimates`). No Gaussian upper bound is used: the second
bound follows from the semigroup property and the second moment.
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.TransferMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  {ν : Measure (specialUnitaryGroup n ℂ)} [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

theorem dist1_inv (u : specialUnitaryGroup n ℂ) : dist1 u⁻¹ = dist1 u := by
  have h1 := dist1_inv_mul u 1
  rw [mul_one] at h1
  rw [h1, dist1, norm_sub_rev]
  rfl

theorem dist1_conj (g u : specialUnitaryGroup n ℂ) : dist1 (g * u * g⁻¹) = dist1 u := by
  have h1 : (g : Matrix n n ℂ) * (g : Matrix n n ℂ)ᴴ = 1 := Orbifold.unitary_right g
  have e : ((g * u * g⁻¹ : specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1 =
      (g : Matrix n n ℂ) * ((u : Matrix n n ℂ) - 1) * (g : Matrix n n ℂ)ᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1]
    rfl
  rw [dist1, e, Orbifold.norm_mul_unitary
    (by rw [conjTranspose_conjTranspose]; exact Orbifold.unitary_left g),
    Orbifold.norm_unitary_mul (Orbifold.unitary_left g), dist1]

variable (ν) in
/-- **The measure of balls is doubling.** -/
theorem exists_groupBall_le (c : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r →
    ν.real (groupBall (n := n) (c * r)) ≤ C * ν.real (groupBall (n := n) r) := by
  obtain ⟨C, hC, h⟩ := exists_integral_gaussian_le (n := n) ν
  refine ⟨Real.exp (c ^ 2 / 2) * C, by positivity, fun r hr ↦ ?_⟩
  have h1 := (mul_measureReal_le (n := n) ν hr c).trans (h r hr)
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
  rw [mul_assoc]
  exact h1

namespace IsHeatFamily

variable {p : ℝ → specialUnitaryGroup n ℂ → ℝ} (hp : IsHeatFamily ν p) {s : ℝ}

include hp

theorem one_le (hs : 0 < s) : 1 ≤ p s 1 := by
  calc (1 : ℝ) = ∫ u, p s u ∂ν := (hp.integral_eq_one s hs).symm
    _ ≤ ∫ _ : specialUnitaryGroup n ℂ, p s 1 ∂ν :=
        integral_mono (integrable_of_continuous_group ν (hp.continuous s hs))
          (integrable_const _) (hp.le_one s hs)
    _ = _ := by simp

/-- **The lower bound on the diagonal.** -/
theorem exists_lower : ∃ c : ℝ, 0 < c ∧ ∀ s, 0 < s → c ≤ p s 1 * ν.real (groupBall (√s)) := by
  obtain ⟨C, hC, hm⟩ := hp.moment
  set R := √(2 * C) with hR
  have hR2 : R ^ 2 = 2 * C := Real.sq_sqrt (by positivity)
  have hR0 : 0 < R := Real.sqrt_pos.2 (by positivity)
  obtain ⟨C', hC', hd⟩ := exists_groupBall_le (n := n) ν R
  refine ⟨1 / (2 * C'), by positivity, fun s hs ↦ ?_⟩
  have hs' : 0 < √s := Real.sqrt_pos.2 hs
  have hms := (isClosed_groupBall (n := n) (R * √s)).measurableSet
  have h1 : ∀ u, p s u ≤ (groupBall (R * √s)).indicator (fun _ ↦ p s 1) u +
      p s u * dist1 u ^ 2 / (2 * C * s) := fun u ↦ by
    have h2 := hp.nonneg s hs u
    by_cases hu : u ∈ groupBall (R * √s)
    · rw [indicator_of_mem hu]
      have : 0 ≤ p s u * dist1 u ^ 2 / (2 * C * s) := by positivity
      linarith [hp.le_one s hs u]
    · rw [indicator_of_notMem hu, zero_add, le_div_iff₀ (by positivity)]
      have h3 : R * √s ≤ dist1 u := (not_le.1 hu).le
      have h4 : 2 * C * s ≤ dist1 u ^ 2 := by
        calc 2 * C * s = (R * √s) ^ 2 := by rw [mul_pow, hR2, Real.sq_sqrt hs.le]
          _ ≤ _ := by gcongr
      gcongr
  have hc := hp.continuous s hs
  have hi1 := integrable_of_continuous_group ν hc
  have hi2 : Integrable (fun u ↦ p s u * dist1 u ^ 2 / (2 * C * s)) ν :=
    integrable_of_continuous_group ν ((hc.mul (continuous_dist1.pow 2)).div_const _)
  have hi3 : Integrable ((groupBall (R * √s)).indicator fun _ ↦ p s 1) ν :=
    (integrable_const _).indicator hms
  have h2 := integral_mono hi1 (hi3.add hi2) h1
  simp only [Pi.add_apply] at h2
  rw [hp.integral_eq_one s hs, integral_add hi3 hi2, integral_indicator_const _ hms, integral_div,
    smul_eq_mul] at h2
  have h3 : (∫ u, p s u * dist1 u ^ 2 ∂ν) / (2 * C * s) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [hm s hs]
  have h4 := hd (√s) hs'
  have h5 : 0 ≤ p s 1 := hp.nonneg s hs 1
  have h6 : 1 / 2 ≤ C' * (p s 1 * ν.real (groupBall (√s))) := by
    nlinarith [mul_le_mul_of_nonneg_right h4 h5]
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The value at the identity at half the time. -/
theorem exists_half_le : ∃ C : ℝ, 0 < C ∧ ∀ s, 0 < s → s ≤ 1 → p (s / 2) 1 ≤ C * p s 1 := by
  obtain ⟨C, hC, hu⟩ := hp.upper
  obtain ⟨c, hc, hl⟩ := hp.exists_lower
  obtain ⟨C', hC', hd⟩ := exists_groupBall_le (n := n) ν (√2)
  refine ⟨C * C' / c, by positivity, fun s hs hs1 ↦ ?_⟩
  have h1 := hu (s / 2) (half_pos hs) (by linarith)
  have h2 := hl s hs
  have h3 := hd (√(s / 2)) (Real.sqrt_pos.2 (half_pos hs))
  rw [← Real.sqrt_mul zero_le_two, mul_div_cancel₀ s two_ne_zero] at h3
  have h4 : 0 < ν.real (groupBall (n := n) (√(s / 2))) :=
    groupBall_pos ν (Real.sqrt_pos.2 (half_pos hs))
  have h5 : 0 ≤ p s 1 := hp.nonneg s hs 1
  have h6 : c ≤ p s 1 * (C' * ν.real (groupBall (n := n) (√(s / 2)))) :=
    h2.trans (mul_le_mul_of_nonneg_left h3 h5)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  refine le_of_mul_le_mul_right ?_ h4
  calc _ = p (s / 2) 1 * ν.real (groupBall (√(s / 2))) * c := by ring
    _ ≤ C * (p s 1 * (C' * ν.real (groupBall (n := n) (√(s / 2))))) :=
        mul_le_mul h1 h6 hc.le hC.le
    _ = _ := by ring

/-- **The tail**: `p_s(u) ‖u - 1‖² ≤ 2 C s p_{s/2}(1)`. -/
theorem exists_tail : ∃ C : ℝ, 0 < C ∧ ∀ s, 0 < s → ∀ u,
    p s u * dist1 u ^ 2 ≤ C * s * p (s / 2) 1 := by
  obtain ⟨C, hC, hm⟩ := hp.moment
  refine ⟨2 * C, by positivity, fun s hs u ↦ ?_⟩
  have hh := half_pos hs
  have hright : ν.IsMulRightInvariant := RepFunctions.isMulRightInvariant_of_compactSpace ν
  have hinv : ν.IsInvInvariant := Orbifold.isInvInvariant_of_compactSpace _
  have h0 := hp.semigroup (s / 2) (s / 2) hh hh u
  rw [add_halves] at h0
  set q := p (s / 2) with hq
  have hqc : Continuous q := hp.continuous _ hh
  have hq0 : ∀ y, 0 ≤ q y := hp.nonneg _ hh
  have hq1 : ∀ y, q y ≤ q 1 := hp.le_one _ hh
  have hc2 : Continuous fun y : specialUnitaryGroup n ℂ ↦ y⁻¹ * u := continuous_inv.mul
    continuous_const
  have e1 : ∫ y, q (y⁻¹ * u) * dist1 (y⁻¹ * u) ^ 2 ∂ν = ∫ y, q y * dist1 y ^ 2 ∂ν := by
    have h1 := integral_inv_eq_self (fun y ↦ q (y * u) * dist1 (y * u) ^ 2) ν
    have h2 := integral_mul_right_eq_self (μ := ν) (fun y ↦ q y * dist1 y ^ 2) u
    rw [h1, h2]
  have hpt : ∀ y, q y * q (y⁻¹ * u) * dist1 u ^ 2 ≤
      2 * q 1 * (q y * dist1 y ^ 2 + q (y⁻¹ * u) * dist1 (y⁻¹ * u) ^ 2) := fun y ↦ by
    have h1 : dist1 u ≤ dist1 y + dist1 (y⁻¹ * u) := by
      have := dist1_mul_le y (y⁻¹ * u)
      rwa [mul_inv_cancel_left] at this
    have h2 : dist1 u ^ 2 ≤ 2 * (dist1 y ^ 2 + dist1 (y⁻¹ * u) ^ 2) := by
      have h3 : dist1 u ^ 2 ≤ (dist1 y + dist1 (y⁻¹ * u)) ^ 2 :=
        pow_le_pow_left₀ (dist1_nonneg u) h1 2
      nlinarith [sq_nonneg (dist1 y - dist1 (y⁻¹ * u))]
    have ha := hq0 y
    have hb := hq0 (y⁻¹ * u)
    have h4 : q y * q (y⁻¹ * u) * dist1 y ^ 2 ≤ q 1 * (q y * dist1 y ^ 2) := by
      calc _ = q (y⁻¹ * u) * (q y * dist1 y ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hq1 _) (by positivity)
    have h5 : q y * q (y⁻¹ * u) * dist1 (y⁻¹ * u) ^ 2 ≤
        q 1 * (q (y⁻¹ * u) * dist1 (y⁻¹ * u) ^ 2) := by
      calc _ = q y * (q (y⁻¹ * u) * dist1 (y⁻¹ * u) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hq1 _) (by positivity)
    calc _ ≤ q y * q (y⁻¹ * u) * (2 * (dist1 y ^ 2 + dist1 (y⁻¹ * u) ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg ha hb)
      _ ≤ _ := by linarith
  have c1 : Continuous fun y ↦ q y * dist1 y ^ 2 := hqc.mul (continuous_dist1.pow 2)
  have c2 : Continuous fun y ↦ q (y⁻¹ * u) * dist1 (y⁻¹ * u) ^ 2 := c1.comp hc2
  have c3 : Continuous fun y ↦ q y * q (y⁻¹ * u) * dist1 u ^ 2 :=
    (hqc.mul (hqc.comp hc2)).mul continuous_const
  have h1 := integral_mono (integrable_of_continuous_group ν c3)
    (((integrable_of_continuous_group ν c1).add (integrable_of_continuous_group ν c2)).const_mul
      (2 * q 1)) hpt
  rw [integral_mul_const, ← h0] at h1
  simp only [Pi.add_apply] at h1
  rw [integral_const_mul, integral_add (integrable_of_continuous_group ν c1)
    (integrable_of_continuous_group ν c2), e1] at h1
  have h2 := hm (s / 2) hh
  have h3 := hq0 1
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

/-- **The bounds on the loop kernel at small times.** -/
theorem exists_estimates : ∃ ε c C : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧ ∀ s, 0 < s → s ≤ 1 →
    (∀ x ∈ groupBall (n := n) (ε * √s), ∀ y ∈ groupBall (n := n) (ε * √s),
      p s 1 / 2 ≤ loopKernel ν p s x y) ∧
    c ≤ ν.real (groupBall (n := n) (ε * √s)) * p s 1 ∧
      ∀ u, p s u * dist1 u ^ 2 ≤ C * s * p s 1 := by
  obtain ⟨C₁, hC₁, h1⟩ := hp.exists_half_le
  obtain ⟨C₂, hC₂, h2⟩ := hp.modulus
  obtain ⟨C₃, hC₃, h3⟩ := hp.exists_tail
  obtain ⟨c, hc, h4⟩ := hp.exists_lower
  set ε := √(1 / (8 * (C₂ * C₁))) with hε
  have hε2 : ε ^ 2 = 1 / (8 * (C₂ * C₁)) := Real.sq_sqrt (by positivity)
  have hε0 : 0 < ε := Real.sqrt_pos.2 (by positivity)
  obtain ⟨C₄, hC₄, h5⟩ := exists_groupBall_le (n := n) ν ε⁻¹
  refine ⟨ε, c / C₄, C₃ * C₁, hε0, by positivity, by positivity, fun s hs hs1 ↦ ⟨?_, ?_, ?_⟩⟩
  · intro x hx y hy
    have hpt : ∀ u, p s 1 / 2 ≤ p s (x * u * y⁻¹ * u⁻¹) := fun u ↦ by
      have h6 : dist1 (x * u * y⁻¹ * u⁻¹) ≤ 2 * ε * √s := by
        have e : x * u * y⁻¹ * u⁻¹ = x * (u * y⁻¹ * u⁻¹) := by group
        rw [e]
        refine (dist1_mul_le _ _).trans ?_
        rw [dist1_conj, dist1_inv]
        have hx : dist1 x ≤ ε * √s := hx
        have hy : dist1 y ≤ ε * √s := hy
        linarith
      have h7 : dist1 (x * u * y⁻¹ * u⁻¹) ^ 2 ≤ 4 * ε ^ 2 * s := by
        calc _ ≤ (2 * ε * √s) ^ 2 := pow_le_pow_left₀ (dist1_nonneg _) h6 2
          _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hs.le]; ring
      have h8 := h2 s hs hs1 (x * u * y⁻¹ * u⁻¹)
      have h9 := h1 s hs hs1
      have h10 : 0 ≤ p s 1 := hp.nonneg s hs 1
      have h11 : C₂ * dist1 (x * u * y⁻¹ * u⁻¹) ^ 2 / s * p (s / 2) 1 ≤ p s 1 / 2 := by
        calc _ ≤ C₂ * (4 * ε ^ 2 * s) / s * (C₁ * p s 1) :=
              mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h7 hC₂.le) hs.le) h9
                (hp.nonneg _ (half_pos hs) 1) (by positivity)
          _ = _ := by
              rw [hε2]
              field_simp
              ring
      linarith
    calc p s 1 / 2 = ∫ _ : specialUnitaryGroup n ℂ, p s 1 / 2 ∂ν := by simp
      _ ≤ _ := integral_mono (integrable_const _)
        (integrable_of_continuous_group ν (hp.continuous_integrand hs x y)) hpt
  · have h6 := h5 (ε * √s) (mul_pos hε0 (Real.sqrt_pos.2 hs))
    rw [inv_mul_cancel_left₀ hε0.ne'] at h6
    have h7 := h4 s hs
    have h8 : 0 ≤ p s 1 := hp.nonneg s hs 1
    rw [div_le_iff₀ hC₄]
    nlinarith [mul_le_mul_of_nonneg_left h6 h8]
  · intro u
    have h6 := h1 s hs hs1
    calc _ ≤ C₃ * s * p (s / 2) 1 := h3 s hs u
      _ ≤ C₃ * s * (C₁ * p s 1) := by gcongr
      _ = _ := by ring

end IsHeatFamily

end LGT.TransferMatrix

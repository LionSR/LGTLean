/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ExteriorFlux.MagneticCoefficient
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp

/-!
# Fixed and proportional charge limits of the DPRV coefficient

We keep the dependence on the fraction of colors explicit, then expand
at fixed charge. The expansion has a continuous remainder after the
cubic power of the inverse rank is factored out.
-/

open Filter Topology

noncomputable section

namespace LGT.YangMills.DPRV

private def den (x y : ℝ) : ℝ :=
  (1 - x ^ 2) * (1 + x) * (2 - 2 * x - y) * (2 - 2 * x ^ 2 + x * (1 - y))

private theorem normalized_channel {n : ℝ} (hn : 0 < n) (a : ℝ) :
    -(16 * n ^ 3 / plaquetteGap n) * (1 / (lowerGap n a * upperGap n a)) =
      -8 / den n⁻¹ (a / n) := by
  have h : den n⁻¹ (a / n) =
      plaquetteGap n * (lowerGap n a * upperGap n a) / (2 * n ^ 3) := by
    unfold den lowerGap upperGap plaquetteGap
    field_simp
    ring
  rw [h, div_div_eq_mul_div, ← neg_div, div_mul_div_comm]
  ring

/-- The same expression with dimensionless variables `1/N` and `a/N`. -/
private theorem e4_normalized {n a : ℝ} (ha : 1 ≤ a) (ha' : a ≤ n - 1) :
    e4 n a = -8 / den n⁻¹ (a / n) + -8 / den n⁻¹ (1 - a / n) := by
  have hn : 0 < n := by linarith
  rw [e4_eq_response ha ha', response, mul_add, normalized_channel hn, normalized_channel hn,
    sub_div, div_self hn.ne']

/-- **Proportional-charge limit.** This applies also to sublinear charges
and charges equivalent to them by conjugation. -/
theorem tendsto_e4_of_ratio {ι : Type*} {l : Filter ι} {N k : ι → ℝ} {ρ : ℝ}
    (hN : Tendsto N l atTop) (hk : ∀ᶠ i in l, 1 ≤ k i ∧ k i ≤ N i - 1)
    (hr : Tendsto (fun i ↦ k i / N i) l (𝓝 ρ)) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun i ↦ e4 (N i) (k i)) l (𝓝 (-12 / (2 + ρ * (1 - ρ)))) := by
  have hn := hN.inv_tendsto_atTop
  have hd {y : ι → ℝ} {z : ℝ} (hy : Tendsto y l (𝓝 z)) (hz : z ≤ 1) :
      Tendsto (fun i ↦ -8 / den (N i)⁻¹ (y i)) l (𝓝 (-8 / den 0 z)) := by
    apply tendsto_const_nhds.div
    · unfold den
      exact ((tendsto_const_nhds.sub (hn.pow 2)).mul
        (tendsto_const_nhds.add hn) |>.mul
        ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hn)).sub hy)).mul
        ((tendsto_const_nhds.sub (tendsto_const_nhds.mul (hn.pow 2))).add
          (hn.mul (tendsto_const_nhds.sub hy)))
    · simp [den, show (2 : ℝ) - z ≠ 0 by linarith]
  have h := (hd hr hρ.2).add (hd (z := 1 - ρ) (tendsto_const_nhds.sub hr)
    (by linarith only [hρ.1]))
  have he : -8 / den 0 ρ + -8 / den 0 (1 - ρ) = -12 / (2 + ρ * (1 - ρ)) := by
    have h₁ : 0 < 2 - ρ := by linarith only [hρ.2]
    have h₂ : 0 < 2 - (1 - ρ) := by linarith only [hρ.1]
    have h₃ : 0 < 2 + ρ * (1 - ρ) :=
      add_pos_of_pos_of_nonneg two_pos (mul_nonneg hρ.1 (sub_nonneg.mpr hρ.2))
    unfold den
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, sub_zero, add_zero, one_mul]
    field_simp
    ring
  rw [he] at h
  exact h.congr' (hk.mono fun i hi ↦ (e4_normalized hi.1 hi.2).symm)

private theorem reciprocal_expansion {d r : ℝ → ℝ} {A B C : ℝ}
    (hA : A ≠ 0) (hd : ContinuousAt d 0) (hr : ContinuousAt r 0)
    (he : ∀ x, d x = A + B * x + C * x ^ 2 + x ^ 3 * r x) :
    ∃ f : ℝ → ℝ, ContinuousAt f 0 ∧ ∀ᶠ x in 𝓝 (0 : ℝ),
      -8 / d x = -8 / A + 8 * B / A ^ 2 * x + 8 * (C * A - B ^ 2) / A ^ 3 * x ^ 2 +
        x ^ 3 * f x := by
  let v := 8 * B / A ^ 2
  let w := 8 * (C * A - B ^ 2) / A ^ 3
  let p := fun x : ℝ ↦ -8 / A + v * x + w * x ^ 2
  let q := fun x ↦ v * C + w * B + w * C * x + p x * r x
  have h₀ : d 0 ≠ 0 := by simpa [he] using hA
  refine ⟨fun x ↦ -q x / d x, ?_, ?_⟩
  · unfold q p
    exact ContinuousAt.div (f := fun x ↦ -q x) (by unfold q p; fun_prop) hd h₀
  filter_upwards [hd.eventually_ne h₀] with x hx
  have h : p x * d x = -8 + x ^ 3 * q x := by
    rw [he]
    unfold q p v w
    field_simp
    ring
  change -8 / d x = p x + x ^ 3 * (-q x / d x)
  rw [← mul_div_assoc, div_eq_iff hx, add_mul, div_mul_cancel₀ _ hx, h]
  ring

/-- **Expansion at any fixed charge, with a continuous remainder.**
The second-order coefficient depends quadratically on the charge. -/
theorem e4_fixed_charge {a : ℝ} (ha : 1 ≤ a) :
    ∃ r : ℝ → ℝ, ContinuousAt r 0 ∧ ∀ᶠ n : ℝ in atTop,
      e4 n a = -6 + 3 * (a - 1) * n⁻¹ +
        (-9 * a ^ 2 + 25 * a - 53) / 2 * n⁻¹ ^ 2 + n⁻¹ ^ 3 * r n⁻¹ := by
  have h₁ := reciprocal_expansion (d := fun x ↦ den x (a * x))
    (A := 4) (B := 2 - 2 * a) (C := -12 - 5 * a)
    (r := fun x ↦ (-4 + 3 * a + a ^ 2) + (12 + 9 * a + a ^ 2) * x +
      (2 - a - a ^ 2) * x ^ 2 - (a + 2) ^ 2 * x ^ 3)
    (by norm_num) (by unfold den; fun_prop) (by fun_prop) (by intro x; unfold den; ring)
  have h₂ := reciprocal_expansion (d := fun x ↦ den x (1 - a * x))
    (A := 2) (B := -2 + 2 * a) (C := -8 + 3 * a)
    (r := fun x ↦ (4 - 5 * a + a ^ 2) + (10 - 7 * a + a ^ 2) * x +
      (-2 + 3 * a - a ^ 2) * x ^ 2 - (a - 2) ^ 2 * x ^ 3)
    (by norm_num) (by unfold den; fun_prop) (by fun_prop) (by intro x; unfold den; ring)
  obtain ⟨r, hr, hr'⟩ := h₁
  obtain ⟨s, hs, hs'⟩ := h₂
  have hi : Tendsto (fun n : ℝ ↦ n⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  refine ⟨fun x ↦ r x + s x, hr.add hs, ?_⟩
  filter_upwards [eventually_ge_atTop (a + 1), hi.eventually hr', hi.eventually hs']
    with n hn h₁ h₂
  rw [e4_normalized ha (by linarith : a ≤ n - 1), div_eq_mul_inv a, h₁, h₂]
  ring

/-- **Local fix.** The exact coefficient of arXiv:hep-th/0111090v3,
(3.10)–(3.11), gives `3/N - 1/N²` for the first two terms in (3.14).
See `docs/paper-gaps/dprv02_string_coefficient.tex`. -/
theorem e4_two_sub_one :
    ∃ r : ℝ → ℝ, ContinuousAt r 0 ∧ ∀ᶠ n : ℝ in atTop,
      e4 n 2 - e4 n 1 = 3 / n - 1 / n ^ 2 + n⁻¹ ^ 3 * r n⁻¹ := by
  obtain ⟨r, hr, hr'⟩ := e4_fixed_charge (a := 2) (by norm_num)
  obtain ⟨s, hs, hs'⟩ := e4_fixed_charge (a := 1) le_rfl
  refine ⟨fun x ↦ r x - s x, hr.sub hs, ?_⟩
  filter_upwards [hr', hs'] with n hn hm
  rw [hn, hm]
  ring

/-- The rational function printed in the first line of (3.14) agrees
exactly with the four-channel formula of arXiv:hep-th/0111090v3. -/
theorem e4_two_sub_one_eq {n : ℝ} (hn : 4 ≤ n) :
    e4 n 2 - e4 n 1 =
      4 * n ^ 3 * (n - 3) * (12 * n ^ 6 + 14 * n ^ 5 - 46 * n ^ 4 -
        47 * n ^ 3 + 61 * n ^ 2 + 34 * n - 24) /
      ((n - 2) * (2 * n - 3) * (2 * n + 3) * (n ^ 2 - 1) ^ 2 *
        (2 * n ^ 2 - 1) * (2 * n ^ 2 + n - 4)) := by
  have h : 0 < n := by linarith
  have h₁ : 0 < n - 1 := by linarith
  have h₂ : 0 < n - 2 := by linarith
  have h₃ : 0 < 2 * n - 3 := by linarith
  have h₄ : 0 < 2 * n ^ 2 - 1 := by nlinarith
  have h₅ : 0 < 2 * n ^ 2 + n - 4 := by linarith only [hn, h₄]
  rw [e4_eq_response (a := 2) (by norm_num) (by linarith : (2 : ℝ) ≤ n - 1),
    e4_eq_response le_rfl (by linarith : (1 : ℝ) ≤ n - 1)]
  have hL (a : ℝ) : lowerGap n a = (n + 1) * (2 * (n - 1) - a) / n := by
    unfold lowerGap plaquetteGap
    ring
  have hU (a : ℝ) : upperGap n a = (2 * (n ^ 2 - 1) + (n - a)) / n := by
    unfold upperGap plaquetteGap
    ring
  unfold response
  simp only [hL, hU, plaquetteGap]
  rw [show 2 * (n - 1) - 2 = 2 * (n - 2) by ring,
    show 2 * (n - 1) - 1 = 2 * n - 3 by ring,
    show 2 * (n - 1) - (n - 2) = n by ring,
    show 2 * (n - 1) - (n - 1) = n - 1 by ring,
    show 2 * (n ^ 2 - 1) + (n - 2) = 2 * n ^ 2 + n - 4 by ring,
    show 2 * (n ^ 2 - 1) + (n - 1) = (n - 1) * (2 * n + 3) by ring,
    show 2 * (n ^ 2 - 1) + (n - (n - 2)) = 2 * n ^ 2 by ring,
    show 2 * (n ^ 2 - 1) + (n - (n - 1)) = 2 * n ^ 2 - 1 by ring,
    show n ^ 2 - 1 = (n - 1) * (n + 1) by ring]
  generalize he₃ : 2 * n - 3 = u at h₃ ⊢
  generalize he₄ : 2 * n ^ 2 - 1 = v at h₄ ⊢
  generalize he₅ : 2 * n ^ 2 + n - 4 = w at h₅ ⊢
  field_simp
  subst u v w
  ring

/-- The leading correction for any fixed charge, compared to the defining
charge. For charge two the limit is three. -/
theorem tendsto_mul_e4_sub_one {a : ℝ} (ha : 1 ≤ a) :
    Tendsto (fun n : ℝ ↦ n * (e4 n a - e4 n 1)) atTop (𝓝 (3 * (a - 1))) := by
  obtain ⟨r, hr, hr'⟩ := e4_fixed_charge ha
  obtain ⟨s, hs, hs'⟩ := e4_fixed_charge (a := 1) le_rfl
  have hi : Tendsto (fun n : ℝ ↦ n⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  let b := (-9 * a ^ 2 + 25 * a - 16) / 2
  have ht : Tendsto (fun n : ℝ ↦ 3 * (a - 1) + b * n⁻¹ + n⁻¹ ^ 2 * (r n⁻¹ - s n⁻¹))
      atTop (𝓝 (3 * (a - 1))) := by
    have hr₀ := hr.tendsto.comp hi
    have hs₀ := hs.tendsto.comp hi
    simpa only [Function.comp_apply, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_mul,
      add_zero] using
      ((tendsto_const_nhds (x := 3 * (a - 1))).add ((tendsto_const_nhds (x := b)).mul hi)).add
        ((hi.pow 2).mul (hr₀.sub hs₀))
  apply ht.congr'
  filter_upwards [hr', hs', eventually_gt_atTop (0 : ℝ)] with n hn hm h
  rw [hn, hm]
  unfold b
  field_simp
  ring


end LGT.YangMills.DPRV

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Examples.IsingBoundary.CriticalClosing

/-!
# Locating the onset of residual magnetization without an infinite-volume limit

The finite criterion rules out residual order at weaker coupling. Its
failure, followed by any strict increase in the ratio of interactions
to field, gives long-range order on even tori. Comparing energies on
different sizes then gives residual order on the odd tori used in the
magnetization limit. Thus the infimum is fixed without assuming existence
of the limit or specifying the behaviour at the endpoint.
-/

open Filter Topology Matrix

noncomputable section

namespace LGT.Ising.Boundary
open GroupElement Z2 FieldResponse

variable {a b β ρ : ℝ}

theorem residual_of_failure (ha : 0 < a) (hβ : β < 0)
    (hno : ¬ HasFiniteCriterion a β) (hρ : 1 < ρ) :
    ResidualOrder (ρ * a) (-(2 * (β / ρ))) := by
  obtain ⟨c, hc, L₀, hL⟩ := exists_torus_order ha hβ hno hρ
  have hρ' : 0 < ρ := by linarith
  have hb : 0 < -(2 * (β / ρ)) :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (by norm_num) (div_neg_of_neg_of_pos hβ hρ'))
  refine residual_of_order (mul_pos hρ' ha).le hb hc ?_
  rw [frequently_atTop]
  intro n
  let L := 2 * (n + L₀ + 1)
  have he : Even L := ⟨n + L₀ + 1, by unfold L; omega⟩
  refine ⟨L, by unfold L; omega, ?_⟩
  intro _
  obtain ⟨i, hi⟩ := Finite.exists_max
    (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) (ρ * a) (-(2 * (β / ρ)))).eigenvalues
  refine ⟨i, hi, spin_lower (a := ρ * a) (b := -(2 * (β / ρ))) (i := i) ?_⟩
  intro p q
  refine ge_of_tendsto (tendsto_thermalPair hb hi p q) ?_
  filter_upwards [hL L he (by unfold L; omega), eventually_gt_atTop 0] with T ht hT
  refine ge_of_tendsto (tendsto_timePair _ _ hT p q) ?_
  filter_upwards [ht] with m hm
  exact hm _ (time_eq hT m) _ _ rfl

variable {l : ℝ}

/-- Every strict increase above a threshold for the finite criterion gives
residual order with the original field. -/
theorem residual_above (hc : ∀ {a β : ℝ}, 0 < a → β < 0 →
    HasFiniteCriterion a β → a < l * |β|) (ha : 0 < a) (hβ : β < 0)
    (hlt : l * |β| < a) : ResidualOrder a (2 * |β|) := by
  have hs : ∀ᶠ r : ℝ in 𝓝[>] 1, l * |r * β| * r < a := by
    have H : Continuous fun r : ℝ ↦ l * |r * β| * r := by fun_prop
    exact ((H.tendsto 1).eventually_lt_const (by simpa using hlt)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨r, hr, h⟩ := (hs.and self_mem_nhdsWithin).exists
  change 1 < r at h
  have hr' : 0 < r := by linarith
  have han := div_pos ha hr'
  have hbn := mul_neg_of_pos_of_neg hr' hβ
  have hno : ¬ HasFiniteCriterion (a / r) (r * β) :=
    fun hu ↦ ((lt_div_iff₀ hr').mpr hr).not_ge (hc han hbn hu).le
  have hres := residual_of_failure han hbn hno h
  rw [mul_div_cancel₀ _ hr'.ne', mul_div_cancel_left₀ _ hr'.ne'] at hres
  rwa [abs_of_neg hβ, mul_neg]

private theorem onset_eq {S : Set ℝ} {a : ℝ} (h₁ : ∀ x ∈ S, a ≤ x)
    (h₂ : ∀ x, a < x → x ∈ S) : sInf S = a := by
  have hn : S.Nonempty := ⟨a + 1, h₂ _ (lt_add_one a)⟩
  refine le_antisymm ?_ (le_csInf hn h₁)
  by_contra! h
  obtain ⟨x, hx, hx'⟩ := exists_between h
  exact hx'.not_ge (csInf_le ⟨a, h₁⟩ (h₂ x hx))

/-- The order defined by estimates at positive longitudinal field starts
at exactly the loss of topological order. No hypothesis is made about
convergence of magnetizations as the size tends to infinity. -/
theorem exists_sharp_residual : ∃ l : ℝ, 0 < l ∧ ∀ {β : ℝ}, β < 0 →
    (∀ a > 0, HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
    (∀ a ≥ 0, a < l * |β| → ¬ ResidualOrder a (2 * |β|)) ∧
    (∀ a, l * |β| < a → ResidualOrder a (2 * |β|)) ∧
    sInf {a | 0 ≤ a ∧ ResidualOrder a (2 * |β|)} = l * |β| := by
  obtain ⟨l, hl, h⟩ := sharp_criterion_iff
  refine ⟨l, hl, fun {β} hβ ↦ ?_⟩
  have hp := mul_pos hl (abs_pos.mpr hβ.ne)
  have hlo (a : ℝ) (ha : 0 ≤ a) (hlt : a < l * |β|) : ¬ ResidualOrder a (2 * |β|) := by
    refine no_residual_of_criterion ha hβ ?_ (by rw [abs_of_neg hβ, mul_neg])
    rcases ha.eq_or_lt with h₀ | h₀
    · subst a
      exact hasFiniteCriterion_of_le le_rfl hβ (by linarith)
    exact (h h₀ hβ).2.mpr hlt
  have hhi (a : ℝ) (hlt : l * |β| < a) : ResidualOrder a (2 * |β|) :=
    residual_above (fun hx hy ↦ (h hx hy).2.mp) (hp.trans hlt) hβ hlt
  exact ⟨fun _ ha ↦ (h ha hβ).1, hlo, hhi,
    onset_eq (fun a ha ↦ le_of_not_gt fun hlt ↦ hlo a ha.1 hlt ha.2)
      (fun a hlt ↦ ⟨(hp.trans hlt).le, hhi a hlt⟩)⟩

/-- If the thermal and thermodynamic limits exist, the infimum in the
magnetization definition of the critical point is the gauge threshold.
This identification does not require the value of the magnetization there.
The order of limits is the one in arXiv:1405.6946v2, equation (3), with
periodic squares as in arXiv:0901.0328v2, equation (6.1). -/
theorem exists_sharp_magnetization : ∃ l : ℝ, 0 < l ∧ ∀ {β : ℝ}, β < 0 →
    (∀ a > 0, HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
    ∀ M : ℝ → ℝ, (∀ a ≥ 0, IsResidualMagnetization a (2 * |β|) (M a)) →
      sInf {a | 0 ≤ a ∧ 0 < M a} = l * |β| := by
  obtain ⟨l, hl, h⟩ := exists_sharp_residual
  refine ⟨l, hl, fun {β} hβ ↦ ⟨(h hβ).1, fun M hm ↦ ?_⟩⟩
  have hs : {a | 0 ≤ a ∧ 0 < M a} = {a | 0 ≤ a ∧ ResidualOrder a (2 * |β|)} := by
    ext a
    exact and_congr_right fun ha ↦
      ((hm a ha).order_iff (mul_pos two_pos (abs_pos.mpr hβ.ne))).symm
  rw [hs]
  exact (h hβ).2.2.2

end LGT.Ising.Boundary

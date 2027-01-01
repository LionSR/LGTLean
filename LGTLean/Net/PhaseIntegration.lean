/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PhasePressure

/-!
# Integrating the two phase estimates up to a common coupling

Both unnormalized sums are genuine continuous-time matrix traces or
differences of such traces. Only ordinary untwisted tori occur in the
local comparison hypotheses away from the integration endpoints.
-/

open Filter Topology Set

noncomputable section

namespace LGT.SpaceTime

variable {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]
  {M R : ℕ} [NeZero M] {a b η l r : ℝ} {γ : Fin 2 → K} {k : K}

/-- Two ordinary, off-critical local comparisons. The reference volume may
depend on the distance from the transition. -/
def StableBoxes (K : Type*) [CommGroup K] [Fintype K] (a b l r : ℝ)
    (R : ℕ) (η : ℝ) : Prop :=
  (∀ x ∈ Ico l 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc l x,
    NearBoxRate K (2 * (n + 1)) (a * Real.exp t) b R true η) ∧
  (∀ x ∈ Ioc 0 r, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc x r,
    NearBoxRate K (2 * (n + 1)) (a * Real.exp t) b R false η)

/-- Normalize a phase by the limiting pressure per spacetime cell. -/
def bulkPhase (M : ℕ) [NeZero M] (γ : Fin 2 → K) (k : K) (u : Bool)
    (a b : ℝ) (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-((M : ℝ) ^ 3) * p t) * phaseTrace M γ k u a b t

/-- **Propagation from the two ends of the interval.** All estimates can be
additive relative to the unrestricted partition function. There are no
hypotheses on the relative masses in the interior of the interval. -/
theorem bulkPhase_at_corner (ha : 0 < a) (hb : 0 < b) (hl : l < 0) (hr : 0 < r)
    (hM : 2 * (R + 1) < M) (hR : 3 < R) (h : γ ≠ 1 ∨ k ≠ 1)
    (hη : 0 ≤ η) (hsmall : 2 * (M ^ 3 * η) * (r - l) ≤ 1 / 2)
    (hm : ∀ t ∈ Icc l r, ∀ᶠ m : ℕ in atTop, ∀ [NeZero m],
      PhaseRates K M m (Fintype.card K) (a * Real.exp t) b R (M ^ 3 * η))
    (hs : StableBoxes K a b l r R η)
    {p : ℝ → ℝ} (hp : ContinuousAt p 0) (hlim : ∀ t ∈ Icc l r,
      Tendsto (fun n : ℕ ↦ cellPressure K (2 * (n + 1)) (a * Real.exp t) b) atTop (𝓝 (p t)))
    (hD : bulkPhase M γ k true a b p l < 2)
    (hA : bulkPhase M γ k false a b p r < Fintype.card K + (1 : ℝ)) :
    let C := 2 * (M ^ 3 * η) * (4 * (Fintype.card K + (1 : ℝ)))
    let D := bulkPhase M γ k true a b p
    let A := bulkPhase M γ k false a b p
    |D 0 - D l| ≤ C * (0 - l) ∧ |A 0 - A r| ≤ C * (r - 0) := by
  intro C D A
  let f := fun (n : ℕ) (u : Bool) ↦ normalizedPhase M (2 * (n + 1)) γ k u a b
  have ht (u : Bool) (t : ℝ) (ht : t ∈ Icc l r) :
      Tendsto (fun n ↦ f n u t) atTop (𝓝 (bulkPhase M γ k u a b p t)) :=
    ((hlim t ht).const_mul (-((M : ℝ) ^ 3))).rexp.mul_const _
  have hc (u : Bool) : ContinuousAt (bulkPhase M γ k u a b p) 0 :=
    (continuousAt_const.mul hp).rexp.mul (differentiableAt_phaseTrace _ _ _ _ _ _).continuousAt
  have hlr := hl.le.trans hr.le
  have hN : ∀ᶠ n : ℕ in atTop, 2 * (R + 1) < 2 * (n + 1) := by
    filter_upwards [eventually_gt_atTop R] with n hn
    omega
  have hq : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
  refine PhaseComparison.at_corner (d := fun n ↦ f n true) (a := fun n ↦ f n false)
    hl hr hq (by positivity) hsmall ?_ ?_ ?_ (ht true) (ht false) (hc true) (hc false)
  · filter_upwards [hN, (ht true l ⟨le_rfl, hlr⟩).eventually (gt_mem_nhds hD),
      (ht false r ⟨hlr, le_rfl⟩).eventually (gt_mem_nhds hA)] with n hn hd hw
    refine ⟨⟨fun t _ ↦ (hasDerivAt_normalizedPhase _ _ _ _ _ _ _ _).differentiableAt,
      fun t _ ↦ (hasDerivAt_normalizedPhase _ _ _ _ _ _ _ _).differentiableAt,
      fun t h₁ ↦ ?_, fun t h₁ ↦ ?_⟩, hd.le, hw.le⟩
    · exact (normalizedPhase_deriv ha hb t hM hn hR h true hη (hm t h₁)).1
    · exact (normalizedPhase_deriv ha hb t hM hn hR h false hη (hm t h₁)).1
  · intro x hx
    filter_upwards [hN, hs.1 x hx] with n hn h₁ t h₂
    have hu := hm t ⟨h₂.1, h₂.2.trans (hx.2.trans hr).le⟩
    exact (abs_le.mp ((normalizedPhase_deriv ha hb t hM hn hR h true hη hu).2 (h₁ t h₂))).1
  · intro x hx
    filter_upwards [hN, hs.2 x hx] with n hn h₁ t h₂
    have hu := hm t ⟨(hl.trans hx.1).le.trans h₂.1, h₂.2⟩
    exact (abs_le.mp ((normalizedPhase_deriv ha hb t hM hn hR h false hη hu).2 (h₁ t h₂))).2

end LGT.SpaceTime

end

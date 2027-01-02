/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PhasePressure

/-!
# The two phases at the transition, by integration of their derivatives

Let `K` be a finite abelian group and consider the quantum Potts model on the `M × M` torus with the
inverse temperature `M`, at the couplings `(a e^t, b)`. For a nontrivial twist `(γ, k)` let `D₀(t)`
be the trace with this twist and `A₀(t) = Z(t) - D₀(t)`, where `Z(t)` is the trace without twist
(`phaseTrace`, with `u = true` and `u = false`). Let `p(t)` be the limit of the pressure
`N⁻³ log Z_N(t)` for even `N`, and put `D = e^{-M³ p} D₀`, `A = e^{-M³ p} A₀` (`bulkPhase`).

The theorem compares `D(0)` with `D(l)` for `l < 0`, and `A(0)` with `A(r)` for `r > 0`. Under the
following hypotheses, both change at most by `8 M³ η (|K| + 1)` times the length of the interval:

* the logarithmic derivatives of `D₀` and `A₀` are, up to the error `M³ η` relative to `Z`, the free
  and the wired rate of open spatial bonds in boxes of radius `R` (`PhaseRates`);
* on `[l, 0)` large tori without twist have the free rate, and on `(0, r]` the wired rate, up to the
  relative error `η` (`StableBoxes`);
* `D(l) < 2`, `A(r) < |K| + 1`, `η ≥ 0` and `4 M³ η (r - l) ≤ 1`;
* `R > 3`, `M > 2 (R + 1)`, and `p` is continuous at `0`.

No lower bound of `D` or `A` inside the interval is assumed. The hypotheses are not proved here.

## Main definitions

* `LGT.SpaceTime.StableBoxes`, `LGT.SpaceTime.bulkPhase`.

## Main results

* `LGT.SpaceTime.bulkPhase_at_corner`: the comparison at `t = 0`.
-/

open Filter Topology Set

noncomputable section

namespace LGT.SpaceTime

variable {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]
  {M R : ℕ} [NeZero M] {a b η l r : ℝ} {γ : Fin 2 → K} {k : K}

/-- The local comparison of large tori with boxes away from the transition at `t = 0`: for every
`x < 0` in `[l, 0)` and all large even sides, uniformly for `t ∈ [l, x]`, the mean number of open
spatial bonds per cell of the torus without twist is that of the free box of radius `R` up to the
error `η`; for `x ∈ (0, r]` and `t ∈ [x, r]` it is that of the wired box. How large the side must be
may depend on `x`. -/
def StableBoxes (K : Type*) [CommGroup K] [Fintype K] (a b l r : ℝ)
    (R : ℕ) (η : ℝ) : Prop :=
  (∀ x ∈ Ico l 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc l x,
    NearBoxRate K (2 * (n + 1)) (a * Real.exp t) b R true η) ∧
  (∀ x ∈ Ioc 0 r, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc x r,
    NearBoxRate K (2 * (n + 1)) (a * Real.exp t) b R false η)

/-- The trace `phaseTrace M γ k u a b t` of one phase, divided by `e^{M³ p(t)}`, where `p` is the
limiting pressure per cell of space-time. -/
def bulkPhase (M : ℕ) [NeZero M] (γ : Fin 2 → K) (k : K) (u : Bool)
    (a b : ℝ) (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-((M : ℝ) ^ 3) * p t) * phaseTrace M γ k u a b t

/-- **The two phases at the transition.** Let `(γ, k)` be a nontrivial twist, `a, b > 0`,
`l < 0 < r`, `3 < R`, `2 (R + 1) < M`, `η ≥ 0` and `4 M³ η (r - l) ≤ 1`. Suppose the differential
inequalities `PhaseRates` with the error `M³ η` for all `t ∈ [l, r]` and all large numbers of time
steps, the comparison `StableBoxes`, and that the pressure of the tori of even side converges to
`p`, which is continuous at `0`. If the normalized phases satisfy `D(l) < 2` and `A(r) < |K| + 1`,
then `|D(0) - D(l)| ≤ C |l|` and `|A(0) - A(r)| ≤ C r` with `C = 8 M³ η (|K| + 1)`. -/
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

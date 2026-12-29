/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleCosine
import LGTLean.Gauge.PhaseCover

/-!
# Uniform winding barriers for growing graphs

The action is continuous on the circle, nonnegative, and vanishes to
first order at the identity. Every two phases summing across the cut
cost at least `J`. This gives a jump obstruction at `J` and an angular
obstruction at the cost of the antipode. Neither convexity nor a fixed
relation between coupling and graph size enters this direction.
-/

noncomputable section

open Finset Real Filter Topology MeasureTheory

namespace LGT.AngleModel

open CircleHeatBath HeatBath HeatBath.Landscape

variable {a : C(Circle, ℝ)} {J ε B : ℝ}

private theorem action_lt_of_ne {z : Circle} (hz : z ≠ -1) : action z < 2 := by
  by_contra! hc
  have hx : (z : ℂ).re = -1 := by
    unfold action at hc
    linarith only [hc, (abs_le.mp (re_bounds z)).1]
  have hs := Complex.sq_norm (z : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply, hx] at hs
  have hy : (z : ℂ).im = 0 := by nlinarith
  exact hz (Subtype.ext (Complex.ext (by simpa using hx) (by simpa using hy)))

private theorem exists_threshold {d : ℝ} (hd : d < a (-1)) :
    ∃ b : ℝ, 1 ≤ b ∧ b < 2 ∧ ∀ z, a z < d → action z < b := by
  by_cases hn : {z | a z ≤ d}.Nonempty
  · obtain ⟨z, hz, hm⟩ :=
      (isClosed_le a.continuous continuous_const).isCompact.exists_isMaxOn hn
        continuous_action.continuousOn
    have ht : action z < 2 :=
      action_lt_of_ne (fun h ↦ hd.not_ge (h ▸ (show a z ≤ d from hz)))
    obtain ⟨b, hb, hb'⟩ := exists_between (max_lt (by norm_num : (1 : ℝ) < 2) ht)
    exact ⟨b, (lt_of_le_of_lt (le_max_left _ _) hb).le, hb', fun y hy ↦
      (hm (show a y ≤ d from hy.le)).trans_lt (lt_of_le_of_lt (le_max_right _ _) hb)⟩
  exact ⟨1, le_rfl, one_lt_two, fun z hz ↦ (hn ⟨z, hz.le⟩).elim⟩

/-- A lower bound on the cost of crossing the principal cut with two
phases. It need not be optimal. -/
def PairBarrier (a : C(Circle, ℝ)) (J : ℝ) : Prop :=
  ∀ p q : Circle, π ≤ |(p : ℂ).arg + (q : ℂ).arg| → J ≤ a p + a q

theorem PairBarrier.le_antipode (h : PairBarrier a J) (h₀ : a 1 = 0) : J ≤ a (-1) := by
  simpa [h₀] using h (-1) 1 (by simp)

theorem PairBarrier.exists_test (h : PairBarrier a J) (ha : 0 ≤ a) (h₀ : a 1 = 0)
    (hε : 0 < ε) :
    ∃ (g q : C(Circle, ℝ)) (C : ℝ), 0 < C ∧
      SlipTest a g q (J - ε) (a (-1) - ε) C ∧
      ∀ t : ℝ, |t| ≤ π / 2 → g (Circle.exp t) = t := by
  obtain ⟨b, hb, hb', hx⟩ := exists_threshold (sub_lt_self (a (-1)) hε)
  let g : C(Circle, ℝ) := ⟨charge b, continuous_charge hb'⟩
  let q : C(Circle, ℝ) := ⟨CircleHeatBath.slope b, continuous_slope hb'⟩
  have hy (p r) (hp : a p + a r < a (-1) - ε) : action p < b :=
    hx _ (lt_of_le_of_lt (le_add_of_nonneg_right (ha _)) hp)
  have hq (z) : |q z| ≤ ‖q‖ := by simpa only [← norm_eq_abs] using q.norm_coe_le_norm z
  refine ⟨g, q, max ((4 * π) ^ 2) ((2 * ‖q‖) ^ 2), lt_max_of_lt_left (by positivity),
    ⟨?_, along_pair hb', ?_, ?_, ?_⟩, ?_⟩
  · intro p r hp
    have h₁ := hp.trans_le (sub_le_sub (h.le_antipode h₀) le_rfl)
    have h₂ : |(p : ℂ).arg + (r : ℂ).arg| < π :=
      lt_of_not_ge (fun hh ↦ (h p r hh).not_gt (hp.trans (sub_lt_self _ hε)))
    change charge b p + charge b r = _
    rw [charge_eq hb' p (hy _ _ h₁).le, charge_eq hb' r (hy _ _ (by rwa [add_comm])).le,
      Circle.coe_mul, Complex.arg_mul (Circle.coe_ne_zero _) (Circle.coe_ne_zero _)
        ⟨(abs_lt.mp h₂).1, (abs_lt.mp h₂).2.le⟩]
  · intro p r hp
    exact (slope_one hb' (hy _ _ hp)).trans (slope_one hb' (hy _ _ (by rwa [add_comm]))).symm
  · intro p r s t
    refine le_trans ?_ (le_max_left _ _)
    rw [sq_le_sq, abs_of_pos (by positivity : 0 < 4 * π), abs_le]
    have hm (z) : -π ≤ g z ∧ g z ≤ π := abs_le.mp (charge_bound _ _)
    constructor <;> linarith only [hm p, hm r, hm s, hm t]
  · intro p r
    refine le_trans ?_ (le_max_right _ _)
    rw [sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ 2 * ‖q‖), two_mul]
    exact (abs_sub _ _).trans (add_le_add (hq _) (hq _))
  · intro t ht
    have hs : action (Circle.exp t) ≤ b := by
      rw [action_exp]
      exact (sub_le_self _ (cos_nonneg_of_mem_Icc (abs_le.mp ht))).trans hb
    have ht' := abs_lt.mp (ht.trans_lt (half_lt_self pi_pos))
    exact (charge_eq hb' _ hs).trans (Circle.arg_exp ht'.1 ht'.2.le)

theorem PairBarrier.exists_cover (h : PairBarrier a J) (ha : 0 ≤ a) (h₀ : a 1 = 0)
    (hd : HasDerivAt (fun t ↦ a (Circle.exp t)) 0 0) (hε : 0 < ε) :
    ∃ (k : ℕ) (g q : C(Circle, ℝ)) (C : ℝ), 2 ≤ k ∧ 0 < C ∧
      SlipTest a g q (J - ε) (a (-1) - ε) C ∧ Nonempty (PhaseCover a g k ε) := by
  obtain ⟨g, q, C, hC, ht, hg⟩ := h.exists_test ha h₀ hε
  obtain ⟨k, hk, hcost⟩ := ((eventually_ge_atTop 6).and
    (small_phase_costs h₀ hd (by positivity : 0 < 3 * π) hε)).exists
  have hu : 3 * π / k ≤ π / 2 := by
    have hp : (6 : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < k) two_pos]
    nlinarith only [mul_le_mul_of_nonneg_right hp pi_pos.le]
  exact ⟨k, g, q, C, by omega, hC, ht, exists_phaseCover (by omega) hcost
    (fun t h ↦ hg t (h.trans hu))⟩

/-- A joint estimate, valid even if the number of vertices grows faster
than every exponential in the coupling. For any fixed slack, the same
constant works for every admissible graph and every background. -/
theorem PairBarrier.uniform_upper (h : PairBarrier a J) (ha : 0 ≤ a) (h₀ : a 1 = 0)
    (hd : HasDerivAt (fun t ↦ a (Circle.exp t)) 0 0) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        {Λ : LGT.Lattice V E} {r : V} (_ : ∀ v, Λ.Path v r) (_ : k ≤ Fintype.card V)
        (Q : V → Circle) (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
        {w : Circle → ℝ} {β : ℝ} (hw : PhaseBounds a w β B)
        {S : Set C(E → Circle, ℝ)} (_ : fiberTests (Λ.phaseField Q) ⊆ S)
        (_ : ∀ f ∈ S, ∀ c, ContinuousMap.const _ c + f ∈ S),
      let W := hw.density Λ Q
      let R := C * (Fintype.card E / (Fintype.card V : ℝ))
      W.gapL2 (fun _ ↦ ν) ≤ R * exp (β * (ε - J)) ∧
      (∀ θ : ℝ, 0 ≤ θ → W.entropyRate (fun _ ↦ ν) univ θ ≤
        (1 + θ) * (R * exp (β * (ε - J)))) ∧
      W.gradientGap ν S ≤ R * exp (β * (ε - a (-1))) ∧
      2 * W.gradientEntropyRate ν S ≤ R * exp (β * (ε - a (-1))) := by
  obtain ⟨k, g, q, L, hk, hL, ht, ⟨P⟩⟩ :=
    h.exists_cover ha h₀ hd (show 0 < ε / 3 by positivity)
  refine ⟨k, P.prefactor B L, P.prefactor_pos (by omega) hB hL, ?_⟩
  intro V E _ _ _ _ Λ r p hn Q ν _ _ w β hw S hS hs
  have hu := P.rates_upper Q ν p hw ht hL.le hk hn (hS (Λ.phaseTest_mem Q g)) hs
  rw [show 2 * (ε / 3) - (J - ε / 3) = ε - J by ring,
    show 2 * (ε / 3) - (a (-1) - ε / 3) = ε - a (-1) by ring] at hu
  exact hu

namespace ConvexPhase

variable {f : ℝ → ℝ}

/-- The periodic action on the circle. -/
def action (hf : ConvexPhase f) : C(Circle, ℝ) :=
  ⟨phaseCost f, hf.continuous.comp
    (continuous_arccos.comp (Complex.continuous_re.comp continuous_subtypeVal))⟩

theorem action_one (hf : ConvexPhase f) : hf.action 1 = f 0 := by
  change phaseCost f 1 = f 0
  simp [phaseCost]

theorem action_neg_one (hf : ConvexPhase f) : hf.action (-1) = f π := by
  change phaseCost f (-1) = f π
  simp [phaseCost]

theorem action_nonneg (hf : ConvexPhase f) (h₀ : f 0 = 0) : 0 ≤ hf.action := fun z ↦
  h₀.symm.le.trans (hf.mono (by rw [abs_zero]; exact abs_nonneg _))

theorem action_deriv (hf : ConvexPhase f) (hd : HasDerivAt f 0 0) :
    HasDerivAt (fun t ↦ hf.action (Circle.exp t)) 0 0 := by
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos] with t ht
  exact hf.phaseCost_exp (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)

/-- For an even convex lift, one half-turn shared equally between two
phases has the lowest possible cost for a jump between windings. -/
theorem pairBarrier (hf : ConvexPhase f) : PairBarrier hf.action (2 * f (π / 2)) := by
  intro p q hp
  change _ ≤ phaseCost f p + phaseCost f q
  rw [hf.phaseCost_arg, hf.phaseCost_arg]
  have h := hf.uniformCost_add one_pos one_lt_two (p : ℂ).arg (q : ℂ).arg
  norm_num [uniformCost] at h
  refine le_trans (mul_le_mul_of_nonneg_left (hf.mono ?_) zero_le_two) h
  rw [abs_div, abs_div, abs_of_pos pi_pos]
  exact div_le_div_of_nonneg_right hp (abs_nonneg _)

end ConvexPhase

end LGT.AngleModel

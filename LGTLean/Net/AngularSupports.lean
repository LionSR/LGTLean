/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.Semicontinuity.Basic

/-!
# The cost of sharing a rotation among phases

A continuous cost with uniform first-order upper supports admits
arbitrarily cheap collective rotations. Rotate each coordinate by
an equal share of a prescribed total angle.
Choose the representative so the total linear term is nonpositive.
The error is small along the entire motion, uniformly over the starting
phases. This holds for continuously differentiable costs and is preserved
by taking pointwise minima.

For rotations shared between just two sites, the worst constrained
minimum is the maximum of the infimal convolution of the local cost
with itself. It is attained even when the cheapest split jumps.
-/

noncomputable section

open Finset Real Filter Topology

namespace LGT.AngleModel

/-- Uniform upper Taylor estimates with possibly nonunique slopes. -/
def UpperTangents (a : C(Circle, ℝ)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ z : Circle, ∃ r : ℝ, ∀ t : ℝ, |t| ≤ δ →
    a (z * Circle.exp t) ≤ a z + r * t + ε * |t|

variable {a b : C(Circle, ℝ)} {ε : ℝ}

/-- Ordinary continuous differentiability of the periodic lift suffices. -/
theorem UpperTangents.of_contDiff
    (hd : ContDiff ℝ 1 (fun t ↦ a (Circle.exp t))) : UpperTangents a := by
  let F := fun t ↦ a (Circle.exp t)
  obtain ⟨hF, hg⟩ := contDiff_one_iff_deriv.mp hd
  intro ε he
  let I := Set.Icc (-π - 1) (π + 1)
  have hu : UniformContinuousOn (deriv F) I :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ, hδ, hc⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  let ρ := min (δ / 2) 1
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ, hρ, fun z ↦ ?_⟩
  let x := (z : ℂ).arg
  have hx : -π ≤ x ∧ x ≤ π := abs_le.mp (Complex.abs_arg_le_pi _)
  have hx' : x ∈ I := ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  refine ⟨deriv F x, fun t ht ↦ ?_⟩
  let D (s : ℝ) := deriv F (x + s) - deriv F x
  let G (s : ℝ) := F (x + s) - deriv F x * s
  have hD (s : ℝ) : HasDerivAt G (D s) s := by
    have h : HasDerivAt F (deriv F (x + s)) (x + s) := (hF _).hasDerivAt
    simpa only [G, D, mul_one] using
      (h.comp_const_add x s).fun_sub ((hasDerivAt_id' s).const_mul (deriv F x))
  have hb (s : ℝ) (hs : s ∈ Metric.closedBall 0 ρ) : ‖D s‖ ≤ ε := by
    have hs' : |s| ≤ ρ := by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hs
    have hs₁ := abs_le.mp (le_min_iff.mp hs').2
    have hx₁ : x + s ∈ I := ⟨by linarith only [hx.1, hs₁.1], by linarith only [hx.2, hs₁.2]⟩
    unfold D
    rw [← dist_eq_norm]
    exact (hc _ hx₁ _ hx' (by simpa [Real.dist_eq] using
      (le_min_iff.mp hs').1.trans_lt (half_lt_self hδ))).le
  have h := (convex_closedBall (0 : ℝ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hD s).hasDerivWithinAt) hb (Metric.mem_closedBall_self hρ.le)
    (show t ∈ Metric.closedBall 0 ρ by simpa [Metric.mem_closedBall, Real.dist_eq])
  simp only [G, add_zero, mul_zero, sub_zero, norm_eq_abs] at h
  have hxz : Circle.exp x = z := Circle.exp_arg _
  have ht' : F (x + t) = a (z * Circle.exp t) := by simp only [F, Circle.exp_add, hxz]
  have hx'' : F x = a z := by rw [show F x = a (Circle.exp x) from rfl, hxz]
  rw [ht', hx''] at h
  linarith only [(abs_le.mp h).2]

/-- A uniform quadratic upper support is sufficient, even at a
downward corner of the cost. -/
theorem UpperTangents.of_quadratic {K : ℝ} (hK : 0 < K)
    (h : ∀ z : Circle, ∃ r : ℝ, ∀ t : ℝ,
      a (z * Circle.exp t) ≤ a z + r * t + K * t ^ 2) : UpperTangents a := by
  intro ε he
  refine ⟨ε / K, by positivity, fun z ↦ ?_⟩
  obtain ⟨r, hr⟩ := h z
  refine ⟨r, fun t ht ↦ (hr t).trans (add_le_add le_rfl ?_)⟩
  rw [← sq_abs, pow_two, ← mul_assoc, mul_comm K]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hK).mp ht) (abs_nonneg _)

theorem UpperTangents.inf (ha : UpperTangents a) (hb : UpperTangents b) :
    UpperTangents (a ⊓ b) := by
  intro ε he
  obtain ⟨r, hr, h⟩ := ha ε he
  obtain ⟨s, hs, h'⟩ := hb ε he
  refine ⟨min r s, lt_min hr hs, fun z ↦ ?_⟩
  rcases le_total (a z) (b z) with hle | hle
  · obtain ⟨u, hu⟩ := h z
    refine ⟨u, fun t ht ↦ ?_⟩
    simp only [ContinuousMap.inf_apply, inf_eq_left.mpr hle]
    exact (min_le_left _ _).trans (hu t (le_min_iff.mp ht).1)
  · obtain ⟨u, hu⟩ := h' z
    refine ⟨u, fun t ht ↦ ?_⟩
    simp only [ContinuousMap.inf_apply, inf_eq_right.mpr hle]
    exact (min_le_right _ _).trans (hu t (le_min_iff.mp ht).2)

/-- At any minimum the two one-sided upper estimates force the
angular derivative to vanish. -/
theorem UpperTangents.deriv_at_min (h : UpperTangents a) {z : Circle}
    (hm : ∀ y, a z ≤ a y) : HasDerivAt (fun t ↦ a (z * Circle.exp t)) 0 0 := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨δ, hδ, h⟩ := h (ε / 2) (half_pos he)
  obtain ⟨r, hr⟩ := h z
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ht
  simp only [Circle.exp_zero, mul_one, sub_zero, smul_zero, norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (hm _))]
  have h₂ := (hm _).trans (hr (-t) (by rw [abs_neg]; exact ht.le))
  rw [abs_neg] at h₂
  linarith only [hr t ht.le, h₂]

theorem UpperTangents.deriv_zero (h : UpperTangents a) (ha : 0 ≤ a) (h₀ : a 1 = 0) :
    HasDerivAt (fun t ↦ a (Circle.exp t)) 0 0 := by
  simpa only [one_mul] using h.deriv_at_min (z := 1) (fun y ↦ h₀.le.trans (ha y))

/-- Change the origin and zero of energy at once. -/
def centered (a : C(Circle, ℝ)) (u : Circle) : C(Circle, ℝ) :=
  ⟨fun z ↦ a (u * z) - a u, (a.continuous.comp (continuous_const.mul continuous_id)).sub
    continuous_const⟩

theorem UpperTangents.recenter (h : UpperTangents a) (u : Circle) :
    UpperTangents (AngleModel.centered a u) := by
  intro ε he
  obtain ⟨δ, hδ, h⟩ := h ε he
  refine ⟨δ, hδ, fun z ↦ ?_⟩
  obtain ⟨r, hr⟩ := h (u * z)
  refine ⟨r, fun t ht ↦ ?_⟩
  change a (u * (z * Circle.exp t)) - a u ≤ a (u * z) - a u + r * t + ε * |t|
  rw [← mul_assoc]
  linarith only [hr t ht]

private theorem signed_lift (z : Circle) (r : ℝ) :
    ∃ s : ℝ, Circle.exp s = z ∧ |s| ≤ 2 * π ∧ r * s ≤ 0 := by
  let t := (z : ℂ).arg
  have h : |t| ≤ π := Complex.abs_arg_le_pi _
  have hz : Circle.exp t = z := Circle.exp_arg _
  rcases le_or_gt (r * t) 0 with hs | hs
  · exact ⟨t, hz, by linarith [pi_pos], hs⟩
  rcases mul_pos_iff.mp hs with ⟨hr, ht⟩ | ⟨hr, ht⟩
  · refine ⟨t - 2 * π, by rw [Circle.exp_sub, Circle.exp_two_pi, hz, div_one],
      abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp h).2]⟩,
      mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith [(abs_le.mp h).2])⟩
  · refine ⟨t + 2 * π, by rw [Circle.exp_add, Circle.exp_two_pi, hz, mul_one],
      abs_le.mpr ⟨by linarith [(abs_le.mp h).1], by linarith⟩,
      mul_nonpos_of_nonpos_of_nonneg hr.le (by linarith [(abs_le.mp h).1])⟩

/-- Impose an arbitrary product with arbitrarily small excess energy,
uniformly over all initial phases and along the entire rotation.
The phases need not be near a common critical point. -/
theorem UpperTangents.share (h : UpperTangents a) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧
      ∀ {V : Type*} (S : Finset V), n ≤ #S → ∀ (q : V → Circle) (z : Circle),
      ∃ s : ℝ, Circle.exp s = z ∧ |s| ≤ 2 * π ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∑ v ∈ S, a (q v * Circle.exp (t * s / #S)) ≤ ∑ v ∈ S, a (q v) + ε := by
  let η := ε / (2 * π)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ, hδ, hδ'⟩ := h η hη
  choose r hr using hδ'
  have ht : Tendsto (fun k : ℕ ↦ 2 * π / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  obtain ⟨n, hn⟩ := eventually_atTop.1 (ht.eventually_lt_const hδ)
  refine ⟨n + 1, Nat.succ_pos _, ?_⟩
  intro V S hS q z
  let R := ∑ v ∈ S, r (q v)
  obtain ⟨s, hs, hs', hR⟩ := signed_lift z R
  refine ⟨s, hs, hs', fun t ht ↦ ?_⟩
  have hp : 0 < (#S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hts : |t * s| ≤ 2 * π := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hs'
  let u := t * s / #S
  have hu : |u| ≤ δ := by
    unfold u
    rw [abs_div, abs_of_pos hp]
    exact (div_le_div_of_nonneg_right hts hp.le).trans (hn #S (by omega)).le
  apply le_trans (sum_le_sum fun v _ ↦ hr (q v) u hu)
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, add_assoc]
  apply add_le_add le_rfl
  have hslope : R * u ≤ 0 := by
    rw [show R * u = t * (R * s) / #S by unfold u; ring]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht.1 hR) hp.le
  refine (add_le_of_nonpos_left hslope).trans ?_
  rw [show (#S : ℝ) * (η * |u|) = η * |t * s| from by
    unfold u
    rw [abs_div, abs_of_pos hp, mul_left_comm, mul_div_cancel₀ _ hp.ne']]
  exact (mul_le_mul_of_nonneg_left hts hη.le).trans_eq (div_mul_cancel₀ _ (by positivity))

section Pairs

/-- Every product can be split into two phases of total cost at most `J`. -/
def PairCover (a : C(Circle, ℝ)) (J : ℝ) : Prop :=
  ∀ z : Circle, ∃ u v, u * v = z ∧ a u + a v ≤ J

/-- Minimize the two-site energy at fixed product. -/
def pairCost (a : C(Circle, ℝ)) (z : Circle) : ℝ := ⨅ u, a u + a (z / u)

/-- The largest value of the infimal convolution of the cost with itself. -/
def pairHeight (a : C(Circle, ℝ)) : ℝ := ⨆ z, pairCost a z

/-- Sublevels of the one-phase cost are connected. Plateaus, including
at either extremum, are allowed. -/
def SingleWell (a : C(Circle, ℝ)) : Prop := ∀ z, IsPreconnected {u | a u ≤ a z}

variable {J : ℝ}

private theorem pair_min (a : C(Circle, ℝ)) (z : Circle) :
    IsLeast (Set.range fun u ↦ a u + a (z / u)) (pairCost a z) := by
  have h : Continuous (fun u ↦ a u + a (z / u)) :=
    a.continuous.add (a.continuous.comp (continuous_const.div' continuous_id))
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty h.continuousOn
  have he : IsLeast (Set.range fun w ↦ a w + a (z / w)) (a u + a (z / u)) :=
    ⟨Set.mem_range_self _, by rintro _ ⟨v, rfl⟩; exact hu (Set.mem_univ v)⟩
  unfold pairCost iInf
  rw [he.csInf_eq]
  exact he

theorem pairCost_le (a : C(Circle, ℝ)) (u v : Circle) :
    pairCost a (u * v) ≤ a u + a v := by
  refine (pair_min _ _).2 ⟨u, ?_⟩
  simp

theorem pairCost_realized (a : C(Circle, ℝ)) (z : Circle) :
    ∃ u v, u * v = z ∧ a u + a v = pairCost a z := by
  obtain ⟨u, hu⟩ := (pair_min a z).1
  exact ⟨u, z / u, mul_div_cancel _ _, hu⟩

/-- The worst product exists on the circle, even at a singular minimizer. -/
theorem pairHeight_max (a : C(Circle, ℝ)) :
    IsGreatest (Set.range (pairCost a)) (pairHeight a) := by
  have h : UpperSemicontinuous (pairCost a) := by
    exact upperSemicontinuous_ciInf (f := fun u z ↦ a u + a (z / u))
      (fun z ↦ ⟨_, (pair_min a z).2⟩) (fun _ ↦ (continuous_const.add
        (a.continuous.comp (continuous_id.div' continuous_const))).upperSemicontinuous)
  obtain ⟨z, _, hz⟩ := (h.upperSemicontinuousOn _).exists_isMaxOn
    Set.univ_nonempty isCompact_univ
  have he : IsGreatest (Set.range (pairCost a)) (pairCost a z) :=
    ⟨Set.mem_range_self _, by rintro _ ⟨v, rfl⟩; exact hz (Set.mem_univ v)⟩
  unfold pairHeight iSup
  rw [he.csSup_eq]
  exact he

theorem pairHeight_cover (a : C(Circle, ℝ)) : PairCover a (pairHeight a) := by
  intro z
  obtain ⟨u, v, h, he⟩ := pairCost_realized a z
  exact ⟨u, v, h, he.trans_le ((pairHeight_max a).2 (Set.mem_range_self z))⟩

theorem pairCover_iff : PairCover a J ↔ pairHeight a ≤ J := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := (pairHeight_max a).1
    obtain ⟨u, v, rfl, hc⟩ := h z
    exact hz.ge.trans ((pairCost_le a u v).trans hc)
  · intro h z
    obtain ⟨u, v, he, hc⟩ := pairHeight_cover a z
    exact ⟨u, v, he, hc.trans h⟩

theorem PairCover.nonneg (h : PairCover a J) (ha : 0 ≤ a) : 0 ≤ J := by
  obtain ⟨u, v, _, hc⟩ := h 1
  exact (add_nonneg (show 0 ≤ a u from ha _) (ha v)).trans hc

theorem PairCover.of_bound (h₀ : a 1 = 0) (h : ∀ z, a z ≤ J) : PairCover a J :=
  fun z ↦ ⟨z, 1, mul_one z, by simpa [h₀] using h z⟩

end Pairs

end LGT.AngleModel

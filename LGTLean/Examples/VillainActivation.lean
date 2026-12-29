/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PhaseActivation
import LGTLean.Examples.VillainApproximation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Activation energies for the Villain and Manton interactions

Compare the periodized Gaussian with the nearest image *multiplicatively*,
including at the branch cut. The worst ratio occurs at a half turn and
tends to two. At fixed volume this transfers both exact activation
energies from the squared geodesic action to the Villain measure.
Together with uniform block estimates this identifies both activation
exponents for arbitrary joint growth of coupling and volume on periodic
lattices, without an aspect ratio condition.
-/

noncomputable section

open Real Filter Topology Finset MeasureTheory

namespace LGT

namespace AngleModel

/-- Squared geodesic cost on the principal branch, in the convention
that the Boltzmann exponent is `-β θ²/2`. -/
def mantonCost (θ : ℝ) : ℝ := θ ^ 2 / 2

theorem manton_convex : ConvexPhase mantonCost where
  convex := by
    unfold mantonCost
    simpa only [smul_eq_mul, div_eq_mul_inv, one_mul, mul_comm] using
      even_two.convexOn_pow.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  even x := by simp [mantonCost]

theorem slipDepth_manton {m n : ℝ} (hm : 0 < m) (hn : m < n) (Φ : ℝ) :
    slipDepth mantonCost n m Φ =
      (π * (n - 2 * m) + m * |Φ|) ^ 2 / (2 * m * n * (n - m)) := by
  have hn' := hm.trans hn
  have hr := sub_pos.mpr hn
  unfold slipDepth slipHeight uniformCost mantonCost
  field_simp
  ring

theorem manton_deriv : HasDerivAt mantonCost 0 0 := by
  unfold mantonCost
  simpa using (((hasDerivAt_id' (0 : ℝ)).pow 2).div_const 2)

theorem limitingDepth_manton {m : ℝ} (hm : 0 < m) :
    limitingDepth mantonCost m = π ^ 2 / (2 * m) := by
  rw [limitingDepth, manton_deriv.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)]
  unfold mantonCost
  field_simp
  ring

end AngleModel

namespace Villain

variable {β θ : ℝ}

/-- Contribution of one image relative to the zero image. -/
private def image (β θ : ℝ) (k : ℤ) : ℝ :=
  exp ((2 * π * β * k) * θ - 2 * π ^ 2 * β * (k : ℝ) ^ 2)

/-- Relative correction to the principal Gaussian. -/
def ratio (β θ : ℝ) : ℝ := ∑' k : ℤ, image β θ k

theorem eq_mul (β θ : ℝ) :
    villainWeight β θ = exp (-(β * θ ^ 2 / 2)) * ratio β θ := by
  rw [villainWeight, ratio, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [image, ← exp_add]
  congr 1
  ring

private theorem image_pair (β θ : ℝ) (k : ℤ) :
    image β θ k + image β θ (-k) =
      2 * cosh (2 * π * β * k * θ) * exp (-(2 * π ^ 2 * β * (k : ℝ) ^ 2)) := by
  rw [image, image, cosh_eq, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    add_mul, ← exp_add, ← exp_add]
  push_cast
  congr 2
  ring

private theorem pair_le (β : ℝ) (hθ : |θ| ≤ π) (k : ℤ) :
    image β θ k + image β θ (-k) ≤ image β π k + image β π (-k) := by
  rw [image_pair, image_pair]
  gcongr
  apply cosh_le_cosh.mpr
  rw [abs_mul, abs_mul _ π, abs_of_pos pi_pos]
  gcongr

private theorem half_images (hβ : 0 < β) :
    Summable (fun k : ℤ ↦ image β π (-k)) ∧
      ratio β π = 2 * ∑' n : ℕ, image β π (-(n : ℤ)) ∧
      ratio β π ≤ 2 / (1 - exp (-(4 * π ^ 2 * β))) := by
  let q := exp (-(4 * π ^ 2 * β))
  have hq : q < 1 := exp_lt_one_iff.mpr (by exact neg_lt_zero.mpr (by positivity))
  have hq' : 0 ≤ q := (exp_pos _).le
  have hs := summable_geometric_of_lt_one hq' hq
  let u (k : ℤ) := image β π (-k)
  have hu (n : ℕ) : u (n : ℤ) ≤ q ^ n := by
    dsimp only [u, image, q]
    rw [← exp_natCast_mul, exp_le_exp]
    push_cast
    have hn : (n : ℝ) ≤ n ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
    nlinarith only [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ π ^ 2 * β)]
  have h₁ : Summable (fun n : ℕ ↦ u (n : ℤ)) :=
    hs.of_nonneg_of_le (fun n ↦ (exp_pos _).le) hu
  have he (n : ℕ) : u (-(↑n + 1)) = u n := by
    dsimp only [u, image]
    push_cast
    congr 1
    ring
  have h₂ : Summable (fun n : ℕ ↦ u (-(↑n + 1))) := by simp_rw [he]; exact h₁
  have hr : ratio β π = 2 * ∑' n : ℕ, u n := by
    rw [ratio, ← (Equiv.neg ℤ).tsum_eq]
    change ∑' k, u k = _
    rw [tsum_of_nat_of_neg_add_one h₁ h₂, two_mul]
    simp_rw [he]
  refine ⟨Summable.of_nat_of_neg_add_one h₁ h₂, hr, ?_⟩
  rw [hr, div_eq_mul_inv, ← tsum_geometric_of_lt_one hq' hq]
  exact mul_le_mul_of_nonneg_left (h₁.tsum_le_tsum hu hs) zero_le_two

private theorem majorant (hβ : 0 < β) :
    Summable (fun k ↦ image β π k + image β π (-k)) := by
  have hs := (half_images hβ).1
  have hs' : Summable (image β π) := by
    simpa [Function.comp_def] using hs.comp_injective (Equiv.neg ℤ).injective
  exact hs'.add hs

private theorem summable_images (hβ : 0 < β) (hθ : |θ| ≤ π) :
    Summable (image β θ) :=
  (majorant hβ).of_nonneg_of_le (fun _ ↦ (exp_pos _).le) fun k ↦
    (le_add_of_nonneg_right (exp_pos _).le).trans (pair_le β hθ k)

/-- The optimal uniform ratio on the principal interval is attained at `π`. -/
theorem ratio_bounds (hβ : 0 < β) (hθ : |θ| ≤ π) :
    1 ≤ ratio β θ ∧ ratio β θ ≤ ratio β π := by
  have hs := summable_images hβ hθ
  constructor
  · simpa [ratio, image] using hs.le_tsum 0 (fun _ _ ↦ (exp_pos _).le)
  have hadd (t : ℝ) (ht : |t| ≤ π) :
      ∑' k, (image β t k + image β t (-k)) = ratio β t + ratio β t := by
    have h := summable_images hβ ht
    exact (h.tsum_add (h.comp_injective (Equiv.neg ℤ).injective)).trans
      (congrArg (ratio β t + ·) ((Equiv.neg ℤ).tsum_eq _))
  have he := (hs.add (hs.comp_injective (Equiv.neg ℤ).injective)).tsum_le_tsum
    (pair_le β hθ) (majorant hβ)
  change ∑' k, (image β θ k + image β θ (-k)) ≤ _ at he
  rw [hadd θ hθ, hadd π (by simp)] at he
  linarith

/-- At the branch cut, both nearest images contribute equally. -/
theorem ratio_pi_bounds (hβ : 0 < β) :
    2 ≤ ratio β π ∧ ratio β π ≤ 2 / (1 - exp (-(4 * π ^ 2 * β))) := by
  obtain ⟨hs, he, hu⟩ := half_images hβ
  refine ⟨?_, hu⟩
  rw [he]
  apply le_mul_of_one_le_right zero_le_two
  simpa [image] using (summable_int_iff_summable_nat_and_neg.mp hs).1.le_tsum 0
    (fun _ _ ↦ (exp_pos _).le)

theorem continuousOn_villainWeight (hβ : 0 < β) :
    ContinuousOn (villainWeight β) (Set.Icc (-π) π) := by
  have h : ContinuousOn (ratio β) (Set.Icc (-π) π) :=
    continuousOn_tsum (fun k ↦ by unfold image; fun_prop) (majorant hβ) fun k t ht ↦ by
      rw [Real.norm_of_nonneg (show 0 ≤ image β t k from (exp_pos _).le)]
      exact (le_add_of_nonneg_right (exp_pos _).le).trans (pair_le β (abs_le.mpr ht) k)
  rw [funext (eq_mul β)]
  exact ContinuousOn.mul (by fun_prop) h

theorem tendsto_ratio_pi : Tendsto (fun β ↦ ratio β π) atTop (𝓝 2) := by
  have h₁ : Tendsto (fun β : ℝ ↦ 4 * π ^ 2 * β) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have h₂ : Tendsto (fun β ↦ 2 / (1 - exp (-(4 * π ^ 2 * β)))) atTop (𝓝 2) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (2 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_exp_neg_atTop_nhds_zero.comp h₁))
      (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂
    ((eventually_gt_atTop 0).mono fun _ h ↦ (ratio_pi_bounds h).1)
    ((eventually_gt_atTop 0).mono fun _ h ↦ (ratio_pi_bounds h).2)

open AngleModel

/-- The periodized Gaussian, evaluated on a group element. -/
def weight (β : ℝ) (z : Circle) : ℝ := villainWeight β (arccos (z : ℂ).re)

theorem weight_arg (β : ℝ) (z : Circle) : weight β z = villainWeight β (z : ℂ).arg := by
  rw [weight, principal_angle]
  rcases abs_choice (z : ℂ).arg with h | h
  · rw [h]
  rw [h, villainWeight, villainWeight, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.neg_apply, Int.cast_neg]
  congr 4
  ring

theorem weight_exp (β t : ℝ) : weight β (Circle.exp t) = villainWeight β t := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg (Circle.exp t))
  rw [weight_arg, show (Circle.exp t : ℂ).arg = t + k • (2 * π) by
    rw [zsmul_eq_mul]; linarith, villainWeight_add_zsmul]

theorem weight_inv (β : ℝ) (z : Circle) : weight β z⁻¹ = weight β z := by
  simp [weight]

theorem weight_bounds (hβ : 0 < β) (z : Circle) :
    exp (β * -phaseCost mantonCost z) ≤ weight β z ∧
    weight β z ≤ ratio β π * exp (β * -phaseCost mantonCost z) := by
  have h := ratio_bounds hβ (θ := arccos (z : ℂ).re)
    (by rw [abs_of_nonneg (arccos_nonneg _)]; exact arccos_le_pi _)
  rw [weight, eq_mul, phaseCost, mantonCost, mul_neg, ← mul_div_assoc, mul_comm (ratio _ π)]
  exact ⟨le_mul_of_one_le_right (exp_pos _).le h.1, mul_le_mul_of_nonneg_left h.2 (exp_pos _).le⟩

/-- Uniform multiplicative comparison, also on configurations close to the cut. -/
theorem eventually_weight_bounds :
    ∀ᶠ β in atTop, ∀ z, exp (β * -phaseCost mantonCost z) ≤ weight β z ∧
      weight β z ≤ 3 * exp (β * -phaseCost mantonCost z) := by
  filter_upwards [eventually_gt_atTop 0,
    tendsto_ratio_pi.eventually (gt_mem_nhds (by norm_num : (2 : ℝ) < 3))] with β hβ h
  exact fun z ↦ ⟨(weight_bounds hβ z).1, (weight_bounds hβ z).2.trans
    (mul_le_mul_of_nonneg_right h.le (exp_pos _).le)⟩

theorem plaquette (hβ : 0 < β) :
    PlaquetteBounds (weight β) (exp (-(β * π ^ 2 / 2))) (ratio β π * exp (β * π ^ 2 / 2)) where
  continuous := (continuousOn_villainWeight hβ).comp_continuous (by fun_prop)
    (fun z ↦ ⟨(neg_nonpos.mpr pi_pos.le).trans (arccos_nonneg _), arccos_le_pi _⟩)
  central _ h := by rw [mul_comm h, mul_inv_cancel_right]
  lower_pos := exp_pos _
  bounds z := by
    obtain ⟨hl, hu⟩ := weight_bounds hβ z
    rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    constructor
    · refine le_trans ?_ hl
      rw [phaseCost, mantonCost, mul_neg, ← mul_div_assoc, exp_le_exp]
      have := arccos_nonneg (z : ℂ).re
      gcongr
      exact arccos_le_pi _
    · exact hu.trans (mul_le_of_le_one_right (zero_le_two.trans (ratio_pi_bounds hβ).1)
        (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le
          (neg_nonpos.mpr (by unfold phaseCost mantonCost; positivity)))))

/-- The local factor can be bounded independently of the coupling. -/
theorem phaseBounds (hβ : 1 ≤ β) :
    PhaseBounds manton_convex.action (weight β) β 3 where
  continuous := (plaquette (zero_lt_one.trans_le hβ)).continuous
  nonneg := manton_convex.action_nonneg (by simp [mantonCost])
  coupling := zero_le_one.trans hβ
  one_le := by norm_num
  bounds z := by
    have hp := zero_lt_one.trans_le hβ
    obtain ⟨hl, hu⟩ := weight_bounds hp z
    refine ⟨hl, hu.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)⟩
    have hπ : 2 ≤ 4 * π ^ 2 * β := by
      nlinarith only [pi_gt_three, mul_le_mul_of_nonneg_left hβ
        (by positivity : 0 ≤ 4 * π ^ 2), sq_nonneg (π - 3)]
    have he : exp (-(4 * π ^ 2 * β)) ≤ 1 / 3 := by
      rw [exp_neg, one_div]
      exact (inv_le_inv₀ (exp_pos _) (by norm_num)).mpr
        (by linarith only [hπ, add_one_le_exp (4 * π ^ 2 * β)])
    refine (ratio_pi_bounds hp).2.trans ?_
    rw [div_le_iff₀ (by linarith only [he])]
    linarith only [he]

open HeatBath HeatBath.Landscape

variable {V E ι : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  {Λ : LGT.Lattice V E} {Q : V → Circle} {l : Filter ι} {γ : ι → ℝ}

/-- A graph with arbitrary background and Villain factors at each vertex. -/
def graph (Λ : LGT.Lattice V E) (Q : V → Circle) (hβ : 0 < β) : Weight E Circle :=
  Λ.phaseWeight Q _ (plaquette hβ).continuous (plaquette hβ).pos

theorem graph_scales (hγ : ∀ i, 0 < γ i) (hb : Tendsto γ l atTop) :
    Scales (Λ.phaseAction Q manton_convex) γ (fun i ↦ graph Λ Q (hγ i)) l :=
  Λ.scales_of_phase_product Q manton_convex hb (Eventually.of_forall fun _ _ ↦ rfl)
    (hb.eventually eventually_weight_bounds)

variable [DecidableEq E] {r : V} {Φ : ℝ}
  (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- The gap exponents differ at *every* size covered by the two depth
theorems. The difference converges uniformly in the total phase to `π²/4`. -/
theorem manton_separation {n : ℝ} (hn : 4 ≤ n) (Φ : ℝ) :
    slipDepth mantonCost n 1 Φ - slipDepth mantonCost n 2 Φ =
      π ^ 2 / 4 - (π - |Φ|) ^ 2 / (2 * (n - 1) * (n - 2)) := by
  have h₁ : 0 < n - 1 := by linarith
  have h₂ : 0 < n - 2 := by linarith
  unfold slipDepth slipHeight
  rw [sub_sub_sub_cancel_right]
  unfold uniformCost mantonCost
  field_simp
  ring

theorem separation_bounds {n : ℝ} (hn : 4 ≤ n) (hΦ : |Φ| ≤ π) :
    π ^ 2 / 6 ≤ slipDepth mantonCost n 1 Φ - slipDepth mantonCost n 2 Φ ∧
    slipDepth mantonCost n 1 Φ - slipDepth mantonCost n 2 Φ ≤ π ^ 2 / 4 := by
  have h := manton_convex.slipDepth_separation one_pos one_le_two (by linarith : 2 * 2 ≤ n) hΦ
  rw [limitingDepth_manton one_pos, limitingDepth_manton (by norm_num)] at h
  norm_num [uniformCost, mantonCost] at h
  constructor <;> linarith only [h.1, h.2]

/-- Separation for arbitrary connected graphs with Villain factors, for
the whole angular space or any class of tests containing all functions of
the divergence and closed under constant shifts. -/
theorem gap_separation (p : ∀ v, Λ.Path v r) (hn : 4 ≤ Fintype.card V)
    (hQ : ∏ v, Q v = Circle.exp Φ) (hΦ : |Φ| ≤ π)
    (hγ : ∀ i, 0 < γ i) (hb : Tendsto γ l atTop) {S : ι → Set C(E → Circle, ℝ)}
    (hS : ∀ᶠ i in l, fiberTests (Λ.phaseField Q) ⊆ S i)
    (hs : ∀ᶠ i in l, ∀ f ∈ S i, ∀ c, ContinuousMap.const _ c + f ∈ S i) :
    let n : ℝ := Fintype.card V
    let W := fun i ↦ graph Λ Q (hγ i)
    Tendsto (fun i ↦ (log ((W i).gapL2 (fun _ ↦ ν)) -
      log ((W i).gradientGap ν (S i))) / γ i) l
      (𝓝 (π ^ 2 / 4 - (π - |Φ|) ^ 2 / (2 * (n - 1) * (n - 2)))) := by
  obtain ⟨hj, _, hg, _⟩ := Lattice.tendsto_log_phase_rates_of_scales p manton_convex hn
    hQ hΦ ν hb (graph_scales hγ hb) (θ := 0) le_rfl hS hs
  dsimp only
  simp_rw [sub_div]
  simpa only [neg_sub_neg, manton_separation (by exact_mod_cast hn : (4 : ℝ) ≤ Fintype.card V)]
    using hj.sub hg

/-- Arbitrarily small slack in the activation exponents on all connected
graphs above one size threshold. The background may change with the graph
or the coupling. -/
theorem uniform_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        {Λ : LGT.Lattice V E} {r : V} (_ : ∀ v, Λ.Path v r) (_ : k ≤ Fintype.card V)
        (Q : V → Circle) (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
        {β : ℝ} (hβ : 1 ≤ β) {S : Set C(E → Circle, ℝ)}
        (_ : fiberTests (Λ.phaseField Q) ⊆ S)
        (_ : ∀ f ∈ S, ∀ c, ContinuousMap.const _ c + f ∈ S),
      let W := graph Λ Q (zero_lt_one.trans_le hβ)
      let R := C * (Fintype.card E / (Fintype.card V : ℝ))
      W.gapL2 (fun _ ↦ ν) ≤ R * exp (β * (ε - π ^ 2 / 4)) ∧
      (∀ θ : ℝ, 0 ≤ θ → W.entropyRate (fun _ ↦ ν) univ θ ≤
        (1 + θ) * (R * exp (β * (ε - π ^ 2 / 4)))) ∧
      W.gradientGap ν S ≤ R * exp (β * (ε - π ^ 2 / 2)) ∧
      2 * W.gradientEntropyRate ν S ≤ R * exp (β * (ε - π ^ 2 / 2)) := by
  have h₀ : mantonCost 0 = 0 := by simp [mantonCost]
  obtain ⟨k, C, hc, hu⟩ := manton_convex.pairBarrier.uniform_upper
    (manton_convex.action_nonneg h₀) (manton_convex.action_one.trans h₀)
    (manton_convex.action_deriv manton_deriv) (by norm_num : (1 : ℝ) ≤ 3) hε
  refine ⟨k, C, hc, ?_⟩
  intro V E _ _ _ _ Λ r p hn Q ν _ _ β hβ S hS hs
  have h := hu p hn Q ν (phaseBounds hβ) hS hs
  rw [manton_convex.action_neg_one,
    show 2 * mantonCost (π / 2) = π ^ 2 / 4 by unfold mantonCost; ring] at h
  exact h

section Torus

open CircleHeatBath

variable {M N : ℕ} [NeZero M] [NeZero N]

theorem phaseTests_subset_gaugeInvariant :
    fiberTests ((dualTorus M N).phaseField 1) ⊆ gaugeInvariant M N := by
  exact AngleModel.phaseTests_subset_gaugeInvariant 1

theorem torus_scales (hγ : ∀ i, 0 < γ i) (hb : Tendsto γ l atTop) :
    Scales ((dualTorus M N).phaseAction 1 manton_convex)
      γ (fun i ↦ (plaquette (hγ i)).torus M N) l := by
  apply Lattice.scales_of_phase_product _ _ _ hb _ (hb.eventually eventually_weight_bounds)
  refine Eventually.of_forall fun i x ↦ ?_
  change torusWeight (weight (γ i)) x = _
  simp only [torusWeight, Lattice.phaseField, Pi.one_apply, one_mul, dualTorus_divergence,
    weight_inv]

/-- The two activation energies for the periodic two-dimensional U(1)
Villain model. All volumes with at least four plaquettes are allowed.
The two side lengths are held fixed while taking this limit. -/
theorem tendsto_log_torus_rates (hn : 4 ≤ M * N)
    (hγ : ∀ i, 0 < γ i) (hb : Tendsto γ l atTop) {θ : ℝ} (hθ : 0 ≤ θ)
    {S : ι → Set C((ZMod M × ZMod N) × Bool → Circle, ℝ)}
    (hS : ∀ᶠ i in l, gaugeInvariant M N ⊆ S i)
    (hs : ∀ᶠ i in l, ∀ f ∈ S i, ∀ c, ContinuousMap.const _ c + f ∈ S i) :
    let n := (↑(M * N) : ℝ)
    let j := 𝓝 (-(π ^ 2 * (n - 4) ^ 2 / (4 * n * (n - 2))))
    let g := 𝓝 (-(π ^ 2 * (n - 2) ^ 2 / (2 * n * (n - 1))))
    let W := fun i ↦ (plaquette (hγ i)).torus M N
    Tendsto (fun i ↦ log ((W i).gapL2 (fun _ ↦ ν)) / γ i) l j ∧
    Tendsto (fun i ↦ log ((W i).entropyRate (fun _ ↦ ν) univ θ) / γ i) l j ∧
    Tendsto (fun i ↦ log ((W i).gradientGap ν (S i)) / γ i) l g ∧
    Tendsto (fun i ↦ log ((W i).gradientEntropyRate ν (S i)) / γ i) l g := by
  have hc : 4 ≤ Fintype.card (ZMod M × ZMod N) := by
    simpa only [Fintype.card_prod, ZMod.card] using hn
  have h := Lattice.tendsto_log_phase_rates_of_scales
    (fun v ↦ (dualTorus_connected v).some) manton_convex hc (Φ := 0) (Q := 1)
    (by simp) (by simpa using pi_pos.le) ν hb (torus_scales hγ hb) hθ
    (hS.mono fun _ hi ↦ phaseTests_subset_gaugeInvariant.trans hi) hs
  have hp : (2 : ℝ) < Fintype.card (ZMod M × ZMod N) := by exact_mod_cast (by omega :
    2 < Fintype.card (ZMod M × ZMod N))
  rw [slipDepth_manton zero_lt_two hp, slipDepth_manton one_pos (one_lt_two.trans hp)] at h
  norm_num [Fintype.card_prod, ZMod.card, mul_pow] at h ⊢
  exact h

theorem graph_dualTorus (hβ : 0 < β) :
    graph (dualTorus M N) 1 hβ = (plaquette hβ).torus M N := by
  apply Weight.ext
  ext x
  change (∏ v, weight β ((dualTorus M N).phaseField 1 x v)) = torusWeight (weight β) x
  simp only [torusWeight, Lattice.phaseField, Pi.one_apply, one_mul, dualTorus_divergence,
    weight_inv]

/-- Periodic U(1) rates with a uniform size threshold for each slack.
In particular this applies along trajectories of fixed physical area. -/
theorem uniform_torus_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {M N : ℕ} [NeZero M] [NeZero N], k ≤ M * N →
      ∀ {β : ℝ} (hβ : 1 ≤ β) {S : Set C((ZMod M × ZMod N) × Bool → Circle, ℝ)},
        gaugeInvariant M N ⊆ S → (∀ f ∈ S, ∀ c, ContinuousMap.const _ c + f ∈ S) →
      let W := (plaquette (zero_lt_one.trans_le hβ)).torus M N
      W.gapL2 (fun _ ↦ ν) ≤ C * exp (β * (ε - π ^ 2 / 4)) ∧
      (∀ θ : ℝ, 0 ≤ θ → W.entropyRate (fun _ ↦ ν) univ θ ≤
        (1 + θ) * (C * exp (β * (ε - π ^ 2 / 4)))) ∧
      W.gradientGap ν S ≤ C * exp (β * (ε - π ^ 2 / 2)) ∧
      2 * W.gradientEntropyRate ν S ≤ C * exp (β * (ε - π ^ 2 / 2)) := by
  obtain ⟨k, C, hc, hu⟩ := uniform_upper hε
  refine ⟨k, C * 2, by positivity, ?_⟩
  intro M N _ _ hn β hβ S hS hs
  have hn' : k ≤ Fintype.card (ZMod M × ZMod N) := by
    simpa only [Fintype.card_prod, ZMod.card] using hn
  have h := hu (fun v ↦ (dualTorus_connected v).some) hn' 1 ν hβ
    (phaseTests_subset_gaugeInvariant.trans hS) hs
  have he : (Fintype.card ((ZMod M × ZMod N) × Bool) : ℝ) /
      Fintype.card (ZMod M × ZMod N) = 2 := by
    rw [Fintype.card_prod _ Bool, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat,
      mul_div_cancel_left₀ _ (by positivity)]
  rwa [he, graph_dualTorus] at h

end Torus

/-- **Two distinct activation energies in a joint limit.**
One independent clock per link, or one squared angular derivative
per link. The coupling and plaquette count tend to infinity at arbitrary
relative speeds, including trajectories of constant physical area. -/
theorem tendsto_log_growing_torus_rates
    {M N : ι → ℕ} [∀ i, NeZero (M i)] [∀ i, NeZero (N i)]
    (hγ : ∀ i, 0 < γ i) (hb : Tendsto γ l atTop)
    (hn : Tendsto (fun i ↦ M i * N i) l atTop)
    {θ : ℝ} (hθ : 0 ≤ θ)
    {S : ∀ i, Set C((ZMod (M i) × ZMod (N i)) × Bool → Circle, ℝ)}
    (hS : ∀ᶠ i in l, CircleHeatBath.gaugeInvariant (M i) (N i) ⊆ S i)
    (hs : ∀ᶠ i in l, ∀ g ∈ S i, ∀ c, ContinuousMap.const _ c + g ∈ S i) :
    let W := fun i ↦ (plaquette (hγ i)).torus (M i) (N i)
    let j := 𝓝 (-(π ^ 2 / 4))
    let g := 𝓝 (-(π ^ 2 / 2))
    Tendsto (fun i ↦ log ((W i).gapL2 (fun _ ↦ ν)) / γ i) l j ∧
    Tendsto (fun i ↦ log ((W i).entropyRate (fun _ ↦ ν) univ θ) / γ i) l j ∧
    Tendsto (fun i ↦ log ((W i).gradientGap ν (S i)) / γ i) l g ∧
    Tendsto (fun i ↦ log ((W i).gradientEntropyRate ν (S i)) / γ i) l g := by
  have h := manton_convex.tendsto_log_growing_torus_rates (by simp [mantonCost])
    manton_deriv ν (M := M) (N := N) (b := fun _ ↦ 3)
    (W := fun i ↦ (plaquette (hγ i)).torus (M i) (N i))
    hb hn (hb.const_div_atTop _) ((hb.eventually (eventually_ge_atTop 1)).mono
      fun _ h ↦ ⟨_, phaseBounds h, fun _ ↦ rfl⟩) hθ hS hs
  rw [show 2 * mantonCost (π / 2) = π ^ 2 / 4 by unfold mantonCost; ring] at h
  exact h

end Villain

end LGT

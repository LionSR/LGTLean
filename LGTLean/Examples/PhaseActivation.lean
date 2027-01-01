/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleLangevin
import LGTLean.Gauge.LatticeIso
import LGTLean.Gauge.PhaseOscillation
import LGTLean.Gauge.PhasePair

/-!
# Exact joint activation laws on growing graphs

The action is continuous on the circle, nonnegative, and vanishes to
first order at the identity. Every two phases summing across the cut
cost at least `J`. This gives a jump obstruction at `J` and an angular
obstruction at the cost of the antipode. Neither convexity nor a fixed
relation between coupling and graph size enters this direction.

For even convex lifts these bounds match both entropy comparisons
from `Gauge/PhaseRelaxation`. They yield distinct exact activation
exponents for the jump and derivative forms for strictly convex lifts.
The results cover any relative growth of coupling and volume, including
periodic two-dimensional U(1) at any aspect ratio.

For arbitrary connected sublevels the jump barrier is the largest
minimum two-phase cost under a fixed product constraint. The two cuts,
for single phases and for products, need not occur at the same point.

For angular motion alone the cut may be placed at any maximum. This
identifies the barrier with oscillation for arbitrary smooth costs
and finite minima, even when the local action varies with the graph
and converges only uniformly.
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

/-- For any positive tolerance, a regular winding test and a bounded
set of rotations of low total cost. The jump exponent can be zero
when only angular motion is under study. -/
def WindingTests (a : C(Circle, ℝ)) (J D : ℝ)
    (F : Circle → ℝ := fun z ↦ (z : ℂ).arg) : Prop :=
  ∀ ε > 0, ∃ (k : ℕ) (g q : C(Circle, ℝ)) (C : ℝ), 2 ≤ k ∧ 0 < C ∧
    SlipTest a g q (J - ε) (D - ε) C F ∧ Nonempty (PhaseCover a g k ε)

theorem PairBarrier.windingTests (h : PairBarrier a J) (ha : 0 ≤ a) (h₀ : a 1 = 0)
    (hd : HasDerivAt (fun t ↦ a (Circle.exp t)) 0 0) : WindingTests a J (a (-1)) :=
  fun _ he ↦ h.exists_cover ha h₀ hd he

variable {F : Circle → ℝ}

/-- A local lift near the identity is enough to build the displacement test. -/
theorem windingTests_of_local {D : ℝ} (h₀ : a 1 = 0)
    (hd : HasDerivAt (fun t ↦ a (Circle.exp t)) 0 0)
    (h : ∀ ε > 0, ∃ (g q : C(Circle, ℝ)) (C : ℝ), 0 < C ∧
      SlipTest a g q (J - ε) (D - ε) C F ∧ ∀ᶠ t in 𝓝 0, g (Circle.exp t) = t) :
    WindingTests a J D F := by
  intro ε he
  obtain ⟨g, q, C, hC, ht, hg⟩ := h ε he
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hg
  have hlim : Tendsto (fun k : ℕ ↦ 3 * π / k) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  obtain ⟨k, hk, hcost, hu⟩ := ((eventually_ge_atTop 2).and
    ((small_phase_costs h₀ hd (by positivity : 0 < 3 * π) he).and
      (hlim.eventually_lt_const hδ))).exists
  refine ⟨k, g, q, C, hk, hC, ht, exists_phaseCover (by omega) hcost fun t h ↦ hδ' ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact h.trans_lt hu

/-- Only the low-cost pair sums need to factor through a product.
The test itself is regularized in a neighborhood of the one-site cut. -/
theorem windingTests_of_product (ha : 0 ≤ a) (h₀ : a 1 = 0)
    (hd : HasDerivAt (fun t ↦ a (Circle.exp t)) 0 0) {z : Circle} (hz : z ≠ 1)
    (hj : J ≤ a z)
    (hF : ∀ p q, a p + a q < J → cutAngle z p + cutAngle z q = F (p * q)) :
    WindingTests a J (a z) F := by
  apply windingTests_of_local h₀ hd
  intro ε he
  let y := (-z)⁻¹
  have hy : y ≠ -1 := by
    intro h
    have h' : -z = -1 := by simpa [y] using congrArg Inv.inv h
    exact hz (neg_injective h')
  let u : C(Circle, ℝ) := ⟨fun w ↦ a (w * -z), a.continuous.comp
    (continuous_id.mul continuous_const)⟩
  have hz' : u (-1) = a z := by change a (-1 * -z) = _; simp
  obtain ⟨c, hc, hc', hd'⟩ := exists_threshold (a := u) (d := a z - ε)
    (by rw [hz']; exact sub_lt_self _ he)
  obtain ⟨b, hb, hb'⟩ := exists_between (max_lt hc' (action_lt_of_ne hy))
  have hy' := lt_of_le_of_lt (le_max_right _ _) hb
  have hui (w : Circle) (hw : a w < a z - ε) : action (w * y) < b :=
    (hd' _ (by simpa [u, y] using hw)).trans (lt_of_le_of_lt (le_max_left _ _) hb)
  let g : C(Circle, ℝ) := ⟨fun w ↦ charge b (w * y) - charge b y,
    ((continuous_charge hb').comp (continuous_id.mul continuous_const)).sub continuous_const⟩
  let q : C(Circle, ℝ) := ⟨fun w ↦ CircleHeatBath.slope b (w * y),
    (continuous_slope hb').comp (continuous_id.mul continuous_const)⟩
  have hq (w) : |q w| ≤ ‖q‖ := by simpa only [← norm_eq_abs] using q.norm_coe_le_norm w
  refine ⟨g, q, max ((4 * π) ^ 2) ((2 * ‖q‖) ^ 2), lt_max_of_lt_left (by positivity),
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p r h
    have h' := h.trans_le (sub_le_sub hj le_rfl)
    have hp := hui p ((le_add_of_nonneg_right (ha r)).trans_lt h')
    have hr := hui r ((le_add_of_nonneg_left (ha p)).trans_lt h')
    change charge b (p * y) - charge b y + (charge b (r * y) - charge b y) = _
    rw [charge_eq hb' _ hp.le, charge_eq hb' _ hr.le, charge_eq hb' _ hy'.le]
    exact hF p r (h.trans (sub_lt_self _ he))
  · intro p r
    have h := (along_pair hb' (p * y) (r * y)).sub_const (charge b y + charge b y)
    simp only [← sub_add_sub_comm, ← mul_assoc] at h
    exact h
  · intro p r h
    have hp := hui p ((le_add_of_nonneg_right (ha r)).trans_lt h)
    have hr := hui r ((le_add_of_nonneg_left (ha p)).trans_lt h)
    exact (slope_one hb' hp).trans (slope_one hb' hr).symm
  · intro p r s t
    refine le_trans ?_ (le_max_left _ _)
    rw [sq_le_sq, abs_of_pos (by positivity : 0 < 4 * π), abs_le]
    have hm (w : Circle) : -π ≤ g w + charge b y ∧ g w + charge b y ≤ π := by
      change -π ≤ charge b (w * y) - charge b y + charge b y ∧
        charge b (w * y) - charge b y + charge b y ≤ π
      rw [sub_add_cancel]
      exact abs_le.mp (charge_bound _ _)
    constructor <;> linarith only [hm p, hm r, hm s, hm t]
  · intro p r
    refine le_trans ?_ (le_max_right _ _)
    rw [sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ 2 * ‖q‖), two_mul]
    exact (abs_sub _ _).trans (add_le_add (hq _) (hq _))
  · have hu : ∀ᶠ t : ℝ in 𝓝 0, action (Circle.exp t * y) < b :=
      (show Continuous (fun t : ℝ ↦ action (Circle.exp t * y)) from
        continuous_action.comp (Circle.exp.continuous.mul continuous_const)).continuousAt
        |>.eventually (gt_mem_nhds (by simpa using hy'))
    have hw : ∀ᶠ t : ℝ in 𝓝 0, action (Circle.exp t) + action y < 2 :=
      (show Continuous (fun t : ℝ ↦ action (Circle.exp t) + action y) from
        (continuous_action.comp Circle.exp.continuous).add continuous_const).continuousAt
        |>.eventually (gt_mem_nhds (by simpa [CircleHeatBath.action] using action_lt_of_ne hy))
    filter_upwards [hu, hw, Ioo_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos] with t hu hw ht
    change charge b (Circle.exp t * y) - charge b y = t
    rw [charge_eq hb' _ hu.le, charge_eq hb' _ hy'.le, arg_mul_of_action_lt hw,
      Circle.arg_exp ht.1 ht.2.le, add_sub_cancel_right]

/-- Place the cut wherever the energy is high, using only the angular barrier. -/
theorem windingTests_of_cut (ha : 0 ≤ a) (h₀ : a 1 = 0)
    (hd : HasDerivAt (fun t ↦ a (Circle.exp t)) 0 0) (z : Circle) (hz : z ≠ 1) :
    WindingTests a 0 (a z) := by
  refine windingTests_of_product ha h₀ hd hz (ha z) ?_
  intro p q h
  exact False.elim ((add_nonneg (show 0 ≤ a p from ha p) (ha q)).not_gt h)

/-- Choose independent cuts at the highest one-phase and two-phase
costs. The jump obstruction only uses connectedness below the latter. -/
theorem windingTests_of_sublevels (ha : 0 ≤ a) (h₀ : a 1 = 0)
    (hd : HasDerivAt (fun t ↦ a (Circle.exp t)) 0 0)
    (hw : ∀ r, a r < pairHeight a → IsPreconnected {u | a u ≤ a r})
    {z : Circle} (hz : ∀ y, a y ≤ a z) :
    ∃ t, WindingTests a (pairHeight a) (a z) (cutAngle t) := by
  obtain ⟨t, ht⟩ := (pairHeight_max a).1
  have hJ := pairCover_iff.mp (PairCover.of_bound h₀ hz)
  have hcut : ∃ w : Circle, w ≠ 1 ∧ a w = a z := by
    by_cases h : z = 1
    · refine ⟨-1, ?_, le_antisymm (hz _) ?_⟩
      · intro he
        have h' := congrArg (fun u : Circle ↦ (u : ℂ).re) he
        norm_num at h'
      · rw [h, h₀]
        exact ha _
    exact ⟨z, h, rfl⟩
  obtain ⟨w, hw', he⟩ := hcut
  rw [← he] at hJ ⊢
  exact ⟨t, windingTests_of_product ha h₀ hd hw' hJ fun _ _ h ↦
    cutAngle_add_of_sublevels ha h₀ hw hJ ht.ge h⟩

/-- A joint estimate, valid even if the number of vertices grows faster
than every exponential in the coupling. For any fixed slack, the same
constant works for every admissible graph and every background. -/
theorem WindingTests.uniform_upper_scaled {D : ℝ} (h : WindingTests a J D F)
    (hε : 0 < ε) :
    ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        {Λ : LGT.Lattice V E} {r : V} (_ : ∀ v, Λ.Path v r) (_ : k ≤ Fintype.card V)
        (Q : V → Circle) (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
        {w : Circle → ℝ} {β B : ℝ} (hw : PhaseBounds a w β B)
        {S : Set C(E → Circle, ℝ)} (_ : fiberTests (Λ.phaseField Q) ⊆ S)
        (_ : ∀ f ∈ S, ∀ c, ContinuousMap.const _ c + f ∈ S),
      let W := hw.density Λ Q
      let R := C * B ^ (2 * k) * (Fintype.card E / (Fintype.card V : ℝ))
      W.gapL2 (fun _ ↦ ν) ≤ R * exp (β * (ε - J)) ∧
      (∀ θ : ℝ, 0 ≤ θ → W.entropyRate (fun _ ↦ ν) univ θ ≤
        (1 + θ) * (R * exp (β * (ε - J)))) ∧
      W.gradientGap ν S ≤ R * exp (β * (ε - D)) ∧
      2 * W.gradientEntropyRate ν S ≤ R * exp (β * (ε - D)) := by
  obtain ⟨k, g, q, L, hk, hL, ht, ⟨P⟩⟩ :=
    h _ (show 0 < ε / 3 by positivity)
  refine ⟨k, P.prefactor 1 L, P.prefactor_pos (by omega) le_rfl hL, ?_⟩
  intro V E _ _ _ _ Λ r p hn Q ν _ _ w β B hw S hS hs
  have hu := P.rates_upper Q ν p hw ht hL.le hk hn (hS (Λ.phaseTest_mem Q g)) hs
  rw [show 2 * (ε / 3) - (J - ε / 3) = ε - J by ring,
    show 2 * (ε / 3) - (D - ε / 3) = ε - D by ring] at hu
  have hr : P.prefactor B L = P.prefactor 1 L * B ^ (2 * k) := by
    unfold PhaseCover.prefactor
    rw [one_pow, mul_comm 2 k, pow_mul]
    ring
  rwa [hr] at hu

/-- The principal branch gives both bounds at once. -/
theorem PairBarrier.uniform_upper_scaled (h : PairBarrier a J) (ha : 0 ≤ a) (h₀ : a 1 = 0)
    (hd : HasDerivAt (fun t ↦ a (Circle.exp t)) 0 0) (hε : 0 < ε) :
    ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        {Λ : LGT.Lattice V E} {r : V} (_ : ∀ v, Λ.Path v r) (_ : k ≤ Fintype.card V)
        (Q : V → Circle) (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
        {w : Circle → ℝ} {β B : ℝ} (hw : PhaseBounds a w β B)
        {S : Set C(E → Circle, ℝ)} (_ : fiberTests (Λ.phaseField Q) ⊆ S)
        (_ : ∀ f ∈ S, ∀ c, ContinuousMap.const _ c + f ∈ S),
      let W := hw.density Λ Q
      let R := C * B ^ (2 * k) * (Fintype.card E / (Fintype.card V : ℝ))
      W.gapL2 (fun _ ↦ ν) ≤ R * exp (β * (ε - J)) ∧
      (∀ θ : ℝ, 0 ≤ θ → W.entropyRate (fun _ ↦ ν) univ θ ≤
        (1 + θ) * (R * exp (β * (ε - J)))) ∧
      W.gradientGap ν S ≤ R * exp (β * (ε - a (-1))) ∧
      2 * W.gradientEntropyRate ν S ≤ R * exp (β * (ε - a (-1))) :=
  (h.windingTests ha h₀ hd).uniform_upper_scaled hε

/-- Fixed distortion version of `PairBarrier.uniform_upper_scaled`. -/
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
  obtain ⟨k, C, hc, h'⟩ := h.uniform_upper_scaled ha h₀ hd hε
  refine ⟨k, C * B ^ (2 * k), by positivity, ?_⟩
  intro V E _ _ _ _ Λ r p hn Q ν _ _ w β hw S hS hs
  exact h' p hn Q ν hw hS hs

theorem phaseTests_subset_gaugeInvariant {M N : ℕ} [NeZero M] [NeZero N]
    (Q : ZMod M × ZMod N → Circle) :
    fiberTests ((dualTorus M N).phaseField Q) ⊆ gaugeInvariant M N := by
  intro f hf k x
  apply hf
  funext v
  simp only [Lattice.phaseField, dualTorus_divergence, GroupElement.holonomy_gaugeAct,
    mul_comm (k v), mul_inv_cancel_right]

namespace ConvexPhase

variable {f : ℝ → ℝ}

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

section Joint

variable {ι : Type*} {l : Filter ι} {β b : ι → ℝ} {d : ι → ℕ}

private theorem edge_ratio {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {Λ : LGT.Lattice V E} {D : ℕ} (hd : ∀ v, Λ.linkDegree univ v ≤ D)
    (hn : 0 < Fintype.card V) :
    Fintype.card E / (Fintype.card V : ℝ) ≤ (D : ℝ) + 1 := by
  have h : Fintype.card E ≤ (D + 1) * Fintype.card V := calc
    _ = ∑ v, #{e | Λ.src e = v} :=
      by simp only [sum_card_fiberwise_eq_card_filter, mem_univ, filter_true, card_univ]
    _ ≤ ∑ _v : V, (D + 1) := sum_le_sum fun v _ ↦
      (Nat.le_add_right _ _).trans ((hd v).trans (Nat.le_succ _))
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card V)).mpr (by exact_mod_cast h)

private theorem eventual_prefactor (hb : Tendsto β l atTop)
    (hd : Tendsto (fun i ↦ log ((d i : ℝ) + 1) / β i) l (𝓝 0))
    (hB : Tendsto (fun i ↦ log (b i) / β i) l (𝓝 0))
    {C : ℝ} (hc : 0 < C) (p q : ℕ) (he : 0 < ε) :
    ∀ᶠ i in l, 1 ≤ b i → C * (d i + 1 : ℝ) ^ p * b i ^ q ≤ exp (β i * ε) := by
  have h := ((hb.const_div_atTop (log C)).add (hd.const_mul (p : ℝ))).add (hB.const_mul (q : ℝ))
  simp only [mul_zero, add_zero] at h
  filter_upwards [hb.eventually (eventually_gt_atTop 0), h.eventually_lt_const he] with i hi h b₁
  rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
    log_mul hc.ne' (by positivity), log_pow, log_pow, mul_comm (β i), ← div_le_iff₀ hi]
  simpa only [add_div, mul_div_assoc] using h.le

/-- Bounds on a rate with a prescribed exponential tolerance.
The two exponents need not agree. -/
def RateInterval (γ D d ε Δ : ℝ) : Prop :=
  exp (γ * (-D - ε)) ≤ Δ ∧ Δ ≤ exp (γ * (ε - d))

theorem RateInterval.tendsto_log {Δ : ι → ℝ} {D : ℝ} (hb : Tendsto β l atTop)
    (h : ∀ ε > 0, ∀ᶠ i in l, RateInterval (β i) D D ε (Δ i)) :
    Tendsto (fun i ↦ log (Δ i) / β i) l (𝓝 (-D)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hb.eventually (eventually_gt_atTop 0), h _ (half_pos he)] with i hi h
  have hp := (exp_pos _).trans_le h.1
  have hl := log_le_log (exp_pos _) h.1
  have hu := log_le_log hp h.2
  rw [log_exp] at hl hu
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hi, div_lt_iff₀ hi]
  constructor <;> nlinarith only [hl, hu, mul_pos hi he]

private theorem RateInterval.of_bounds {γ D d ε K R Δ : ℝ} (hK : 0 < K)
    (hk : K ≤ exp (γ * (ε / 2))) (hr : R ≤ exp (γ * (ε / 2)))
    (hl : (K * exp (γ * (D + ε / 2)))⁻¹ ≤ Δ)
    (hu : Δ ≤ R * exp (γ * (ε / 2 - d))) : RateInterval γ D d ε Δ := by
  constructor
  · apply le_trans _ hl
    rw [show γ * (-D - ε) = -(γ * (ε / 2) + γ * (D + ε / 2)) by ring, exp_neg, exp_add]
    exact (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hk (exp_pos _).le))
  · apply hu.trans
    rw [show γ * (ε - d) = γ * (ε / 2) + γ * (ε / 2 - d) by ring, exp_add]
    exact mul_le_mul_of_nonneg_right hr (exp_pos _).le

/-- Transfer the two geometric upper heights and two winding
obstructions to all four rates. Different barriers may be used when
the geometry is sharp for one dynamics alone. -/
theorem WindingTests.growing_bounds {D J' D' : ℝ} (hu : WindingTests a J' D' F)
    (hl : Lattice.PhaseBarriers a J D) (h₀ : a 1 = 0)
    (ha' : HasDerivAt (fun t ↦ a (Circle.exp t)) 0 0)
    (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    {V E : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    {Λ : ∀ i, LGT.Lattice (V i) (E i)} {Q : ∀ i, V i → Circle}
    {W : ∀ i, Weight (E i) Circle} {S : ∀ i, Set C(E i → Circle, ℝ)}
    (hb : Tendsto β l atTop) (hn : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (hp : ∀ᶠ i in l, ∃ r, ∀ v, Nonempty ((Λ i).Path v r))
    (hdeg : ∀ᶠ i in l, ∀ v, (Λ i).linkDegree univ v ≤ d i)
    (hd : Tendsto (fun i ↦ log ((d i : ℝ) + 1) / β i) l (𝓝 0))
    (hB : Tendsto (fun i ↦ log (b i) / β i) l (𝓝 0))
    (hw : ∀ᶠ i in l, ∃ w, ∃ h : PhaseBounds a w (β i) (b i),
      W i = h.density (Λ i) (Q i))
    {θ : ℝ} (hθ : 0 ≤ θ) (hS : ∀ᶠ i in l, fiberTests ((Λ i).phaseField (Q i)) ⊆ S i)
    (hs : ∀ᶠ i in l, ∀ g ∈ S i, ∀ c, ContinuousMap.const _ c + g ∈ S i) (he : 0 < ε) :
    ∀ᶠ i in l,
      RateInterval (β i) J J' ε ((W i).gapL2 (fun _ ↦ ν)) ∧
      RateInterval (β i) J J' ε ((W i).entropyRate (fun _ ↦ ν) univ θ) ∧
      RateInterval (β i) D D' ε ((W i).gradientGap ν (S i)) ∧
      RateInterval (β i) D D' ε ((W i).gradientEntropyRate ν (S i)) := by
  obtain ⟨k, hk, C, hC, hl⟩ := hl.uniform_relaxation ν h₀ ha' (half_pos he)
  obtain ⟨m, A, hA, hu⟩ := hu.uniform_upper_scaled (half_pos he)
  filter_upwards [hp, hdeg, hw, hS, hs, hn.eventually (eventually_ge_atTop (max k m)),
    eventual_prefactor hb hd hB hC 2 (46 * k + 6) (half_pos he),
    eventual_prefactor hb hd hB (show 0 < (1 + θ) * A by positivity) 1 (2 * m)
      (half_pos he)] with i hp hdeg hw hS hs hn hLo hUp
  obtain ⟨r, hpath⟩ := hp
  let p := fun v ↦ (hpath v).some
  obtain ⟨w, h, hW⟩ := hw
  rw [hW]
  have h₁ := h.one_le
  obtain ⟨ht, ha⟩ := hl p hdeg ((le_max_left _ _).trans hn) (Q i) h
  obtain ⟨h₁l, h₂l, h₃l, h₄l⟩ := Lattice.rates_of_phase_relaxation ν p
    (by omega) hS hs (by positivity) (by positivity) ht ha
  have hu' := hu p ((le_max_right _ _).trans hn) (Q i) ν h hS hs
  obtain ⟨h₁u, h₂u, h₃u, h₄u⟩ := hu'
  let R := A * b i ^ (2 * m) * (Fintype.card (E i) / (Fintype.card (V i) : ℝ))
  have hR : R ≤ exp (β i * (ε / 2)) ∧ (1 + θ) * R ≤ exp (β i * (ε / 2)) := by
    have hr : (1 + θ) * R ≤ exp (β i * (ε / 2)) := by
      apply le_trans _ (hUp h₁)
      rw [pow_one]
      unfold R
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (edge_ratio hdeg (by omega)) (by positivity)) (by positivity)) (le_of_eq ?_)
      ring
    exact ⟨le_trans (le_mul_of_one_le_left (by unfold R; positivity)
      (le_add_of_nonneg_right hθ)) hr, hr⟩
  have H₂ := h₂u _ hθ
  rw [← mul_assoc] at H₂
  exact ⟨RateInterval.of_bounds (by positivity) (hLo h₁) hR.1 h₁l h₁u,
    RateInterval.of_bounds (by positivity) (hLo h₁) hR.2 (h₂l _ hθ) H₂,
    RateInterval.of_bounds (by positivity) (hLo h₁) hR.1 h₃l h₃u,
    RateInterval.of_bounds (by positivity) (hLo h₁) hR.1 h₄l
      (le_trans (le_mul_of_one_le_left (lt_of_lt_of_le (by positivity) h₄l).le one_le_two) h₄u)⟩

/-- Matching geometric heights and winding barriers give exact rates. -/
theorem WindingTests.tendsto_log_growing_rates {D : ℝ} (hu : WindingTests a J D F)
    (hl : Lattice.PhaseBarriers a J D) (h₀ : a 1 = 0)
    (ha' : HasDerivAt (fun t ↦ a (Circle.exp t)) 0 0)
    (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    {V E : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    {Λ : ∀ i, LGT.Lattice (V i) (E i)} {Q : ∀ i, V i → Circle}
    {W : ∀ i, Weight (E i) Circle} {S : ∀ i, Set C(E i → Circle, ℝ)}
    (hb : Tendsto β l atTop) (hn : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (hp : ∀ᶠ i in l, ∃ r, ∀ v, Nonempty ((Λ i).Path v r))
    (hdeg : ∀ᶠ i in l, ∀ v, (Λ i).linkDegree univ v ≤ d i)
    (hd : Tendsto (fun i ↦ log ((d i : ℝ) + 1) / β i) l (𝓝 0))
    (hB : Tendsto (fun i ↦ log (b i) / β i) l (𝓝 0))
    (hw : ∀ᶠ i in l, ∃ w, ∃ h : PhaseBounds a w (β i) (b i),
      W i = h.density (Λ i) (Q i))
    {θ : ℝ} (hθ : 0 ≤ θ) (hS : ∀ᶠ i in l, fiberTests ((Λ i).phaseField (Q i)) ⊆ S i)
    (hs : ∀ᶠ i in l, ∀ g ∈ S i, ∀ c, ContinuousMap.const _ c + g ∈ S i) :
    let j := 𝓝 (-J)
    let g := 𝓝 (-D)
    Tendsto (fun i ↦ log ((W i).gapL2 (fun _ ↦ ν)) / β i) l j ∧
    Tendsto (fun i ↦ log ((W i).entropyRate (fun _ ↦ ν) univ θ) / β i) l j ∧
    Tendsto (fun i ↦ log ((W i).gradientGap ν (S i)) / β i) l g ∧
    Tendsto (fun i ↦ log ((W i).gradientEntropyRate ν (S i)) / β i) l g := by
  have H (ε : ℝ) (he : 0 < ε) := hu.growing_bounds hl h₀ ha' ν hb hn hp hdeg hd hB hw hθ hS hs he
  exact ⟨RateInterval.tendsto_log hb fun _ he ↦ (H _ he).mono fun _ h ↦ h.1,
    RateInterval.tendsto_log hb fun _ he ↦ (H _ he).mono fun _ h ↦ h.2.1,
    RateInterval.tendsto_log hb fun _ he ↦ (H _ he).mono fun _ h ↦ h.2.2.1,
    RateInterval.tendsto_log hb fun _ he ↦ (H _ he).mono fun _ h ↦ h.2.2.2⟩

/-- **Joint activation for arbitrary single-well costs.** A local cost
with connected sublevels, vanishing to first order at the identity,
has jump exponent given by the worst constrained pair minimum. The
angular exponent is the full height. The background and the relative
growth of volume and coupling are unrestricted. -/
theorem SingleWell.tendsto_log_growing_rates (h : SingleWell a)
    (ha : 0 ≤ a) (h₀ : a 1 = 0) (ha' : HasDerivAt (fun t ↦ a (Circle.exp t)) 0 0)
    {z : Circle} (hz : ∀ y, a y ≤ a z)
    (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    {V E : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    {Λ : ∀ i, LGT.Lattice (V i) (E i)} {Q : ∀ i, V i → Circle}
    {W : ∀ i, Weight (E i) Circle} {S : ∀ i, Set C(E i → Circle, ℝ)}
    (hb : Tendsto β l atTop) (hn : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (hp : ∀ᶠ i in l, ∃ r, ∀ v, Nonempty ((Λ i).Path v r))
    (hdeg : ∀ᶠ i in l, ∀ v, (Λ i).linkDegree univ v ≤ d i)
    (hd : Tendsto (fun i ↦ log ((d i : ℝ) + 1) / β i) l (𝓝 0))
    (hB : Tendsto (fun i ↦ log (b i) / β i) l (𝓝 0))
    (hw : ∀ᶠ i in l, ∃ w, ∃ h : PhaseBounds a w (β i) (b i),
      W i = h.density (Λ i) (Q i))
    {θ : ℝ} (hθ : 0 ≤ θ) (hS : ∀ᶠ i in l, fiberTests ((Λ i).phaseField (Q i)) ⊆ S i)
    (hs : ∀ᶠ i in l, ∀ g ∈ S i, ∀ c, ContinuousMap.const _ c + g ∈ S i) :
    let j := 𝓝 (-pairHeight a)
    let g := 𝓝 (-a z)
    Tendsto (fun i ↦ log ((W i).gapL2 (fun _ ↦ ν)) / β i) l j ∧
    Tendsto (fun i ↦ log ((W i).entropyRate (fun _ ↦ ν) univ θ) / β i) l j ∧
    Tendsto (fun i ↦ log ((W i).gradientGap ν (S i)) / β i) l g ∧
    Tendsto (fun i ↦ log ((W i).gradientEntropyRate ν (S i)) / β i) l g := by
  obtain ⟨_, hu⟩ := windingTests_of_sublevels ha h₀ ha' (fun r _ ↦ h r) hz
  exact hu.tendsto_log_growing_rates (Lattice.phaseBarriers_of_singleWell h ha hz)
    h₀ ha' ν hb hn hp hdeg hd hB hw hθ hS hs

private theorem reverse_path {V E : Type*} {Γ : LGT.Lattice V E} {x y : V}
    (p : Γ.Path x y) : Nonempty (Γ.reverse.Path x y) := by
  induction p with
  | nil x => exact ⟨.nil x⟩
  | forward e _ ih => exact ⟨.backward e ih.some⟩
  | backward e _ ih => exact ⟨.forward e ih.some⟩

private theorem reverse_phase {M N : ℕ} [NeZero M] [NeZero N]
    (x : (ZMod M × ZMod N) × Bool → Circle) (v : ZMod M × ZMod N) :
    (dualTorus M N).reverse.phaseField 1 x v = (rectangularPlaquette v).holonomy x := by
  have he : (dualTorus M N).reverse.circleDivergence v x =
      ((dualTorus M N).circleDivergence v x)⁻¹ := by
    rw [Lattice.circleDivergence_eq, Lattice.circleDivergence_eq, inv_div]
    rfl
  rw [Lattice.phaseField, Pi.one_apply, one_mul, he, dualTorus_divergence, inv_inv]

/-- Transfer matching barriers to periodic gauge theory. Reversing the
dual links makes the divergence the plaquette itself, so the local
cost may distinguish a holonomy from its inverse. -/
theorem WindingTests.tendsto_log_growing_torus_rates {D : ℝ} (hu : WindingTests a J D F)
    (hl : Lattice.PhaseBarriers a J D) (h₀ : a 1 = 0)
    (ha' : HasDerivAt (fun t ↦ a (Circle.exp t)) 0 0)
    (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    {M N : ι → ℕ} [∀ i, NeZero (M i)] [∀ i, NeZero (N i)]
    {W : ∀ i, Weight ((ZMod (M i) × ZMod (N i)) × Bool) Circle}
    {S : ∀ i, Set C((ZMod (M i) × ZMod (N i)) × Bool → Circle, ℝ)}
    (hb : Tendsto β l atTop) (hn : Tendsto (fun i ↦ M i * N i) l atTop)
    (hB : Tendsto (fun i ↦ log (b i) / β i) l (𝓝 0))
    (hw : ∀ᶠ i in l, ∃ w, PhaseBounds a w (β i) (b i) ∧
      ∀ x, (W i).val x = torusWeight w x)
    {θ : ℝ} (hθ : 0 ≤ θ) (hS : ∀ᶠ i in l, gaugeInvariant (M i) (N i) ⊆ S i)
    (hs : ∀ᶠ i in l, ∀ g ∈ S i, ∀ c, ContinuousMap.const _ c + g ∈ S i) :
    let j := 𝓝 (-J)
    let g := 𝓝 (-D)
    Tendsto (fun i ↦ log ((W i).gapL2 (fun _ ↦ ν)) / β i) l j ∧
    Tendsto (fun i ↦ log ((W i).entropyRate (fun _ ↦ ν) univ θ) / β i) l j ∧
    Tendsto (fun i ↦ log ((W i).gradientGap ν (S i)) / β i) l g ∧
    Tendsto (fun i ↦ log ((W i).gradientEntropyRate ν (S i)) / β i) l g := by
  refine hu.tendsto_log_growing_rates hl h₀ ha' ν
    (Λ := fun i ↦ (dualTorus (M i) (N i)).reverse) (Q := fun _ ↦ 1) (W := W)
    (d := fun _ ↦ 4) hb ?_ (.of_forall fun _ ↦ ⟨0, fun v ↦ reverse_path
      (dualTorus_connected v).some⟩) ?_ (hb.const_div_atTop _) hB ?_ hθ ?_ hs
  · simpa only [Fintype.card_prod, ZMod.card] using hn
  · refine .of_forall fun _ v ↦ ?_
    rw [Lattice.linkDegree, Lattice.reverse_src, Lattice.reverse_dst, add_comm]
    exact (dualTorus_linkDegree v).le
  · filter_upwards [hw] with i hi
    obtain ⟨w, h, hx⟩ := hi
    refine ⟨w, h, Weight.ext ?_⟩
    ext x
    simp only [hx, torusWeight, PhaseBounds.density, Lattice.phaseWeight,
      ContinuousMap.coe_mk, reverse_phase]
  · filter_upwards [hS] with i hi
    intro f hf
    apply hi
    intro k x
    apply hf
    funext v
    simp only [reverse_phase, GroupElement.holonomy_gaugeAct, mul_comm (k v),
      mul_inv_cancel_right]

/-- **Periodic U(1), with no reflection symmetry of the action.**
The two heights are the worst constrained pair minimum and the
one-site maximum. Only the number of plaquettes needs to diverge. -/
theorem SingleWell.tendsto_log_growing_torus_rates (h : SingleWell a)
    (ha : 0 ≤ a) (h₀ : a 1 = 0) (ha' : HasDerivAt (fun t ↦ a (Circle.exp t)) 0 0)
    {z : Circle} (hz : ∀ y, a y ≤ a z)
    (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    {M N : ι → ℕ} [∀ i, NeZero (M i)] [∀ i, NeZero (N i)]
    {W : ∀ i, Weight ((ZMod (M i) × ZMod (N i)) × Bool) Circle}
    {S : ∀ i, Set C((ZMod (M i) × ZMod (N i)) × Bool → Circle, ℝ)}
    (hb : Tendsto β l atTop) (hn : Tendsto (fun i ↦ M i * N i) l atTop)
    (hB : Tendsto (fun i ↦ log (b i) / β i) l (𝓝 0))
    (hw : ∀ᶠ i in l, ∃ w, PhaseBounds a w (β i) (b i) ∧
      ∀ x, (W i).val x = torusWeight w x)
    {θ : ℝ} (hθ : 0 ≤ θ) (hS : ∀ᶠ i in l, gaugeInvariant (M i) (N i) ⊆ S i)
    (hs : ∀ᶠ i in l, ∀ g ∈ S i, ∀ c, ContinuousMap.const _ c + g ∈ S i) :
    let j := 𝓝 (-pairHeight a)
    let g := 𝓝 (-a z)
    Tendsto (fun i ↦ log ((W i).gapL2 (fun _ ↦ ν)) / β i) l j ∧
    Tendsto (fun i ↦ log ((W i).entropyRate (fun _ ↦ ν) univ θ) / β i) l j ∧
    Tendsto (fun i ↦ log ((W i).gradientGap ν (S i)) / β i) l g ∧
    Tendsto (fun i ↦ log ((W i).gradientEntropyRate ν (S i)) / β i) l g := by
  obtain ⟨_, hu⟩ := windingTests_of_sublevels ha h₀ ha' (fun r _ ↦ h r) hz
  exact hu.tendsto_log_growing_torus_rates (Lattice.phaseBarriers_of_singleWell h ha hz)
    h₀ ha' ν hb hn hB hw hθ hS hs

/-- **Angular activation is exactly the oscillation.** For all
continuously differentiable periodic costs, their finite minima, or
more generally costs with upper tangents, move the winding test's cut
to any maximizer. The number, shape and depths of the other wells
need no hypotheses. Here the cost is normalized to have minimum zero
at the identity. -/
theorem UpperTangents.tendsto_log_angular (h : UpperTangents a)
    (ha : 0 ≤ a) (h₀ : a 1 = 0) {z : Circle} (hz : ∀ y, a y ≤ a z)
    (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    {V E : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    {Λ : ∀ i, LGT.Lattice (V i) (E i)} {Q : ∀ i, V i → Circle}
    {W : ∀ i, Weight (E i) Circle} {S : ∀ i, Set C(E i → Circle, ℝ)}
    (hb : Tendsto β l atTop) (hn : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (hp : ∀ᶠ i in l, ∃ r, ∀ v, Nonempty ((Λ i).Path v r))
    (hdeg : ∀ᶠ i in l, ∀ v, (Λ i).linkDegree univ v ≤ d i)
    (hd : Tendsto (fun i ↦ log ((d i : ℝ) + 1) / β i) l (𝓝 0))
    (hB : Tendsto (fun i ↦ log (b i) / β i) l (𝓝 0))
    (hw : ∀ᶠ i in l, ∃ w, ∃ h : PhaseBounds a w (β i) (b i),
      W i = h.density (Λ i) (Q i))
    (hS : ∀ᶠ i in l, fiberTests ((Λ i).phaseField (Q i)) ⊆ S i)
    (hs : ∀ᶠ i in l, ∀ g ∈ S i, ∀ c, ContinuousMap.const _ c + g ∈ S i) :
    Tendsto (fun i ↦ log ((W i).gradientGap ν (S i)) / β i) l (𝓝 (-a z)) ∧
    Tendsto (fun i ↦ log ((W i).gradientEntropyRate ν (S i)) / β i) l (𝓝 (-a z)) := by
  have hu : WindingTests a 0 (a z) := by
    by_cases hne : z = 1
    · have he : a z = a (-1) := le_antisymm (by rw [hne, h₀]; exact ha _) (hz _)
      rw [he]
      have hp : PairBarrier a 0 := fun p q _ ↦ add_nonneg (ha p) (ha q)
      exact hp.windingTests ha h₀ (h.deriv_zero ha h₀)
    exact windingTests_of_cut ha h₀ (h.deriv_zero ha h₀) z hne
  have hl := Lattice.phaseBarriers_of_upperTangents h ha h₀ hz
  have H (ε : ℝ) (he : 0 < ε) := hu.growing_bounds hl h₀ (h.deriv_zero ha h₀)
    ν hb hn hp hdeg hd hB hw (θ := 0) le_rfl hS hs he
  exact ⟨RateInterval.tendsto_log hb fun _ he ↦ (H _ he).mono fun _ h ↦ h.2.2.1,
    RateInterval.tendsto_log hb fun _ he ↦ (H _ he).mono fun _ h ↦ h.2.2.2⟩

private theorem centered_bounds {γ : ℝ} {u : Circle} (hm : ∀ y, a u ≤ a y)
    (f : C(Circle, ℝ)) (hb : 0 ≤ γ) :
    PhaseBounds (centered a u)
      (fun z ↦ exp (γ * (a u + ‖f - a‖ - f (u * z)))) γ (exp (γ * (2 * ‖f - a‖))) := by
  refine ⟨by fun_prop, fun z ↦ sub_nonneg.mpr (hm _), hb, one_le_exp_iff.mpr (by positivity), ?_⟩
  intro z
  have h : |f (u * z) - a (u * z)| ≤ ‖f - a‖ := by
    simpa using (f - a).norm_coe_le_norm (u * z)
  rw [← exp_add, exp_le_exp, exp_le_exp, ← mul_add]
  change γ * -(a (u * z) - a u) ≤ _ ∧ _ ≤ γ * (2 * ‖f - a‖ + -(a (u * z) - a u))
  constructor <;> apply mul_le_mul_of_nonneg_left _ hb <;> linarith only [abs_le.mp h]

/-- **Arbitrary minimum and normalization.** Only the limiting local
cost needs upper tangents. The actual periodic costs can be any
uniformly convergent family of continuous functions. Multiplying the
Gibbs weight by a scalar depending on the graph and coupling has no
effect. In particular the error in the local action need not be of
order inverse volume. -/
theorem UpperTangents.tendsto_log_oscillation (h : UpperTangents a)
    {u z : Circle} (hm : ∀ y, a u ≤ a y) (hz : ∀ y, a y ≤ a z)
    {f : ι → C(Circle, ℝ)} (hf : Tendsto f l (𝓝 a))
    (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    {V E : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    {Λ : ∀ i, LGT.Lattice (V i) (E i)} {Q : ∀ i, V i → Circle}
    {W : ∀ i, Weight (E i) Circle} {S : ∀ i, Set C(E i → Circle, ℝ)}
    (hb : Tendsto β l atTop) (hn : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (hp : ∀ᶠ i in l, ∃ r, ∀ v, Nonempty ((Λ i).Path v r))
    (hdeg : ∀ᶠ i in l, ∀ v, (Λ i).linkDegree univ v ≤ d i)
    (hd : Tendsto (fun i ↦ log ((d i : ℝ) + 1) / β i) l (𝓝 0))
    (hw : ∀ᶠ i in l, ∃ c, Law ((Λ i).phaseEnergy (Q i) (f i)) (β i) c (W i))
    (hS : ∀ᶠ i in l, fiberTests ((Λ i).phaseField (Q i)) ⊆ S i)
    (hs : ∀ᶠ i in l, ∀ g ∈ S i, ∀ c, ContinuousMap.const _ c + g ∈ S i) :
    Tendsto (fun i ↦ log ((W i).gradientGap ν (S i)) / β i) l (𝓝 (a u - a z)) ∧
    Tendsto (fun i ↦ log ((W i).gradientEntropyRate ν (S i)) / β i) l (𝓝 (a u - a z)) := by
  let Q' (i) (v : V i) := u⁻¹ * Q i v
  let B (i) := exp (β i * (2 * ‖f i - a‖))
  let c (i) := (Fintype.card (V i) : ℝ) * (a u + ‖f i - a‖)
  let U (i) := gibbs ((Λ i).phaseEnergy (Q i) (f i)) (β i) (c i)
  have hQ (i x v) : (Λ i).phaseField (Q' i) x v = u⁻¹ * (Λ i).phaseField (Q i) x v := by
    simp only [Lattice.phaseField, Q', mul_assoc]
  have hB : Tendsto (fun i ↦ log (B i) / β i) l (𝓝 0) := by
    have ht := (hf.sub (tendsto_const_nhds (x := a))).norm.const_mul 2
    rw [sub_self, norm_zero, mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi
    simp only [B, log_exp, mul_div_cancel_left₀ _ hi.ne']
  have hU : ∀ᶠ i in l, ∃ w, ∃ hw : PhaseBounds (centered a u) w (β i) (B i),
      U i = hw.density (Λ i) (Q' i) := by
    filter_upwards [hb.eventually (eventually_ge_atTop 0)] with i hi
    refine ⟨_, centered_bounds hm (f i) hi, Weight.ext ?_⟩
    ext x
    change exp (β i * (c i - ∑ v, f i ((Λ i).phaseField (Q i) x v))) =
      ∏ v, exp (β i * (a u + ‖f i - a‖ - f i (u * (Λ i).phaseField (Q' i) x v)))
    simp only [hQ, mul_inv_cancel_left, ← exp_sum, ← mul_sum, sum_sub_distrib,
      sum_const, card_univ, nsmul_eq_mul, c]
  have hS' : ∀ᶠ i in l, fiberTests ((Λ i).phaseField (Q' i)) ⊆ S i := by
    filter_upwards [hS] with i hi
    intro g hg
    refine hi (fun x y he ↦ hg x y ?_)
    funext v
    rw [hQ, hQ, he]
  have h₀ : centered a u 1 = 0 := by change a (u * 1) - a u = 0; simp
  have ha : 0 ≤ centered a u := fun _ ↦ sub_nonneg.mpr (hm _)
  have hz' : ∀ y, centered a u y ≤ centered a u (u⁻¹ * z) := by
    intro y
    change a (u * y) - a u ≤ a (u * (u⁻¹ * z)) - a u
    rw [mul_inv_cancel_left]
    exact sub_le_sub (hz _) le_rfl
  obtain ⟨hg, he⟩ := (h.recenter u).tendsto_log_angular ha h₀ hz' ν hb hn hp hdeg hd hB hU hS' hs
  have eq : -centered a u (u⁻¹ * z) = a u - a z := by
    change -(a (u * (u⁻¹ * z)) - a u) = _
    rw [mul_inv_cancel_left, neg_sub]
  rw [eq] at hg he
  have hEq : ∀ᶠ i in l, (U i).gradientGap ν (S i) = (W i).gradientGap ν (S i) ∧
      (U i).gradientEntropyRate ν (S i) = (W i).gradientEntropyRate ν (S i) := by
    filter_upwards [hw] with i hi
    obtain ⟨b, h⟩ := hi
    apply Weight.angular_rates_eq_of_scale ν (S i) (exp_pos (β i * (c i - b)))
    intro x
    rw [h, ← exp_add, ← mul_add, sub_add_sub_cancel]
    rfl
  exact ⟨hg.congr' (hEq.mono fun i hi ↦ by rw [hi.1]),
    he.congr' (hEq.mono fun i hi ↦ by rw [hi.2])⟩

/-- **Universal angular exponent for periodic U(1).** Consider any
sequence of continuous one-plaquette actions converging uniformly to a
cost with upper tangents, e.g. a continuously differentiable cost or a
finite minimum of such costs. Both logarithmic rates tend to minus its
oscillation. There is no assumption about its wells, its symmetry or
how quickly the number of plaquettes grows. The sum uses the chart
orientation of `torusPlaquetteSum`. -/
theorem UpperTangents.tendsto_log_torus_oscillation (h : UpperTangents a)
    {f : ι → C(Circle, ℝ)} (hf : Tendsto f l (𝓝 a))
    (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    {M N : ι → ℕ} [∀ i, NeZero (M i)] [∀ i, NeZero (N i)]
    {W : ∀ i, Weight ((ZMod (M i) × ZMod (N i)) × Bool) Circle}
    {S : ∀ i, Set C((ZMod (M i) × ZMod (N i)) × Bool → Circle, ℝ)}
    (hb : Tendsto β l atTop) (hn : Tendsto (fun i ↦ M i * N i) l atTop)
    (hw : ∀ᶠ i in l, ∃ c : ℝ, ∀ x,
      (W i).val x = exp (β i * (c - torusPlaquetteSum (f i) x)))
    (hS : ∀ᶠ i in l, gaugeInvariant (M i) (N i) ⊆ S i)
    (hs : ∀ᶠ i in l, ∀ g ∈ S i, ∀ c, ContinuousMap.const _ c + g ∈ S i) :
    let g := 𝓝 (sInf (Set.range a) - sSup (Set.range a))
    Tendsto (fun i ↦ log ((W i).gradientGap ν (S i)) / β i) l g ∧
    Tendsto (fun i ↦ log ((W i).gradientEntropyRate ν (S i)) / β i) l g := by
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty a.continuous.continuousOn
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty a.continuous.continuousOn
  have h₁ : IsLeast (Set.range a) (a u) :=
    ⟨Set.mem_range_self _, by rintro _ ⟨x, rfl⟩; exact hu (Set.mem_univ x)⟩
  have h₂ : IsGreatest (Set.range a) (a z) :=
    ⟨Set.mem_range_self _, by rintro _ ⟨x, rfl⟩; exact hz (Set.mem_univ x)⟩
  dsimp only
  rw [h₁.csInf_eq, h₂.csSup_eq]
  refine h.tendsto_log_oscillation (fun y ↦ hu (Set.mem_univ y)) (fun y ↦ hz (Set.mem_univ y))
    hf ν (Λ := fun i ↦ dualTorus (M i) (N i)) (Q := fun _ ↦ 1) (W := W) (d := fun _ ↦ 4)
    hb ?_ (.of_forall fun _ ↦ ⟨0, dualTorus_connected⟩)
    (.of_forall fun _ v ↦ (dualTorus_linkDegree v).le) (hb.const_div_atTop _) ?_
    (hS.mono fun _ hi ↦ (phaseTests_subset_gaugeInvariant 1).trans hi) hs
  · simpa only [Fintype.card_prod, ZMod.card] using hn
  filter_upwards [hw] with i hi
  obtain ⟨c, hc⟩ := hi
  refine ⟨c, fun x ↦ ?_⟩
  rw [hc]
  simp only [torusPlaquetteSum, Lattice.phaseEnergy, ContinuousMap.coe_mk, Lattice.phaseField,
    Pi.one_apply, one_mul, dualTorus_divergence]

namespace ConvexPhase

variable {f : ℝ → ℝ}

/-- **Joint thermodynamic and strong-concentration activation theorem.**
The graph, background and local weight may all vary. The only growth
conditions beyond divergence of coupling and vertex count are subexponential
maximum degree and subexponential distortion of each phase weight.
No ordering of the two limits is imposed.

At unit update rate per link the jump exponent is the cost of two shared
half-angles. For the unit angular derivative the exponent is the cost of
one antipode. Choose `θ = 0` for tensorization or `θ = 1` for modified
log-Sobolev. The angular tests may be restricted to phase observables. -/
theorem tendsto_log_growing_rates
    (hf : ConvexPhase f) (h₀ : f 0 = 0) (hf' : HasDerivAt f 0 0)
    (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    {V E : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    {Λ : ∀ i, LGT.Lattice (V i) (E i)} {Q : ∀ i, V i → Circle}
    {W : ∀ i, Weight (E i) Circle} {S : ∀ i, Set C(E i → Circle, ℝ)}
    (hb : Tendsto β l atTop) (hn : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (hp : ∀ᶠ i in l, ∃ r, ∀ v, Nonempty ((Λ i).Path v r))
    (hdeg : ∀ᶠ i in l, ∀ v, (Λ i).linkDegree univ v ≤ d i)
    (hd : Tendsto (fun i ↦ log ((d i : ℝ) + 1) / β i) l (𝓝 0))
    (hB : Tendsto (fun i ↦ log (b i) / β i) l (𝓝 0))
    (hw : ∀ᶠ i in l, ∃ w, ∃ h : PhaseBounds hf.action w (β i) (b i),
      W i = h.density (Λ i) (Q i))
    {θ : ℝ} (hθ : 0 ≤ θ) (hS : ∀ᶠ i in l, fiberTests ((Λ i).phaseField (Q i)) ⊆ S i)
    (hs : ∀ᶠ i in l, ∀ g ∈ S i, ∀ c, ContinuousMap.const _ c + g ∈ S i) :
    let j := 𝓝 (-(2 * f (π / 2)))
    let g := 𝓝 (-f π)
    Tendsto (fun i ↦ log ((W i).gapL2 (fun _ ↦ ν)) / β i) l j ∧
    Tendsto (fun i ↦ log ((W i).entropyRate (fun _ ↦ ν) univ θ) / β i) l j ∧
    Tendsto (fun i ↦ log ((W i).gradientGap ν (S i)) / β i) l g ∧
    Tendsto (fun i ↦ log ((W i).gradientEntropyRate ν (S i)) / β i) l g := by
  have hu := hf.pairBarrier.windingTests (hf.action_nonneg h₀)
    (hf.action_one.trans h₀) (hf.action_deriv hf')
  rw [hf.action_neg_one] at hu
  exact hu.tendsto_log_growing_rates (Lattice.phaseBarriers_convex hf h₀ hf')
    (hf.action_one.trans h₀) (hf.action_deriv hf') ν hb hn hp hdeg hd hB hw hθ hS hs

/-- **Periodic gauge fields with a growing number of plaquettes.**
The local weight may be asymmetric. Only its limiting action must
come from an even convex lift vanishing to first order at zero.
Either side may stay bounded, even at length one. -/
theorem tendsto_log_growing_torus_rates
    (hf : ConvexPhase f) (h₀ : f 0 = 0) (hf' : HasDerivAt f 0 0)
    (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    {M N : ι → ℕ} [∀ i, NeZero (M i)] [∀ i, NeZero (N i)]
    {W : ∀ i, Weight ((ZMod (M i) × ZMod (N i)) × Bool) Circle}
    {S : ∀ i, Set C((ZMod (M i) × ZMod (N i)) × Bool → Circle, ℝ)}
    (hb : Tendsto β l atTop) (hn : Tendsto (fun i ↦ M i * N i) l atTop)
    (hB : Tendsto (fun i ↦ log (b i) / β i) l (𝓝 0))
    (hw : ∀ᶠ i in l, ∃ w, PhaseBounds hf.action w (β i) (b i) ∧
      ∀ x, (W i).val x = torusWeight w x)
    {θ : ℝ} (hθ : 0 ≤ θ) (hS : ∀ᶠ i in l, gaugeInvariant (M i) (N i) ⊆ S i)
    (hs : ∀ᶠ i in l, ∀ g ∈ S i, ∀ c, ContinuousMap.const _ c + g ∈ S i) :
    let j := 𝓝 (-(2 * f (π / 2)))
    let g := 𝓝 (-f π)
    Tendsto (fun i ↦ log ((W i).gapL2 (fun _ ↦ ν)) / β i) l j ∧
    Tendsto (fun i ↦ log ((W i).entropyRate (fun _ ↦ ν) univ θ) / β i) l j ∧
    Tendsto (fun i ↦ log ((W i).gradientGap ν (S i)) / β i) l g ∧
    Tendsto (fun i ↦ log ((W i).gradientEntropyRate ν (S i)) / β i) l g := by
  have hu := hf.pairBarrier.windingTests (hf.action_nonneg h₀)
    (hf.action_one.trans h₀) (hf.action_deriv hf')
  rw [hf.action_neg_one] at hu
  exact hu.tendsto_log_growing_torus_rates (Lattice.phaseBarriers_convex hf h₀ hf')
    (hf.action_one.trans h₀) (hf.action_deriv hf') ν hb hn hB hw hθ hS hs

end ConvexPhase

end Joint

end LGT.AngleModel

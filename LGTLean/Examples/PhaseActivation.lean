/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleLangevin
import LGTLean.Gauge.PhaseRelaxation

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
      2 * W.gradientEntropyRate ν S ≤ R * exp (β * (ε - a (-1))) := by
  obtain ⟨k, g, q, L, hk, hL, ht, ⟨P⟩⟩ :=
    h.exists_cover ha h₀ hd (show 0 < ε / 3 by positivity)
  refine ⟨k, P.prefactor 1 L, P.prefactor_pos (by omega) le_rfl hL, ?_⟩
  intro V E _ _ _ _ Λ r p hn Q ν _ _ w β B hw S hS hs
  have hu := P.rates_upper Q ν p hw ht hL.le hk hn (hS (Λ.phaseTest_mem Q g)) hs
  rw [show 2 * (ε / 3) - (J - ε / 3) = ε - J by ring,
    show 2 * (ε / 3) - (a (-1) - ε / 3) = ε - a (-1) by ring] at hu
  have hr : P.prefactor B L = P.prefactor 1 L * B ^ (2 * k) := by
    unfold PhaseCover.prefactor
    rw [one_pow, mul_comm 2 k, pow_mul]
    ring
  rwa [hr] at hu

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

private def closeRate (γ D ε Δ : ℝ) : Prop :=
  exp (γ * (-D - ε)) ≤ Δ ∧ Δ ≤ exp (γ * (ε - D))

private theorem log_limit {Δ : ι → ℝ} {D : ℝ} (hb : Tendsto β l atTop)
    (h : ∀ ε > 0, ∀ᶠ i in l, closeRate (β i) D ε (Δ i)) :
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

private theorem closeRate.of_bounds {γ D ε K R Δ : ℝ} (hK : 0 < K)
    (hk : K ≤ exp (γ * (ε / 2))) (hr : R ≤ exp (γ * (ε / 2)))
    (hl : (K * exp (γ * (D + ε / 2)))⁻¹ ≤ Δ)
    (hu : Δ ≤ R * exp (γ * (ε / 2 - D))) : closeRate γ D ε Δ := by
  constructor
  · apply le_trans _ hl
    rw [show γ * (-D - ε) = -(γ * (ε / 2) + γ * (D + ε / 2)) by ring, exp_neg, exp_add]
    exact (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hk (exp_pos _).le))
  · apply hu.trans
    rw [show γ * (ε - D) = γ * (ε / 2) + γ * (ε / 2 - D) by ring, exp_add]
    exact mul_le_mul_of_nonneg_right hr (exp_pos _).le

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
  have H (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in l,
      closeRate (β i) (2 * f (π / 2)) ε ((W i).gapL2 (fun _ ↦ ν)) ∧
      closeRate (β i) (2 * f (π / 2)) ε ((W i).entropyRate (fun _ ↦ ν) univ θ) ∧
      closeRate (β i) (f π) ε ((W i).gradientGap ν (S i)) ∧
      closeRate (β i) (f π) ε ((W i).gradientEntropyRate ν (S i)) := by
    obtain ⟨k, hk, C, hC, hl⟩ := Lattice.uniform_phase_relaxation ν hf h₀ hf' (half_pos he)
    obtain ⟨m, A, hA, hu⟩ := hf.pairBarrier.uniform_upper_scaled (hf.action_nonneg h₀)
      (hf.action_one.trans h₀) (hf.action_deriv hf') (half_pos he)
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
    rw [hf.action_neg_one] at hu'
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
    exact ⟨closeRate.of_bounds (by positivity) (hLo h₁) hR.1 h₁l h₁u,
      closeRate.of_bounds (by positivity) (hLo h₁) hR.2 (h₂l _ hθ) H₂,
      closeRate.of_bounds (by positivity) (hLo h₁) hR.1 h₃l h₃u,
      closeRate.of_bounds (by positivity) (hLo h₁) hR.1 h₄l
        (le_trans (le_mul_of_one_le_left (lt_of_lt_of_le (by positivity) h₄l).le one_le_two) h₄u)⟩
  exact ⟨log_limit hb fun _ he ↦ (H _ he).mono fun _ h ↦ h.1,
    log_limit hb fun _ he ↦ (H _ he).mono fun _ h ↦ h.2.1,
    log_limit hb fun _ he ↦ (H _ he).mono fun _ h ↦ h.2.2.1,
    log_limit hb fun _ he ↦ (H _ he).mono fun _ h ↦ h.2.2.2⟩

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
  refine hf.tendsto_log_growing_rates h₀ hf' ν
    (Λ := fun i ↦ dualTorus (M i) (N i)) (Q := fun _ ↦ 1) (W := W) (d := fun _ ↦ 4)
    hb ?_ (.of_forall fun _ ↦ ⟨0, dualTorus_connected⟩)
    (.of_forall fun _ v ↦ (dualTorus_linkDegree v).le) (hb.const_div_atTop _) hB ?_ hθ
    (hS.mono fun _ hi ↦ (phaseTests_subset_gaugeInvariant 1).trans hi) hs
  · simpa only [Fintype.card_prod, ZMod.card] using hn
  filter_upwards [hw] with i hi
  obtain ⟨w, h, hx⟩ := hi
  have hi : PhaseBounds hf.action (fun z ↦ w z⁻¹) (β i) (b i) := by
    refine ⟨h.continuous.comp continuous_inv, h.nonneg, h.coupling, h.one_le, fun z ↦ ?_⟩
    have hz : hf.action z⁻¹ = hf.action z := by
      change phaseCost f z⁻¹ = phaseCost f z
      simp [phaseCost]
    simpa only [hz] using h.bounds z⁻¹
  refine ⟨_, hi, Weight.ext ?_⟩
  ext x
  rw [hx]
  simp only [torusWeight, PhaseBounds.density, Lattice.phaseWeight, ContinuousMap.coe_mk,
    Lattice.phaseField, Pi.one_apply, one_mul, dualTorus_divergence, inv_inv]

end Joint

end ConvexPhase

end LGT.AngleModel

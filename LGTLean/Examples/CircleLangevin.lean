/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleCosine
import LGTLean.Realization.GroupElementGauge

/-!
# Low-temperature relaxation of the two-dimensional U(1) angular-gradient form

The Wilson law conditional on one link is a first harmonic in the exponent.
The one-site comparison from `Net/AngularGradient` therefore preserves the
exponential scale of the heat-bath lower bound. For the other direction,
differentiate the regularized charge. Only links touching a plaquette in
the cutoff region contribute. Combining approximate tensorization with
the uniform von Mises inequality gives the same activation exponent
for the logarithmic Sobolev rate.

The normalization is the Dirichlet form with one squared angular derivative
per link, without a factor of `1/β`. All statements concern this variational
problem on functions with continuous angular partial derivatives.
-/

noncomputable section

open Finset MeasureTheory Real Topology Filter

namespace LGT.CircleHeatBath

open HeatBath AngleModel

variable {β b : ℝ} {M N : ℕ} [NeZero M] [NeZero N]

/-- The local field is a linear combination of two staples. Its amplitude
may vanish, which gives a uniform conditional distribution. -/
theorem exists_harmonic (hβ : 0 ≤ β) (_hM : 2 ≤ M) (_hN : 2 ≤ N)
    (e : (ZMod M × ZMod N) × Bool) (x : (ZMod M × ZMod N) × Bool → Circle) :
    ∃ (c : ℝ) (a : ℂ), ∀ y : Circle, ((wilson hβ).torus M N).val (Function.update x e y) =
      Real.exp (c + (a * y).re) := by
  have hh : Landscape.FirstHarmonic (dualTorus M N).circleAction :=
    (dualTorus M N).circleAction_harmonic
  exact hh.conditional (law_dualTorus hβ) e x

/-- The one-link law has a mode, including at zero amplitude. -/
theorem exists_mode (hβ : 0 ≤ β) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (e : (ZMod M × ZMod N) × Bool) (x : (ZMod M × ZMod N) × Bool → Circle) :
    ∃ z, UnimodalAt (fun t ↦ ((wilson hβ).torus M N).val (Function.update x e t)) z := by
  obtain ⟨c, a, ha⟩ := exists_harmonic hβ hM hN e x
  refine ⟨_, unimodal_of_harmonic a ?_⟩
  intro t s hs
  rw [ha, ha, Real.exp_le_exp]
  exact add_le_add le_rfl hs

variable (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- Volume-independent Poincaré inequality in the gradient normalization. -/
theorem gradient_poincare (hβ : 0 ≤ β) (hM : 2 ≤ M) (hN : 2 ≤ N)
    {f : C((ZMod M × ZMod N) × Bool → Circle, ℝ)}
    {D : (ZMod M × ZMod N) × Bool → C((ZMod M × ZMod N) × Bool → Circle, ℝ)}
    (h : HasAngularGradient f D) :
    ((wilson hβ).torus M N).energy (fun _ ↦ ν) univ f ≤
      (2 * π ^ 2 * 10 ^ 8 * (β + 1) * Real.exp (2 * β)) *
        ∑ e, ((wilson hβ).torus M N).sq (fun _ ↦ ν) (D e) := by
  have hh : Landscape.FirstHarmonic (dualTorus M N).circleAction :=
    (dualTorus M N).circleAction_harmonic
  simpa only [mul_assoc] using hh.poincare ν (law_dualTorus hβ)
    (by positivity) (poincare ν hβ hM hN) h

/-- A log-Sobolev inequality with no volume loss at any aspect ratio. -/
theorem gradient_logSobolev (hβ : 0 ≤ β) (hM : 2 ≤ M) (hN : 2 ≤ N)
    {f : C((ZMod M × ZMod N) × Bool → Circle, ℝ)}
    {D : (ZMod M × ZMod N) × Bool → C((ZMod M × ZMod N) × Bool → Circle, ℝ)}
    (h : HasAngularGradient f D) :
    ((wilson hβ).torus M N).entropyOf (fun _ ↦ ν) univ (f ^ 2) ≤
      (2515200000000000 * (β + 1) ^ 2 * Real.exp (2 * β)) *
        ∑ e, ((wilson hβ).torus M N).sq (fun _ ↦ ν) (D e) := by
  have hh : Landscape.FirstHarmonic (dualTorus M N).circleAction :=
    (dualTorus M N).circleAction_harmonic
  refine (hh.logSobolev ν (law_dualTorus hβ) (by positivity) (tensorizes ν hβ hM hN) h).trans_eq ?_
  ring

/-- The trial observable is invariant under the full vertex gauge group. -/
theorem totalCharge_gauge (hb : b < 2) (k : ZMod M × ZMod N → Circle)
    (x : (ZMod M × ZMod N) × Bool → Circle) :
    totalCharge M N hb (GroupElement.gaugeAct (Λ := rectangularTorus M N) k x) =
      totalCharge M N hb x := by
  change torusPlaquetteSum (charge b) _ = torusPlaquetteSum (charge b) x
  apply sum_congr rfl
  intro v _
  rw [GroupElement.holonomy_gaugeAct, mul_comm (k v), mul_inv_cancel_right]

/-- A single numerical constant works for every coupling and lattice.
Each edge pays a factor of order `(1 + β) exp(-2β)` in the normalized law. -/
theorem exists_charge_gradient :
    ∃ A : ℝ, 0 < A ∧ ∀ {β : ℝ} (hβ : 0 ≤ β) {M N : ℕ} [NeZero M] [NeZero N],
      2 ≤ M → 2 ≤ N →
      ∃ D, HasAngularGradient (totalCharge M N (cutoff_lt hβ)) D ∧
        ∀ e, ((wilson hβ).torus M N).sq (fun _ ↦ ν) (D e) ≤
          (A * (β + 1) * Real.exp (-(2 * β))) *
            ((wilson hβ).torus M N).mass (fun _ ↦ ν) 1 := by
  obtain ⟨K, hK, hk⟩ := exists_slope_cost
  refine ⟨4 * K, by positivity, ?_⟩
  intro β hβ M N _ _ _ _
  let Λ := dualTorus M N
  rw [← Lattice.circleCharge_dualTorus, ← Lattice.circleWeight_dualTorus M N hβ]
  refine ⟨_, Λ.hasAngularGradient_circleCharge (cutoff_lt hβ), fun e ↦ ?_⟩
  simpa only [mul_assoc] using Λ.chargeGradient_le ν
    (by positivity) hβ (cutoff_lt hβ) (hk hβ) e

/-- The trial observable has strictly positive variance even on a two by two
torus. Compare the flat configuration with a single uniformly spread turn. -/
theorem charge_energy_pos (hβ : 0 ≤ β) (hb : 1 ≤ b) (hb' : b < 2)
    (hM : 2 ≤ M) (hN : 2 ≤ N) :
    0 < ((wilson hβ).torus M N).energy (fun _ ↦ ν) univ (totalCharge M N hb') := by
  let v : ZMod M × ZMod N := 0
  let C := (wilson hβ).chart v
  let θ : ℝ := 2 * π / ↑(M * N)
  have hk : 4 ≤ M * N := Nat.mul_le_mul hM hN
  have hk' : (4 : ℝ) ≤ ↑(M * N) := by exact_mod_cast hk
  have hθ : 0 < θ := by unfold θ; positivity
  have hu : θ ≤ π / 2 := by
    unfold θ
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hz : Circle.exp θ ^ (M * N) = 1 :=
    (root_pow (by omega) (2 * π)).trans Circle.exp_two_pi
  obtain ⟨y, _, hy⟩ := C.exists_uniform_twist (Nat.zero_add M).le (Nat.zero_add N).le hz
  simp only [Nat.zero_add, Nat.Ico_zero_eq_range] at hy
  have ha : action (Circle.exp θ) ≤ b := by
    rw [action_exp]
    exact (sub_le_self _ (cos_nonneg_of_mem_Icc ⟨by linarith, hu⟩)).trans hb
  have hf (p) (hp : p ∈ range M ×ˢ range N) :
      charge b (planarHolonomy C.h C.v y p.1 p.2) = θ := by
    rw [hy p hp, charge_eq hb' _ ha, Circle.arg_exp (by linarith) (by linarith)]
  apply Weight.energy_pos_of_ne (x := y) (y := 1) _ _ (by simp)
  rw [charge_eq_total hβ hb' v]
  change C.total (charge b) y ≠ C.total (charge b) 1
  have h₀ : charge b 1 = 0 := by simp [charge]
  unfold PlanarChart.total
  rw [sum_congr rfl hf]
  simp only [sum_const, card_product, card_range, nsmul_eq_mul, planarHolonomy, Pi.one_apply,
    inv_one, one_mul, h₀, mul_zero]
  positivity

/-- Gauge-invariant continuous real test functions. -/
def gaugeInvariant (M N : ℕ) [NeZero M] [NeZero N] :
    Set C((ZMod M × ZMod N) × Bool → Circle, ℝ) :=
  {f | ∀ k x, f (GroupElement.gaugeAct (Λ := rectangularTorus M N) k x) = f x}

theorem totalCharge_mem (hb : b < 2) : totalCharge M N hb ∈ gaugeInvariant M N :=
  totalCharge_gauge hb

variable {S : Set C((ZMod M × ZMod N) × Bool → Circle, ℝ)}

/-- The gradient gap is the largest admissible Poincaré rate, both on all
tests and on the gauge-invariant sector. The bound holds for every test
class containing the regularized charge. -/
theorem gradient_gap_lower (hβ : 0 ≤ β) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hS : totalCharge M N (cutoff_lt hβ) ∈ S) :
    IsGreatest (((wilson hβ).torus M N).gradientRates ν S)
      (((wilson hβ).torus M N).gradientGap ν S) ∧
    Real.exp (-(2 * β)) / (2 * π ^ 2 * 10 ^ 8 * (β + 1)) ≤
      ((wilson hβ).torus M N).gradientGap ν S := by
  let W := (wilson hβ).torus M N
  obtain ⟨_, _, hc⟩ := exists_charge_gradient ν
  obtain ⟨D, hd, _⟩ := hc hβ hM hN
  have hg := W.gradientGap_spec ν hS hd
    (charge_energy_pos ν hβ (one_le_cutoff hβ) (cutoff_lt hβ) hM hN)
  refine ⟨hg, hg.2 ?_⟩
  intro f _ J hj
  rw [Real.exp_neg, inv_div_left, inv_mul_le_iff₀ (by positivity)]
  exact gradient_poincare ν hβ hM hN hj

/-- **Upper bound with the same Arrhenius exponent.** The numerical prefactor
is independent of both the volume and the test class. -/
theorem gradient_gap_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ {β : ℝ} (hβ : 0 ≤ β) {M N : ℕ} [NeZero M] [NeZero N]
      {S : Set C((ZMod M × ZMod N) × Bool → Circle, ℝ)},
      52 ≤ β → 2 ≤ M → 2 ≤ N → 12 ≤ M * N →
      totalCharge M N (cutoff_lt hβ) ∈ S →
        ((wilson hβ).torus M N).gradientGap ν S ≤
          C * (β + 1) ^ 2 * Real.exp (max 1 (2 * π ^ 2 * β / ↑(M * N)) - 2 * β) := by
  obtain ⟨A, hA, hc⟩ := Lattice.circleGradient_upper ν
  refine ⟨A * 2, by positivity, ?_⟩
  intro β hβ M N _ _ S h _ _ hV hS
  rw [← Lattice.circleCharge_dualTorus] at hS
  have hv : 12 ≤ Fintype.card (ZMod M × ZMod N) := by
    rwa [Fintype.card_prod, ZMod.card, ZMod.card]
  have hh := hc (fun v ↦ (dualTorus_connected v).some) hβ h hv hS
  have hp : (↑(M * N) : ℝ) ≠ 0 := by positivity
  rw [Lattice.circleWeight_dualTorus M N hβ, Fintype.card_prod, Fintype.card_prod,
    ZMod.card, ZMod.card, Fintype.card_bool, Nat.cast_mul _ 2, Nat.cast_ofNat,
    mul_div_cancel_left₀ _ hp] at hh
  exact hh

/-- **Arrhenius law for the U(1) angular-gradient form.** The test class
can vary with the lattice and coupling. In particular it may consist of all
gauge-invariant observables, or of all continuous functions with continuous
angular derivatives. No relation between the two diverging scales is imposed. -/
theorem tendsto_log_gradient_gap {ι : Type*} {l : Filter ι} {M N : ι → ℕ}
    [∀ i, NeZero (M i)] [∀ i, NeZero (N i)] {β : ι → ℝ} (hβ : ∀ i, 0 ≤ β i)
    (hb : Tendsto β l atTop) (hM : ∀ᶠ i in l, 2 ≤ M i) (hN : ∀ᶠ i in l, 2 ≤ N i)
    (hV : Tendsto (fun i ↦ M i * N i) l atTop)
    {S : ∀ i, Set C((ZMod (M i) × ZMod (N i)) × Bool → Circle, ℝ)}
    (hS : ∀ᶠ i in l, totalCharge (M i) (N i) (cutoff_lt (hβ i)) ∈ S i) :
    Tendsto (fun i ↦ Real.log (((wilson (hβ i)).torus (M i) (N i)).gradientGap ν (S i)) /
      β i) l (𝓝 (-2)) := by
  obtain ⟨C, hC, hu⟩ := gradient_gap_upper ν
  refine tendsto_log_of_bounds hV hb (c := 2 * π ^ 2 * 10 ^ 8) (by positivity) hC 1 2 ?_
  filter_upwards [hM, hN, hV.eventually (eventually_ge_atTop 12),
    hb.eventually (eventually_ge_atTop 52), hS] with i hi hj hv ht hs
  rw [pow_one]
  exact ⟨(gradient_gap_lower ν (hβ i) hi hj hs).2, hu (hβ i) ht hi hj hv hs⟩

/-- The sector of gauge-invariant functions is closed under addition of constants. -/
theorem gaugeInvariant_add_const (f : C((ZMod M × ZMod N) × Bool → Circle, ℝ))
    (hf : f ∈ gaugeInvariant M N) (c : ℝ) :
    ContinuousMap.const _ c + f ∈ gaugeInvariant M N :=
  fun k x ↦ congrArg (c + ·) (hf k x)

/-- The optimal log-Sobolev rate is positive at every coupling and at most
half the angular Poincaré gap, including for the gauge-invariant sector. -/
theorem gradient_entropy_bounds (hβ : 0 ≤ β) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hS : totalCharge M N (cutoff_lt hβ) ∈ S)
    (hs : ∀ f ∈ S, ∀ c, ContinuousMap.const _ c + f ∈ S) :
    let W := (wilson hβ).torus M N
    IsGreatest (W.gradientEntropyRates ν S) (W.gradientEntropyRate ν S) ∧
      Real.exp (-(2 * β)) / (2515200000000000 * (β + 1) ^ 2) ≤ W.gradientEntropyRate ν S ∧
      2 * W.gradientEntropyRate ν S ≤ W.gradientGap ν S := by
  obtain ⟨hg, hu⟩ := Weight.gradientEntropyRate_spec hs (gradient_gap_lower ν hβ hM hN hS).1
  refine ⟨hg, hg.2 ?_, hu⟩
  intro f _ D hd
  rw [Real.exp_neg, inv_div_left, inv_mul_le_iff₀ (by positivity)]
  exact gradient_logSobolev ν hβ hM hN hd

/-- **Arrhenius law for the U(1) log-Sobolev rate.** The normalization is
`ρ Ent(f²) ≤ ∑ E[(∂ᵢ f)²]`. The two scales can grow independently and
the test class may consist of all gauge-invariant observables. -/
theorem tendsto_log_gradient_entropy {ι : Type*} {l : Filter ι} {M N : ι → ℕ}
    [∀ i, NeZero (M i)] [∀ i, NeZero (N i)] {β : ι → ℝ} (hβ : ∀ i, 0 ≤ β i)
    (hb : Tendsto β l atTop) (hM : ∀ᶠ i in l, 2 ≤ M i) (hN : ∀ᶠ i in l, 2 ≤ N i)
    (hV : Tendsto (fun i ↦ M i * N i) l atTop)
    {S : ∀ i, Set C((ZMod (M i) × ZMod (N i)) × Bool → Circle, ℝ)}
    (hS : ∀ᶠ i in l, totalCharge (M i) (N i) (cutoff_lt (hβ i)) ∈ S i)
    (hs : ∀ᶠ i in l, ∀ f ∈ S i, ∀ c, ContinuousMap.const _ c + f ∈ S i) :
    Tendsto (fun i ↦ Real.log (((wilson (hβ i)).torus (M i) (N i)).gradientEntropyRate
      ν (S i)) / β i) l (𝓝 (-2)) := by
  obtain ⟨C, hC, hu⟩ := gradient_gap_upper ν
  refine tendsto_log_of_bounds hV hb (c := 2515200000000000) (C := C / 2)
    (by norm_num) (by positivity) 2 2 ?_
  filter_upwards [hM, hN, hV.eventually (eventually_ge_atTop 12),
    hb.eventually (eventually_ge_atTop 52), hS, hs] with i hi hj hv ht hq hc
  obtain ⟨_, hl, h'⟩ := gradient_entropy_bounds ν (hβ i) hi hj hq hc
  exact ⟨hl, by linarith only [h', hu (hβ i) ht hi hj hv hq]⟩

end LGT.CircleHeatBath

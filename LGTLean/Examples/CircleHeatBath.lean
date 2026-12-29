/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.TorusHeatBathMixing
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Circle

/-!
# Arrhenius slowing of the periodic two-dimensional U(1) heat bath

For the Wilson weight `exp(β Re z)`, the least positive spectral point of
the heat-bath operator has logarithm `(-2 + o(1)) β` as the height and
inverse temperature tend to infinity at arbitrary relative rates. The result
is uniform in the width, which need only be at least two. Updates run at rate
one per link.

A regularized principal argument agrees with the angle below a chosen cost `b < 2`.
If a pair costs less than `b`, the sum of its principal arguments is the principal
argument of the product. On a long strip there are two fillings, differing by a
full turn, of cost `O(1/k)` for every choice of boundary. The proof applies the
local comparison of `PlaquetteBarrier.poincare_ge` and the strip estimate
`PlaquetteBounds.poincare_torus_of_fillings`. It requires no decomposition
of the Gibbs distribution into topological sectors.
-/

noncomputable section

open Finset MeasureTheory Real Topology Filter

namespace LGT.CircleHeatBath

open HeatBath

/-- Wilson plaquette action shifted to have minimum zero. -/
def action (z : Circle) : ℝ := 1 - (z : ℂ).re

theorem continuous_action : Continuous action := by unfold action; fun_prop

theorem re_bounds (z : Circle) : |(z : ℂ).re| ≤ 1 := by
  simpa using Complex.abs_re_le_norm (z : ℂ)

theorem action_nonneg (z : Circle) : 0 ≤ action z :=
  sub_nonneg.mpr (abs_le.mp (re_bounds z)).2

private theorem cos_arg (z : Circle) : cos (z : ℂ).arg = (z : ℂ).re := by
  simp [Complex.cos_arg (Circle.coe_ne_zero z)]

/-- A pair of action less than two cannot wrap its summed angle across the cut. -/
theorem arg_mul_of_action_lt {p q : Circle} (h : action p + action q < 2) :
    ((p * q : Circle) : ℂ).arg = (p : ℂ).arg + (q : ℂ).arg := by
  have hsum : |(p : ℂ).arg| + |(q : ℂ).arg| < π := by
    by_contra! he
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr (Complex.abs_arg_le_pi q))
      (Complex.abs_arg_le_pi p) (by linarith only [he])
    rw [Real.cos_pi_sub, Real.cos_abs, Real.cos_abs, cos_arg, cos_arg] at hc
    unfold action at h
    linarith
  have ha := abs_lt.mp ((abs_add_le _ _).trans_lt hsum)
  rw [Circle.coe_mul]
  exact Complex.arg_mul (Circle.coe_ne_zero _) (Circle.coe_ne_zero _) ⟨ha.1, ha.2.le⟩

/-- Cut off the principal argument near the negative real axis. The interval
of plaquette actions between `b` and `2` contains the whole transition. -/
def charge (b : ℝ) (z : Circle) : ℝ :=
  Real.smoothTransition (2 * (2 - action z) / (2 - b) - 1) * (z : ℂ).arg

theorem charge_eq {b : ℝ} (hb : b < 2) (z : Circle) (hz : action z ≤ b) :
    charge b z = (z : ℂ).arg := by
  rw [charge, Real.smoothTransition.one_of_one_le, one_mul]
  rw [le_sub_iff_add_le, le_div_iff₀ (sub_pos.mpr hb)]
  linarith

theorem charge_bound (b : ℝ) (z : Circle) : |charge b z| ≤ π := by
  rw [charge, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans
    (Complex.abs_arg_le_pi _)

theorem slitPlane_of_action_lt {z : Circle} (hz : action z < 2) :
    (z : ℂ) ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff_arg.mpr ⟨fun he ↦ ?_, Circle.coe_ne_zero _⟩
  have h := cos_arg z
  rw [he, Real.cos_pi] at h
  unfold action at hz
  linarith

theorem continuous_charge {b : ℝ} (hb : b < 2) : Continuous (charge b) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : action z < 2
  · refine (Real.smoothTransition.continuous.comp (show Continuous fun w : Circle ↦
      2 * (2 - action w) / (2 - b) - 1 by unfold action; fun_prop)).continuousAt.mul ?_
    exact (Complex.continuousAt_arg (slitPlane_of_action_lt hz)).comp
      (f := fun w : Circle ↦ (w : ℂ)) (by fun_prop)
  · have h : ∀ᶠ y in 𝓝 z, (2 + b) / 2 < action y :=
      continuous_action.continuousAt.eventually (lt_mem_nhds (by linarith))
    refine continuousAt_const.congr (f := fun _ ↦ (0 : ℝ)) ?_
    filter_upwards [h] with y hy
    rw [charge, Real.smoothTransition.zero_of_nonpos, zero_mul]
    rw [sub_nonpos, div_le_iff₀ (sub_pos.mpr hb)]
    linarith

/-- A bounded continuous observable agrees with the principal argument
on any closed action sublevel below two. -/
theorem exists_charge {b : ℝ} (hb : b < 2) :
    ∃ u : C(Circle, ℝ), ∀ z, action z ≤ b → u z = (z : ℂ).arg :=
  ⟨⟨_, continuous_charge hb⟩, charge_eq hb⟩

theorem pair_charge {b : ℝ} (hb : b < 2) {u : Circle → ℝ}
    (hu : ∀ z, action z ≤ b → u z = (z : ℂ).arg) (p q : Circle)
    (h : action p + action q < b) :
    u p + u q = ((p * q : Circle) : ℂ).arg := by
  rw [hu p (by linarith [action_nonneg q]), hu q (by linarith [action_nonneg p]),
    arg_mul_of_action_lt (h.trans hb)]

theorem action_exp (x : ℝ) : action (Circle.exp x) = 1 - cos x := by
  rw [action, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem action_exp_le (x : ℝ) : action (Circle.exp x) ≤ x ^ 2 / 2 := by
  rw [action_exp]
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

theorem root_pow {k : ℕ} (hk : 0 < k) (θ : ℝ) :
    Circle.exp (θ / k) ^ k = Circle.exp θ := by
  rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]

/-- Uniformly distributing an angle minimizes its quadratic action bound. -/
theorem cost_of_root {k : ℕ} (hk : 0 < k) (θ : ℝ) :
    (k : ℝ) * action (Circle.exp (θ / k)) ≤ θ ^ 2 / (2 * k) := calc
  _ ≤ (k : ℝ) * ((θ / k) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (action_exp_le _) (by positivity)
  _ = _ := by field_simp

theorem norm_sub_one_sq (z : Circle) : ‖(z : ℂ) - 1‖ ^ 2 = 2 * action z := by
  have h := Complex.sq_norm (z : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply] at h
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
    Complex.sub_im, Complex.one_im, sub_zero, action]
  linarith

theorem action_mul_le (x y : Circle) : action (x * y) ≤ 2 * (action x + action y) := by
  have h : ‖((x * y : Circle) : ℂ) - 1‖ ≤ ‖(y : ℂ) - 1‖ + ‖(x : ℂ) - 1‖ := by
    rw [Circle.coe_mul, show (x : ℂ) * y - 1 = x * ((y : ℂ) - 1) + (x - 1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, Circle.norm_coe, one_mul]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,
    sq_nonneg (‖(y : ℂ) - 1‖ - ‖(x : ℂ) - 1‖),
    norm_sub_one_sq (x * y), norm_sub_one_sq x, norm_sub_one_sq y]

private theorem alt_angle (g : Circle) :
    ∃ θ : ℝ, Circle.exp θ = g ∧ |θ| ≤ 2 * π ∧ |(g : ℂ).arg - θ| = 2 * π := by
  have ha := Complex.arg_mem_Ioc (g : ℂ)
  rcases le_total (g : ℂ).arg 0 with h | h
  · refine ⟨(g : ℂ).arg + 2 * π, by simp [Circle.exp_add, Circle.exp_two_pi], ?_, ?_⟩
    · rw [abs_le]
      constructor <;> linarith [Real.pi_pos, ha.1]
    · rw [show (g : ℂ).arg - ((g : ℂ).arg + 2 * π) = -(2 * π) by ring,
        abs_neg, abs_of_pos Real.two_pi_pos]
  · refine ⟨(g : ℂ).arg - 2 * π, ?_, ?_, ?_⟩
    · rw [← mul_one (Circle.exp _), ← Circle.exp_two_pi, ← Circle.exp_add, sub_add_cancel,
        Circle.exp_arg]
    · rw [abs_le]
      constructor <;> linarith [Real.pi_pos, ha.2]
    · rw [sub_sub_cancel, abs_of_pos Real.two_pi_pos]

private theorem filling {b : ℝ} (hb : 1 ≤ b) {u : Circle → ℝ}
    (hu : ∀ z, action z ≤ b → u z = (z : ℂ).arg) {k : ℕ} (hk : 4 ≤ k) {θ : ℝ}
    (hθ : |θ| ≤ 2 * π) :
    ∃ l : List Circle, l.length = k ∧ l.prod = Circle.exp θ ∧
      (l.map action).sum ≤ θ ^ 2 / (2 * k) ∧ (l.map u).sum = θ := by
  let v := θ / k
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k : ℝ) := by linarith
  have hv : |v| ≤ π / 2 := by
    unfold v
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact hθ.trans (by nlinarith [Real.pi_pos])
  have hkv : (k : ℝ) * v = θ := mul_div_cancel₀ _ hp.ne'
  have h₁ : action (Circle.exp v) ≤ b := by
    rw [action_exp]
    exact (sub_le_self _ (Real.cos_nonneg_of_mem_Icc (abs_le.mp hv))).trans hb
  refine ⟨List.replicate k (Circle.exp v), List.length_replicate, ?_, ?_, ?_⟩
  · rw [List.prod_replicate, root_pow (by omega)]
  · rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    exact cost_of_root (by omega) θ
  · rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul, hu _ h₁,
      Circle.arg_exp (by linarith [(abs_le.mp hv).1, Real.pi_pos])
        (by linarith [(abs_le.mp hv).2, Real.pi_pos]), hkv]

/-- On strips of length `k`, two fillings have charges differing by `2π` and
actions at most `π²/(2k)` and `2π²/k`, respectively. -/
theorem exists_barrier {k : ℕ} (hk : 4 ≤ k) {b : ℝ} (hb : 1 ≤ b) (hb' : b < 2) :
    ∃ u : Circle → ℝ, PlaquetteBarrier action u k b (π ^ 2 / (2 * k))
      ((2 * π) ^ 2 / (2 * k)) π := by
  obtain ⟨u, hu⟩ := exists_charge hb'
  have hcent (f : Circle → ℝ) (g h : Circle) : f (h * g * h⁻¹) = f g := by
    rw [mul_comm h, mul_inv_cancel_right]
  refine ⟨u, by omega, div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos])
    (by positivity), Real.pi_pos, continuous_action, u.continuous, hcent _, hcent _,
    action_nonneg, ?_, ?_⟩
  · intro p q r z h h₁ h₂
    rw [pair_charge hb' hu p q h₁, pair_charge hb' hu r z h₂, h]
  · intro g
    obtain ⟨θ, he, hθ, hdiff⟩ := alt_angle g
    have hπ := Complex.abs_arg_le_pi (g : ℂ)
    obtain ⟨l, hl, hp, hc, hf⟩ := filling hb hu hk (hπ.trans (by linarith [Real.pi_pos]))
    obtain ⟨r, hr, hq, hd, hu'⟩ := filling hb hu hk hθ
    refine ⟨l, r, hl, hr, hp.trans (Circle.exp_arg g), hq.trans he, hc.trans ?_,
      hd.trans ?_, by rw [hf, hu', hdiff]⟩
    · apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hπ 2
    · apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hθ 2

variable {β η : ℝ} {M N : ℕ} [NeZero M] [NeZero N]

/-- Bounds for the U(1) Wilson plaquette weight with unnormalized action `β Re z`. -/
theorem wilson (hβ : 0 ≤ β) :
    PlaquetteBounds (fun z : Circle ↦ Real.exp (β * (z : ℂ).re))
      (Real.exp (-β)) (Real.exp (2 * β)) where
  continuous := by fun_prop
  central g h := by rw [mul_comm h, mul_inv_cancel_right]
  lower_pos := Real.exp_pos _
  bounds z := by
    rw [← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
    obtain ⟨hl, hu⟩ := abs_le.mp (re_bounds z)
    constructor <;> nlinarith

variable (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- The inverse gap is at most `64 exp(6β)` at every volume. -/
theorem poincare_le (hβ : 0 ≤ β) (hM : 2 ≤ M) (hN : 2 ≤ N) :
    ((wilson hβ).torus M N).Poincare (fun _ ↦ ν) univ (64 * Real.exp (6 * β)) := by
  convert (wilson hβ).poincare_torus ν hM hN using 1
  rw [← Real.exp_natCast_mul, show 6 * β = (↑(3 : ℕ) : ℝ) * (2 * β) by push_cast; ring]

/-- A quantitative volume threshold. For every fixed `k ≥ 4`, all exponents
strictly below `2 - 3π²/k` hold throughout the range `M ≥ 2`, `N ≥ k`. -/
theorem poincare_ge_of_height {k : ℕ} (hk : 4 ≤ k) (hη : η < 2 - 3 * π ^ 2 / k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M N : ℕ} [NeZero M] [NeZero N], 2 ≤ M → k ≤ N →
      ∀ {β K : ℝ} (hβ : 0 ≤ β), ((wilson hβ).torus M N).Poincare (fun _ ↦ ν) univ K →
        C * Real.exp (β * η) ≤ K := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨b, hb, hb'⟩ := exists_between
    (show max 1 (η + 3 * π ^ 2 / k) < 2 by rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨_, P⟩ := exists_barrier hk (le_max_left _ _ |>.trans hb.le) hb'
  have ha : η < b - 2 * (π ^ 2 / (2 * k)) - (2 * π) ^ 2 / (2 * k) := by
    have ht := lt_of_le_of_lt (le_max_right _ _) hb
    rw [show b - 2 * (π ^ 2 / (2 * k)) - (2 * π) ^ 2 / (2 * k) =
        b - 3 * π ^ 2 / k by field_simp; ring]
    linarith
  obtain ⟨C, hc, hC⟩ := P.poincare_ge ν ha
  refine ⟨C, hc, ?_⟩
  intro M N _ _ hM hN β K hβ h
  have hw (g : Circle) : Real.exp (β * (g : ℂ).re) = Real.exp (β * (1 - action g⁻¹)) := by
    simp [action]
  exact hC hM hN hβ (torusWeight_exp_eq hw) h

/-- **Exponential slowing at weak coupling, uniform in the volume.** For any
exponent below two, every upper bound on the inverse gap is at least
`C exp(β η)` once the height exceeds a fixed threshold. Width need only be two. -/
theorem poincare_ge (hη : η < 2) :
    ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {M N : ℕ} [NeZero M] [NeZero N], 2 ≤ M → k ≤ N →
      ∀ {β K : ℝ} (hβ : 0 ≤ β), ((wilson hβ).torus M N).Poincare (fun _ ↦ ν) univ K →
        C * Real.exp (β * η) ≤ K := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 4 (3 * π ^ 2 / (2 - η)))
  rw [max_lt_iff] at hk
  have h₄ : 4 ≤ k := by exact_mod_cast hk.1.le
  have hk' : 0 < (k : ℝ) := by linarith [hk.1]
  refine ⟨k, poincare_ge_of_height ν h₄ ?_⟩
  have h := (div_lt_iff₀ (sub_pos.mpr hη)).mp hk.2
  rw [lt_sub_comm, div_lt_iff₀ hk']
  linarith

/-- **Two-sided spectral bounds on complex Gibbs `L²`.** The least positive point
of the spectrum is exponentially small in `β`, with bounds uniform in both sides.
There is no assumption that this point is an eigenvalue. -/
theorem spectral_gap (hη : η < 2) :
    ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {M N : ℕ} [NeZero M] [NeZero N], 2 ≤ M → k ≤ N →
      ∀ {β : ℝ} (hβ : 0 ≤ β), ∃ Δ : ℝ,
        (Δ : ℂ) ∈ spectrum ℂ (((wilson hβ).torus M N).generatorL2 (fun _ ↦ ν)) ∧
        ManyBody.IsGappedOperator
          ((((wilson hβ).torus M N).generatorL2 (fun _ ↦ ν)).toPMap ⊤) 0 Δ ∧
        Real.exp (-(6 * β)) / 64 ≤ Δ ∧ Δ ≤ C * Real.exp (-(β * η)) := by
  obtain ⟨k, C, hC, hlo⟩ := poincare_ge ν hη
  refine ⟨max 2 k, C⁻¹, inv_pos.mpr hC, ?_⟩
  intro M N _ _ hM hN β hβ
  obtain ⟨h₂, hk⟩ := max_le_iff.mp hN
  obtain ⟨Δ, hs, hg, hl, hu⟩ := (poincare_le ν hβ hM h₂).exists_gap (by positivity)
    (mul_pos hC (Real.exp_pos (β * η))) (fun _ ↦ hlo hM hk hβ)
  refine ⟨Δ, hs, hg, ?_, ?_⟩
  · simpa only [Real.exp_neg, div_eq_mul_inv, mul_inv_rev] using hl
  · simpa only [Real.exp_neg, mul_inv, mul_comm] using hu

/-- A matching estimate from above. The two seams are handled by strips of
length `k` at opposite ends of a column, hence the height threshold `2k`. -/
theorem poincare_le_of_height {k : ℕ} (hk : 4 ≤ k) (hη : 2 + 5 * (π ^ 2 / (2 * k)) < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M N : ℕ} [NeZero M] [NeZero N], 2 ≤ M → 2 * k ≤ N →
      ∀ {β : ℝ} (hβ : 0 ≤ β), ((wilson hβ).torus M N).Poincare (fun _ ↦ ν) univ
        (C * Real.exp (β * η)) := by
  obtain ⟨_, P⟩ := exists_barrier hk le_rfl (by norm_num)
  have hfill : PlanarChart.CanFill action k (π ^ 2 / (2 * k)) := by
    intro g
    obtain ⟨l, _, hl, _, hp, _, hc, -⟩ := P.fill g
    exact ⟨l, hl, hp, hc⟩
  obtain ⟨C, hC, hp⟩ := PlaquetteBounds.poincare_torus_of_fillings ν
    continuous_action P.central action_nonneg (by omega) hfill
    (show 5 * (π ^ 2 / (2 * k)) < η - 2 by linarith)
  refine ⟨C, hC, ?_⟩
  intro M N _ _ hM hN β hβ
  have h := hp hM hN hβ (wilson hβ) (c := 1) (fun g ↦ by simp [action])
  rwa [mul_assoc, ← Real.exp_add, show β * (η - 2) + 2 * β = β * η by ring] at h

/-- The bottom of the positive spectrum of the rate-one-per-link Wilson heat
bath. The bounds below also show it is attained in the spectrum. -/
abbrev gap (M N : ℕ) [NeZero M] [NeZero N] (hβ : 0 ≤ β) : ℝ :=
  ((wilson hβ).torus M N).gapL2 (fun _ ↦ ν)

/-- **Sharp exponential rate with uniform volume thresholds.** Both constants
are independent of the coupling and side lengths. The least positive spectral
point is in the ordinary complex spectrum and the ground space is simple. -/
theorem gap_bounds_of_height {k : ℕ} {ε : ℝ} (hk : 4 ≤ k) (hε : 3 * π ^ 2 / k < ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {M N : ℕ} [NeZero M] [NeZero N], 2 ≤ M → 2 * k ≤ N →
      ∀ {β : ℝ} (hβ : 0 ≤ β),
        IsLeast {t : ℝ | 0 < t ∧
          (t : ℂ) ∈ spectrum ℂ (((wilson hβ).torus M N).generatorL2 (fun _ ↦ ν))}
          (gap ν M N hβ) ∧
        ManyBody.IsGappedOperator
          ((((wilson hβ).torus M N).generatorL2 (fun _ ↦ ν)).toPMap ⊤) 0 (gap ν M N hβ) ∧
        c * Real.exp (-(β * (2 + ε))) ≤ gap ν M N hβ ∧
        gap ν M N hβ ≤ C * Real.exp (-(β * (2 - ε))) := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη : 2 + 5 * (π ^ 2 / (2 * k)) < 2 + ε := by
    have h : 5 * (π ^ 2 / (2 * k)) ≤ 3 * π ^ 2 / k := by
      field_simp
      nlinarith [sq_nonneg π]
    linarith
  obtain ⟨B, hB, hhi⟩ := poincare_le_of_height ν hk hη
  obtain ⟨b, hb, hlo⟩ := poincare_ge_of_height ν hk
    (show 2 - ε < 2 - 3 * π ^ 2 / k by linarith)
  refine ⟨B⁻¹, b⁻¹, inv_pos.mpr hB, inv_pos.mpr hb, ?_⟩
  intro M N _ _ hM hN β hβ
  obtain ⟨hs, hg, hl, hu⟩ := (hhi hM hN hβ).gapL2_spec (by positivity)
    (mul_pos hb (Real.exp_pos (β * (2 - ε)))) (fun _ ↦ hlo hM (by omega) hβ)
  exact ⟨hs, hg, by simpa only [gap, Real.exp_neg, mul_inv] using hl,
    by simpa only [gap, Real.exp_neg, mul_inv] using hu⟩

/-- **Joint thermodynamic and weak-coupling limit.** The height and inverse
temperature may tend to infinity at unrelated rates. The width may even stay
fixed, provided it is eventually at least two. The rates are per link. -/
theorem tendsto_log_gap {ι : Type*} {l : Filter ι} {M N : ι → ℕ}
    [∀ i, NeZero (M i)] [∀ i, NeZero (N i)] {β : ι → ℝ} (hβ : ∀ i, 0 ≤ β i)
    (hb : Tendsto β l atTop) (hM : ∀ᶠ i in l, 2 ≤ M i) (hN : Tendsto N l atTop) :
    Tendsto (fun i ↦ Real.log (gap ν (M i) (N i) (hβ i)) / β i) l (𝓝 (-2)) := by
  let g (i : ι) := Real.log (gap ν (M i) (N i) (hβ i)) / β i
  have h (ε : ℝ) (hε : 0 < ε) :
      ∃ c C : ℝ, ∀ᶠ i in l, c / β i - (2 + ε) ≤ g i ∧ g i ≤ C / β i - (2 - ε) := by
    obtain ⟨k, hk⟩ := exists_nat_gt (max 4 (3 * π ^ 2 / ε))
    rw [max_lt_iff] at hk
    have h₄ : 4 ≤ k := by exact_mod_cast hk.1.le
    have hk' : 0 < (k : ℝ) := by linarith [hk.1]
    have he : 3 * π ^ 2 / k < ε := by
      rw [div_lt_iff₀ hk', mul_comm ε]
      exact (div_lt_iff₀ hε).mp hk.2
    obtain ⟨c, C, hc, hC, hh⟩ := gap_bounds_of_height ν h₄ he
    refine ⟨Real.log c, Real.log C, ?_⟩
    filter_upwards [hM, hN.eventually (eventually_ge_atTop (2 * k)),
      hb.eventually (eventually_gt_atTop 0)] with i hi hj hp
    obtain ⟨hs, _, hl, hu⟩ := hh hi hj (hβ i)
    have ha := Real.log_le_log (mul_pos hc (Real.exp_pos _)) hl
    have hd := Real.log_le_log hs.1.1 hu
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at ha
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at hd
    unfold g
    rw [le_div_iff₀ hp, div_le_iff₀ hp, sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne',
      div_mul_cancel₀ _ hp.ne']
    constructor <;> linarith only [ha, hd]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let ε := (-2 - a) / 2
    obtain ⟨c, _, hc⟩ := h ε (half_pos (sub_pos.mpr ha))
    have ht := (hb.const_div_atTop c).sub_const (2 + ε)
    have he : a < 0 - (2 + ε) := by unfold ε; linarith
    filter_upwards [hc, (tendsto_order.mp ht).1 a he] with i hi h'
    exact h'.trans_le hi.1
  · intro a ha
    let ε := (a - -2) / 2
    obtain ⟨_, C, hC⟩ := h ε (half_pos (sub_pos.mpr ha))
    have ht := (hb.const_div_atTop C).sub_const (2 - ε)
    have he : 0 - (2 - ε) < a := by unfold ε; linarith
    filter_upwards [hC, (tendsto_order.mp ht).2 a he] with i hi h'
    exact hi.2.trans_lt h'

end LGT.CircleHeatBath

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.TorusHeatBathBarrier
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.Topology.TietzeExtension

/-!
# Arrhenius slowing of the periodic two-dimensional U(1) heat bath

For the Wilson weight `exp(β Re z)`, a volume-uniform Poincaré constant cannot grow
more slowly than `exp((2 - o(1)) β)` at weak coupling. In fact a lower bound with
any exponent below two holds on *every* sufficiently tall torus, with a common
prefactor and no restriction on the aspect ratio. Updates run at rate one per link.

A regularized principal argument agrees with the angle below a chosen cost `b < 2`.
If a pair costs less than `b`, the sum of its principal arguments is the principal
argument of the product. On a long strip there are two fillings, differing by a
full turn, of cost `O(1/k)` for every choice of boundary. The proof applies the
local comparison of `PlaquetteBarrier.poincare_ge`; it requires no decomposition
of the Gibbs distribution into topological sectors.
-/

noncomputable section

open Finset MeasureTheory Real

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

/-- A continuous observable can agree with the principal argument on any closed
action sublevel below two. Its values on the rest of the circle are immaterial. -/
theorem exists_charge {b : ℝ} (hb : b < 2) :
    ∃ u : C(Circle, ℝ), ∀ z, action z ≤ b → u z = (z : ℂ).arg := by
  let S := {z | action z ≤ b}
  have hs : IsClosed S := isClosed_le continuous_action continuous_const
  have hc : Continuous fun z : S ↦ ((z.val : Circle) : ℂ).arg := by
    rw [continuous_iff_continuousAt]
    intro z
    have hz : ((z.val : Circle) : ℂ) ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff_arg.mpr ⟨fun he ↦ ?_, Circle.coe_ne_zero _⟩
      have h := cos_arg z
      rw [he, Real.cos_pi] at h
      have h' : 1 - ((z.val : Circle) : ℂ).re ≤ b := z.property
      linarith
    exact (Complex.continuousAt_arg hz).comp (f := fun z : S ↦ ((z.val : Circle) : ℂ))
      (show Continuous fun z : S ↦ ((z.val : Circle) : ℂ) by fun_prop).continuousAt
  obtain ⟨u, hu⟩ := ContinuousMap.exists_restrict_eq hs ⟨_, hc⟩
  exact ⟨u, fun z hz ↦ DFunLike.congr_fun hu ⟨z, hz⟩⟩

private theorem pair_charge {b : ℝ} (hb : b < 2) {u : Circle → ℝ}
    (hu : ∀ z, action z ≤ b → u z = (z : ℂ).arg) (p q : Circle)
    (h : action p + action q < b) :
    u p + u q = ((p * q : Circle) : ℂ).arg := by
  rw [hu p (by linarith [action_nonneg q]), hu q (by linarith [action_nonneg p]),
    arg_mul_of_action_lt (h.trans hb)]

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
  have ha : action (Circle.exp v) = 1 - cos v := by
    rw [action, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have h₁ : action (Circle.exp v) ≤ b := by
    rw [ha]
    exact (sub_le_self _ (Real.cos_nonneg_of_mem_Icc (abs_le.mp hv))).trans hb
  refine ⟨List.replicate k (Circle.exp v), List.length_replicate, ?_, ?_, ?_⟩
  · rw [List.prod_replicate, ← Circle.exp_nsmul, nsmul_eq_mul, hkv]
  · rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul, ha]
    calc
      _ ≤ (k : ℝ) * (v ^ 2 / 2) := mul_le_mul_of_nonneg_left
        (by linarith [Real.one_sub_sq_div_two_le_cos (x := v)]) hp.le
      _ = _ := by unfold v; field_simp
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

end LGT.CircleHeatBath

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.CosineFront
import LGTLean.Reduction.PacketFront

/-!
# Matching powers in the large-deviation tails at the propagation front

In a small analytic perturbation of a cosine band, the probability that
the Wannier particle travels faster than the front by `h s² / 32` is
exponentially small on the scale `u h s³`. Both bounds apply to the same
tail. The lower bound holds eventually in time for each fixed `s`.

For comparison, Cedzich, Joye, Werner and Werner, arXiv:2408.02108v1,
`extail2.tex` lines 125–151, discuss the power `3/2` at the boundary.
They exclude state-dependent lower bounds (`extail1.tex` line 45). Here
the lower bound uses the initial Wannier state and two exponential moments.
-/

open Filter ManyBody Matrix MeasureTheory Set Topology UnitAddTorus
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LGT

variable {D : ℕ} {E v : UnitAddTorus (Fin D) → ℝ} {j : Fin D}
  {A : UnitAddTorus (Fin D) → ℂ → ℂ} {h B : ℝ}

private theorem exists_fast_set (hm : Measurable v) {b s : ℝ}
    (hb : b < frontSpeed v) (hs : 0 < s) :
    ∃ r : ℝ, |r| = s ∧ ∃ S, MeasurableSet S ∧ 0 < (momentumMeasure D) S ∧
      ∀ t ∈ S, s * b ≤ r * v t := by
  let μ := momentumMeasure D
  by_cases hp : 0 < μ {t | b < v t}
  · exact ⟨s, abs_of_pos hs, _, measurableSet_lt measurable_const hm, hp,
      fun t ht ↦ mul_le_mul_of_nonneg_left (le_of_lt ht) hs.le⟩
  have hn : 0 < μ {t | b < -v t} := by
    by_contra! hz
    refine hb.not_ge (frontSpeed_le ?_)
    have h₁ : ∀ᵐ t ∂μ, v t ≤ b := by
      rw [ae_iff]
      simpa only [not_le] using nonpos_iff_eq_zero.mp (le_of_not_gt hp)
    have h₂ : ∀ᵐ t ∂μ, -v t ≤ b := by
      rw [ae_iff]
      simpa only [not_le] using nonpos_iff_eq_zero.mp hz
    filter_upwards [h₁, h₂] with t ht ht' using abs_le'.mpr ⟨ht, ht'⟩
  refine ⟨-s, by rw [abs_neg, abs_of_pos hs], _, measurableSet_lt measurable_const hm.neg,
    hn, fun t ht ↦ ?_⟩
  simpa only [neg_mul, mul_neg] using
    mul_le_mul_of_nonneg_left (le_of_lt (show b < -v t from ht)) hs.le

/-- At least one of the signed imaginary shifts has a growing region of
positive measure. Its size may depend on the excess speed. -/
private theorem exists_growth_region (hm : Measurable v) (hc : HasCubicBounds v A h)
    (hh : 0 < h) (hV : 7 * h / 4 ≤ frontSpeed v) {s : ℝ}
    (hs : 0 < s) (hs' : s < 1 / 128) :
    ∃ r : ℝ, |r| = s ∧ ∃ S, MeasurableSet S ∧ 0 < (momentumMeasure D) S ∧
      ∀ t ∈ S, s * (frontSpeed v + 2 * (h * s ^ 2 / 32)) ≤ (A t (r * Complex.I)).im := by
  have hb : 0 < h * s ^ 2 / 32 := by positivity
  obtain ⟨r, hr, S, hS, hμ, hf⟩ := exists_fast_set hm (sub_lt_self _ hb) hs
  refine ⟨r, hr, S, hS, hμ, fun t ht ↦ ?_⟩
  have h₁ : h * s ^ 2 ≤ h * 1 :=
    mul_le_mul_of_nonneg_left (pow_le_one₀ hs.le (by linarith)) hh.le
  have h₂ := hf t ht
  have h₃ : 3 * h / 2 * |r| ≤ r * v t := by
    rw [hr, mul_comm]
    exact (mul_le_mul_of_nonneg_left (by linarith) hs.le).trans h₂
  have h₄ := (hc t r (by rw [hr]; linarith)).2 h₃
  rw [hr] at h₄
  linarith

private theorem eventually_exp_dominates {p s b : ℝ} (hp : 0 < p) (hs : 0 < s) (hb : 0 < b)
    (V : ℝ) : ∀ᶠ u : ℝ in atTop, 3 * Real.exp (2 * s * (u * (V + b))) ≤
      p * Real.exp (2 * u * (s * (V + 2 * b))) := by
  have hg : Tendsto (fun u : ℝ ↦ p * Real.exp (u * (2 * s * b))) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const
      (show 0 < 2 * s * b by positivity))).const_mul_atTop hp
  filter_upwards [hg.eventually_ge_atTop 3] with u hu
  refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- A pair of moment bounds at one tilt and twice that tilt. -/
private theorem eventually_two_moments (hv : IsGroupVelocity E j v)
    (ha : IsAnalyticShift E j (1 / 32) B A) (hc : HasCubicBounds v A h)
    (hh : 0 < h) (hV : 7 * h / 4 ≤ frontSpeed v) {s : ℝ}
    (hs : 0 < s) (hs' : s < 1 / 128) :
    ∃ r : ℝ, |r| = s ∧ ∀ᶠ u : ℝ in atTop,
      let q := 2 * |r| * (u * (frontSpeed v + h * s ^ 2 / 32))
      3 * Real.exp q ≤
        (∫ t, Real.exp (2 * u * (A t (r * Complex.I)).im) ∂momentumMeasure D) ∧
      (∫ t, Real.exp (2 * u * (A t ((2 * r : ℝ) * Complex.I)).im) ∂momentumMeasure D) ≤
        Real.exp (2 * q + 16 * h * u * s ^ 3) := by
  obtain ⟨r, hr, S, hS, hμ, hf⟩ := exists_growth_region hv.measurable_deriv hc hh hV hs hs'
  have hp : 0 < (momentumMeasure D).real S :=
    ENNReal.toReal_pos_iff.mpr ⟨hμ, measure_lt_top _ _⟩
  have h₂ : |2 * r| = 2 * s := by rw [abs_mul, abs_of_pos zero_lt_two, hr]
  have h₃ : |2 * r| < 1 / 64 := by rw [h₂]; linarith
  refine ⟨r, hr, ?_⟩
  filter_upwards [eventually_exp_dominates hp hs (by positivity : 0 < h * s ^ 2 / 32)
    (frontSpeed v), eventually_gt_atTop (0 : ℝ)] with u hu hu'
  dsimp only
  constructor
  · rw [hr]
    exact hu.trans (ha.exponential_ge_of_set hS (by rw [hr]; linarith) hf hu'.le)
  · refine (IsAnalyticShift.exponential_le hv.ae_le_frontSpeed hu'.le
      (fun t ↦ (hc t (2 * r) h₃).1)).trans (Real.exp_le_exp.mpr ?_)
    rw [h₂, hr]
    linarith [show 0 ≤ h * u * s ^ 3 by positivity]

namespace OneParticleBand

variable {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Fintype Q] [DecidableEq Q] [Unique Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {p : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {F : UnitAddTorus (Fin D) → Matrix Q Q ℂ}
  (R : OneParticleBand H M p e δ γ c C F)

private theorem eventually_lower (hv : IsGroupVelocity (fun t ↦ (F t default default).re) j v)
    (ha : IsAnalyticShift (fun t ↦ (F t default default).re) j (1 / 32) B A)
    (hc : HasCubicBounds v A h) (hh : 0 < h) (hV : 7 * h / 4 ≤ frontSpeed v)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1 / 128) :
    ∀ᶠ u : ℝ in atTop, ENNReal.ofReal (Real.exp (-(16 * h * u * s ^ 3))) ≤
      (R.wannierLaw j u : Measure ℝ) {x | frontSpeed v + h * s ^ 2 / 32 ≤ |x|} := by
  obtain ⟨r, hr, ht⟩ := eventually_two_moments hv ha hc hh hV hs hs'
  have h₁ : |r| < 1 / 32 / 2 := by rw [hr]; linarith
  have h₂ : |2 * r| < 1 / 32 / 2 := by rw [abs_mul, abs_of_pos zero_lt_two, hr]; linarith
  filter_upwards [ht, eventually_gt_atTop (0 : ℝ)] with u hu hu'
  have hn := (R.norm_evolve u _).trans (R.wannier.orthonormal.norm_eq_one 0)
  refine observationLaw_exp_lower (lintegral_sq_one_basis R.wannier hn) ?_ hu'
    (R.hasSum_wannier_exponential ha hu'.le h₁) (R.hasSum_wannier_exponential ha hu'.le h₂)
    hu.1 hu.2
  have he := (R.wannier.summable_norm_inner_sq (R.evolve u (R.wannier 0))).hasSum
  rwa [R.wannier.tsum_norm_inner_sq, hn, one_pow] at he

/-- A sharp front with a matching exponent on the fast side. Parameterize
the excess speed by `h s² / 32`. For each fixed `s` in the indicated interval
both logarithmic bounds have scale `h u s³`. -/
structure HasMatchingTails (j : Fin D) (V h : ℝ) : Prop extends R.IsSharpFront j V (1 / 32) h where
  matching : ∀ {s : ℝ}, 0 < s → s < 1 / 128 → ∀ᶠ u : ℝ in atTop,
    ENNReal.ofReal (Real.exp (-(16 * h * u * s ^ 3))) ≤
      (R.wannierLaw j u : Measure ℝ) {x | V + h * s ^ 2 / 32 ≤ |x|} ∧
    (R.wannierLaw j u : Measure ℝ) {x | V + h * s ^ 2 / 32 ≤ |x|} ≤
      ENNReal.ofReal (2 * Real.exp (-(h * u * s ^ 3 / 256)))

private theorem edge_upper {R : OneParticleBand H M p e δ γ c C F} {V : ℝ}
    (hf : R.IsSharpFront j V (1 / 32) h) {s u : ℝ}
    (hs : 0 < s) (hs' : s < 1 / 128) (hu : 0 < u) :
    (R.wannierLaw j u : Measure ℝ) {x | V + h * s ^ 2 / 32 ≤ |x|} ≤
      ENNReal.ofReal (2 * Real.exp (-(h * u * s ^ 3 / 256))) := by
  have hh := hf.cubic_pos
  have hd : 0 < h * s ^ 2 / 32 * u := by positivity
  have ht := hf.tail hu hd
  have he : h * s ^ 2 / 32 * u / (2 * h * u) = (s / 8) ^ 2 := by field_simp; ring
  rw [mul_div_cancel_right₀ _ hu.ne', he, Real.sqrt_sq (by positivity),
    min_eq_right (by linarith)] at ht
  exact ht.trans_eq (by congr 3; ring)

/-- **Two-sided large-deviation bounds at the front.** The lower bound requires
growth of the imaginary dispersion on fast momenta. This condition follows
from a sufficiently accurate analytic cosine approximation. -/
theorem hasMatchingTails (hv : IsGroupVelocity (fun t ↦ (F t default default).re) j v)
    (ha : IsAnalyticShift (fun t ↦ (F t default default).re) j (1 / 32) B A)
    (hc : HasCubicBounds v A h) (hh : 0 < h) (hV : 7 * h / 4 ≤ frontSpeed v) :
    R.HasMatchingTails j (frontSpeed v) h := by
  have hf : R.IsSharpFront j (frontSpeed v) (1 / 32) h :=
    ⟨by linarith, ha.pos, hh, fun hu hd ↦ R.wannierLaw_le_exp hv ha hh
      (fun t s hs ↦ (hc t s (by linarith)).1) hu hd,
      fun hb ↦ R.positive_liminf_outside hv hb⟩
  refine ⟨hf, fun {s} hs hs' ↦ ?_⟩
  filter_upwards [R.eventually_lower hv ha hc hh hV hs hs', eventually_gt_atTop (0 : ℝ)]
    with u ht hu using ⟨ht, edge_upper hf hs hs' hu⟩

/-- **The scalar-band criterion.** Only the velocity approximation and the
analytic variation of the remainder enter this theorem. -/
theorem hasMatchingTails_of_cosine {v : UnitAddTorus (Fin 2) → ℝ} {j : Fin 2}
    {p : (Fin 2 → ℤ) × Q → K} {F : UnitAddTorus (Fin 2) → Matrix Q Q ℂ}
    (R : OneParticleBand H M p e δ γ c C F) {J : ℝ}
    (hv : IsGroupVelocity (fun t ↦ (F t default default).re) j v)
    (he : ∀ t, |v t - 2 * h * Real.sin (physicalMomentum t j)| ≤ J)
    (ha : HasCosineShift (fun t ↦ (F t default default).re) j h (J / 16))
    (hh : 0 < h) (hJ : 8192 * J ≤ h / 32) :
    R.HasMatchingTails j (frontSpeed v) h ∧ |frontSpeed v - 2 * h| ≤ J := by
  obtain ⟨B, A, hA, hc⟩ := ha.exists_cubic_bounds hh.le hJ hv he
  have hV := hv.abs_frontSpeed_sub_le (by positivity) he
  exact ⟨R.hasMatchingTails hv hA hc hh (by linarith [(abs_le.mp hV).1]), hV⟩

end OneParticleBand

end LGT

end

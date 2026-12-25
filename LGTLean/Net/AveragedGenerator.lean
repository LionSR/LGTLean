/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DrivenEvolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Two generators with the same time average

Let `K₀(s)` and `K₁(s)` be bounded measurable self-adjoint generators in a C*-algebra with the same
integral over `[0, t]`, for example `K₁ = H(s)` and `K₀` its time average, and let `V₀`, `V₁` be
their evolutions. By Duhamel's formula the difference of `V₀(t)` and `V₁(t)` is the integral of
`K₁ - K₀`, which is a sum over all terms of the Hamiltonian. The first order cancels, and what is
left are commutators. This file gives the bound in a form with **commutators only**, which is what
makes it local. With

`G(s) = ∫₀ˢ (K₁ - K₀)`, `K_r = (1 - r) K₀ + r K₁`, and `V_r` the evolution of `K_r`,

* `‖V₁(t) - V₀(t)‖ ≤ ∫₀ᵗ sup_r ‖[K_r(s), G(s)]‖ ds`
  (`ManyBody.norm_evolution_sub_le_of_primitive`),
* `‖V₁(t) X V₁(t)* - V₀(t) X V₀(t)*‖ ≤ ∫₀ᵗ sup_r ‖[[K_r(s), G(s)], V_r(s) X V_r(s)*]‖ ds`
  (`ManyBody.norm_conj_evolution_sub_le_of_primitive`).

The same bounds hold after a bounded linear map, for example the evaluation at a vector or the
expectation in a state (`ManyBody.norm_apply_evolution_sub_le_of_primitive`,
`ManyBody.norm_apply_star_conj_evolution_sub_le_of_primitive`): for unbounded energies the
commutator is estimated on states with moments only.

**Proof.** The derivative of `V_r(t)` with respect to `r` is `-i V_r(t) ∫₀ᵗ V_r* (K₁ - K₀) V_r`
(`ManyBody.hasDerivAt_evolution`), and since `G(0) = G(t) = 0` and
`(V_r* G V_r)' = V_r* (K₁ - K₀ + i [K_r, G]) V_r`, an integration by parts turns it into
`-V_r(t) ∫₀ᵗ V_r* [K_r, G] V_r`. The interpolation in `r` is needed: the direct integration by parts
for `V₀* V₁` leaves the product `G (K₁ - K₀)`, which is not a commutator and grows as the square of
the volume.

**The primitive.** If `‖f(s) - f(s')‖ ≤ ω + L |s - s'|` on `(0, τ)` and `m` is the mean of `f`, then
`‖∫₀ˢ (f - m)‖ ≤ ω s(τ - s)/τ + L s(τ - s)/2` (`ManyBody.norm_integral_sub_mean_le`), whose
integral over `[0, τ]` is `ω τ²/6 + L τ³/12`. For a Lipschitz `f`, `ω = 0`, a step of length `τ`
with the mean generator thus has an error of the third order in `τ`; with `L = 0` the function may
have jumps, and the order is two. The distance of the mean from the value at the beginning or in the
middle of the interval is estimated in `ManyBody.norm_sub_stepMean_le`,
`ManyBody.norm_midpoint_sub_stepMean_le` and `ManyBody.norm_midpoint_sub_stepMean_le_of_deriv`.

These statements mention no gauge theory and belong in QICLean. The estimates are not taken from a
source.
-/

open MeasureTheory Set AffineMap

namespace ManyBody

/-! ### Means and primitives -/

section Mean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mean of `f` over the step from `n τ` to `(n + 1) τ`. -/
noncomputable def stepMean (f : ℝ → E) (τ : ℝ) (n : ℕ) : E := τ⁻¹ • ∫ s in (0 : ℝ)..τ, f (n * τ + s)

theorem stepMean_const [CompleteSpace E] (x : E) {τ : ℝ} (hτ : τ ≠ 0) (n : ℕ) :
    stepMean (fun _ ↦ x) τ n = x := by
  rw [stepMean, intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hτ, one_smul]

theorem stepMean_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, ∀ a b, IntervalIntegrable (f i) volume a b) (τ : ℝ) (n : ℕ) :
    stepMean (fun t ↦ ∑ i ∈ s, f i t) τ n = ∑ i ∈ s, stepMean (f i) τ n := by
  simp only [stepMean]
  rw [intervalIntegral.integral_finsetSum fun i hi ↦ ?_, Finset.smul_sum]
  have h := (hf i hi (n * τ + 0) (n * τ + τ)).comp_add_left (n * τ)
  simpa using h

/-- The mean belongs to every closed convex set that contains the values. -/
theorem stepMean_mem [CompleteSpace E] {W : Set E} (hW : Convex ℝ W) (hWc : IsClosed W)
    {f : ℝ → E} (hf : ∀ a b, IntervalIntegrable f volume a b) (h : ∀ s, f s ∈ W) {τ : ℝ}
    (hτ : 0 < τ) (n : ℕ) : stepMean f τ n ∈ W := by
  have h1 : IntegrableOn (fun s ↦ f (n * τ + s)) (Ioc 0 τ) := by
    have h := (hf (n * τ + 0) (n * τ + τ)).comp_add_left (n * τ)
    simp only [add_sub_cancel_left] at h
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le).mp h
  have h2 := hW.set_average_mem hWc (by simp [hτ]) (by simp)
    (.of_forall fun s ↦ h (n * τ + s)) h1
  rwa [setAverage_eq, Real.volume_real_Ioc_of_le hτ.le, sub_zero,
    ← intervalIntegral.integral_of_le hτ.le] at h2

variable [CompleteSpace E] {f : ℝ → E} (hf : ∀ a b, IntervalIntegrable f volume a b)
include hf

/-- **The primitive of the deviation from the mean.** If `‖f(s) - f(s')‖ ≤ ω + L |s - s'|` on
`(0, τ)`, then `‖∫₀ˢ (f - m)‖ ≤ (ω/τ + L/2) s(τ - s)` for the mean `m` of `f` over `[0, τ]`. -/
theorem norm_integral_sub_mean_le {τ ω L : ℝ} (hτ : 0 < τ)
    (h : ∀ s ∈ Ioo 0 τ, ∀ s' ∈ Ioo 0 τ, ‖f s - f s'‖ ≤ ω + L * |s - s'|) {s : ℝ}
    (hs : s ∈ Icc 0 τ) :
    ‖∫ u in (0 : ℝ)..s, (f u - τ⁻¹ • ∫ v in (0 : ℝ)..τ, f v)‖ ≤
      (ω / τ + L / 2) * (s * (τ - s)) := by
  have hc : ∀ (x : E) (a b : ℝ), IntervalIntegrable (fun _ ↦ x) volume a b := fun x a b ↦
    intervalIntegrable_const
  -- the double integral of the differences
  have h1 : ∫ u in (0 : ℝ)..s, (f u - τ⁻¹ • ∫ v in (0 : ℝ)..τ, f v) =
      τ⁻¹ • ∫ u in (0 : ℝ)..s, ∫ v in s..τ, (f u - f v) := by
    have h2 : ∀ u, ∫ v in s..τ, (f u - f v) = (τ - s) • f u - ∫ v in s..τ, f v := fun u ↦ by
      rw [intervalIntegral.integral_sub (hc _ _ _) (hf _ _), intervalIntegral.integral_const]
    simp only [h2]
    have h3 : ∫ u in (0 : ℝ)..s, (τ - s) • f u = (τ - s) • ∫ u in (0 : ℝ)..s, f u :=
      intervalIntegral.integral_smul _ _
    rw [intervalIntegral.integral_sub (hf _ _) (hc _ _ _),
      intervalIntegral.integral_sub (f := fun u ↦ (τ - s) • f u) ((hf _ _).smul (τ - s))
        (hc _ _ _), h3, ← intervalIntegral.integral_add_adjacent_intervals (hf 0 s) (hf s τ)]
    generalize ∫ u in (0 : ℝ)..s, f u = F₁
    generalize ∫ u in s..τ, f u = F₂
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const, sub_zero]
    match_scalars <;> field_simp
  have h2 : ∀ u ∈ Ioc 0 s, ‖∫ v in s..τ, (f u - f v)‖ ≤ (τ - s) * (ω + L * ((τ + s) / 2 - u)) :=
    fun u hu ↦ by
      refine (intervalIntegral.norm_integral_le_of_norm_le hs.2 (g := fun v ↦ ω + L * (v - u))
        ((Measure.ae_ne volume τ).mono fun v hvτ hv ↦ ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)).trans_eq ?_
      · have h3 : v < τ := lt_of_le_of_ne hv.2 hvτ
        refine (h u ⟨hu.1, hu.2.trans_lt (hv.1.trans h3)⟩ v
          ⟨hs.1.trans_lt hv.1, h3⟩).trans_eq ?_
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.2, hv.1])]
      · rw [intervalIntegral.integral_add (by simp)
            (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp)]
        simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
        ring
  rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg hτ.le]
  have hg : Continuous fun u ↦ (τ - s) * (ω + L * ((τ + s) / 2 - u)) := by fun_prop
  have h3 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hs.1
    (f := fun u ↦ ∫ v in s..τ, (f u - f v)) (.of_forall h2) (hg.intervalIntegrable _ _)
  refine (mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hτ.le)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (by simp)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  field_simp
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] hf in
/-- The integral of the bound of the primitive over a step. -/
theorem integral_primitive_bound {τ ω L : ℝ} (hτ : 0 < τ) :
    ∫ s in (0 : ℝ)..τ, (ω / τ + L / 2) * (s * (τ - s)) = ω * τ ^ 2 / 6 + L * τ ^ 3 / 12 := by
  have h1 : ∀ s, HasDerivAt (fun s : ℝ ↦ (ω / τ + L / 2) * (τ * s ^ 2 / 2 - s ^ 3 / 3))
      ((ω / τ + L / 2) * (s * (τ - s))) s := fun s ↦ by
    refine ((((hasDerivAt_pow 2 s).const_mul τ).div_const 2).sub
      ((hasDerivAt_pow 3 s).div_const 3)).const_mul _ |>.congr_deriv ?_
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h1 s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  field_simp
  ring

/-- The distance of the mean over `[0, τ]` from an element, by an integral. -/
private theorem norm_sub_mean_le {τ C : ℝ} (hτ : 0 < τ) (x : E) {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ s ∈ Ioo 0 τ, ‖x - f s‖ ≤ g s) (hC : ∫ s in (0 : ℝ)..τ, g s = τ * C) :
    ‖x - τ⁻¹ • ∫ s in (0 : ℝ)..τ, f s‖ ≤ C := by
  have h1 : x - τ⁻¹ • ∫ s in (0 : ℝ)..τ, f s = τ⁻¹ • ∫ s in (0 : ℝ)..τ, (x - f s) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hf _ _),
      intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul, inv_mul_cancel₀ hτ.ne',
      one_smul]
  rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg hτ.le, inv_mul_le_iff₀ hτ, ← hC]
  exact intervalIntegral.norm_integral_le_of_norm_le hτ.le
    ((Measure.ae_ne volume τ).mono fun s hsτ hs ↦ h s ⟨hs.1, lt_of_le_of_ne hs.2 hsτ⟩)
    (hg.intervalIntegrable _ _)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem intervalIntegrable_shift (n : ℕ) (τ a b : ℝ) :
    IntervalIntegrable (fun s ↦ f (n * τ + s)) volume a b := by
  simpa using (hf (n * τ + a) (n * τ + b)).comp_add_left (n * τ)

/-- **The value at the beginning of the step** differs from the mean by at most `ω + L τ/2`. -/
theorem norm_sub_stepMean_le {τ ω L : ℝ} (hτ : 0 < τ) (n : ℕ)
    (h : ∀ s ∈ Ioo 0 τ, ‖f (n * τ) - f (n * τ + s)‖ ≤ ω + L * s) :
    ‖f (n * τ) - stepMean f τ n‖ ≤ ω + L * τ / 2 := by
  refine norm_sub_mean_le (intervalIntegrable_shift hf n τ) hτ _ (g := fun s ↦ ω + L * s)
    (by fun_prop) h ?_
  rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

omit [CompleteSpace E] hf in
private theorem integral_abs_sub_half {τ : ℝ} (hτ : 0 < τ) :
    ∫ s in (0 : ℝ)..τ, |s - τ / 2| = τ * (τ / 4) := by
  have hi : ∀ a b, IntervalIntegrable (fun s : ℝ ↦ |s - τ / 2|) volume a b := fun a b ↦
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h1 : ∫ s in (0 : ℝ)..τ / 2, |s - τ / 2| = ∫ s in (0 : ℝ)..τ / 2, (τ / 2 - s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le (by positivity)] at hs
      rw [abs_of_nonpos (by linarith [hs.2])]
      ring
  have h2 : ∫ s in τ / 2..τ, |s - τ / 2| = ∫ s in τ / 2..τ, (s - τ / 2) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le (by linarith)] at hs
      rw [abs_of_nonneg (by linarith [hs.1])]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (τ / 2)) (hi _ _), h1, h2,
    intervalIntegral.integral_sub (by simp) (by simp),
    intervalIntegral.integral_sub (by simp) (by simp)]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- **The value in the middle of the step** differs from the mean by at most `ω + L τ/4`. -/
theorem norm_midpoint_sub_stepMean_le {τ ω L : ℝ} (hτ : 0 < τ) (n : ℕ)
    (h : ∀ s ∈ Ioo 0 τ, ‖f (n * τ + τ / 2) - f (n * τ + s)‖ ≤ ω + L * |s - τ / 2|) :
    ‖f (n * τ + τ / 2) - stepMean f τ n‖ ≤ ω + L * τ / 4 := by
  refine norm_sub_mean_le (intervalIntegrable_shift hf n τ) hτ _
    (g := fun s ↦ ω + L * |s - τ / 2|) (by fun_prop) h ?_
  rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_abs_sub_half hτ]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **The midpoint rule**: the value in the middle of the step differs from the mean by at most
`L' τ²/24` if `f` has the derivative `y` there and
`‖f(c + s) - f(c) - s y‖ ≤ L' s²/2` for `|s| ≤ τ/2`, as for a derivative with Lipschitz constant
`L'`. -/
theorem norm_midpoint_sub_stepMean_le_of_deriv {τ L' : ℝ} (hτ : 0 < τ) (n : ℕ) (y : E)
    (h : ∀ s ∈ Ioo 0 τ, ‖f (n * τ + s) - f (n * τ + τ / 2) - (s - τ / 2) • y‖ ≤
      L' * (s - τ / 2) ^ 2 / 2) :
    ‖f (n * τ + τ / 2) - stepMean f τ n‖ ≤ L' * τ ^ 2 / 24 := by
  have hc : IntervalIntegrable (fun s : ℝ ↦ (s - τ / 2) • y) volume 0 τ :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h0 : ∫ s in (0 : ℝ)..τ, (s - τ / 2) • y = 0 := by
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_sub (by simp) (by simp)]
    simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
    rw [show (τ ^ 2 - 0 ^ 2) / 2 - (τ - 0) * (τ / 2) = 0 by ring, zero_smul]
  have h1 : stepMean f τ n = τ⁻¹ • ∫ s in (0 : ℝ)..τ, (f (n * τ + s) - (s - τ / 2) • y) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_shift hf n τ _ _) hc, h0, sub_zero,
      stepMean]
  rw [h1]
  refine norm_sub_mean_le (f := fun s ↦ f (n * τ + s) - (s - τ / 2) • y)
    (fun a b ↦ (intervalIntegrable_shift hf n τ _ _).sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)) hτ _
    (g := fun s ↦ L' * (s - τ / 2) ^ 2 / 2) (by fun_prop) (fun s hs ↦ ?_) ?_
  · rw [← norm_neg]
    refine (congrArg norm ?_).trans_le (h s hs)
    abel
  · have h2 : ∀ s : ℝ, L' * (s - τ / 2) ^ 2 / 2 = L' / 2 * (s - τ / 2) ^ 2 := fun s ↦ by ring
    simp only [h2, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_sub_right (fun s ↦ s ^ 2), integral_pow]
    push_cast
    ring

end Mean

/-! ### The derivative of the evolution with respect to the generator -/

section Evolution

variable {A : Type*} [CStarAlgebra A]

private theorem star_intervalIntegral (f : ℝ → A) (a b : ℝ) :
    star (∫ s in a..b, f s) = ∫ s in a..b, star (f s) := by
  have h := fun μ : Measure ℝ ↦ (starL' ℝ : A ≃L[ℝ] A).integral_comp_comm (μ := μ) f
  simp only [starL'_apply] at h
  rw [intervalIntegral, star_sub, ← h, ← h, intervalIntegral]

/-- The conjugation by an evolution, as an integral. -/
private theorem aestronglyMeasurable_star_mul_mul {V W D : ℝ → A} (hV : Continuous V)
    (hW : Continuous W) (hD : AEStronglyMeasurable D volume) :
    AEStronglyMeasurable (fun s ↦ star (V s) * D s * W s) volume :=
  (hV.star.aestronglyMeasurable.mul hD).mul hW.aestronglyMeasurable

/-- The commutator with an integral of conjugates `v* C v`, `v` unitary. -/
private theorem star_mul_mul_commutator {v : A} (hv : v ∈ unitary A) (C X : A) :
    star v * C * v * X - X * (star v * C * v) = star v * ⁅C, v * X * star v⁆ * v := by
  have h5 := (Unitary.mem_iff.mp hv).1
  rw [Ring.lie_def]
  simp only [mul_sub, sub_mul, mul_assoc, h5, mul_one]
  rw [← mul_assoc (star v) v, h5, one_mul]

section Two

variable {K K' V W : ℝ → A} {M M' δ : ℝ} (hK : AEStronglyMeasurable K volume)
  (hM : ∀ s, ‖K s‖ ≤ M) (hs : ∀ s, IsSelfAdjoint (K s)) (hK' : AEStronglyMeasurable K' volume)
  (hM' : ∀ s, ‖K' s‖ ≤ M') (hs' : ∀ s, IsSelfAdjoint (K' s)) (hV : IsEvolution K V)
  (hW : IsEvolution K' W) (hδ : ∀ s, ‖K' s - K s‖ ≤ δ)
include hK hM hs hK' hM' hs' hV hW hδ

/-- Duhamel's formula for two evolutions. -/
private theorem star_mul_sub_one_eq (t : ℝ) : star (V t) * W t - 1 =
    ∫ s in (0 : ℝ)..t, -(Complex.I • (star (V s) * (K' s - K s) * W s)) := by
  have hu := hV.mem_unitary hK hM hs
  have hw := hW.mem_unitary hK' hM' hs'
  have h := sub_eq_integral_of_ae_hasDerivAt (u := fun _ ↦ δ)
    (g := fun s ↦ -(Complex.I • (star (V s) * (K' s - K s) * W s)))
    ((star_isometry.lipschitzWith.locallyLipschitz.comp
      (hV.locallyLipschitz hK hM)).mul_of_normedRing (hW.locallyLipschitz hK' hM'))
    ((aestronglyMeasurable_star_mul_mul hV.continuous hW.continuous
      (hK'.sub hK)).const_smul Complex.I).neg continuous_const (fun s ↦ ?_) ?_ 0 t
  · simpa [hV.zero, hW.zero] using h
  · rw [norm_neg, norm_smul, Complex.norm_I, one_mul, CStarRing.norm_mul_mem_unitary _ (hw s),
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu s))]
    exact hδ s
  · filter_upwards [hV.ae_hasDerivAt hK hM, hW.ae_hasDerivAt hK' hM'] with s h1 h2
    refine (h1.star.fun_mul h2).congr_deriv ?_
    rw [star_neg, star_smul, star_mul, (hs s).star_eq, Complex.star_def, Complex.conj_I]
    simp only [neg_smul, neg_neg, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_assoc,
      mul_neg, smul_sub]
    abel

/-- Two evolutions differ at most by the integral of the difference of the generators:
`‖V'(t) - V(t)‖ ≤ δ |t|` if `‖K'(s) - K(s)‖ ≤ δ`. -/
theorem norm_evolution_sub_le (t : ℝ) : ‖W t - V t‖ ≤ δ * |t| := by
  have hu := hV.mem_unitary hK hM hs
  have hw := hW.mem_unitary hK' hM' hs'
  have h1 : W t - V t = V t * (star (V t) * W t - 1) := by
    rw [mul_sub, ← mul_assoc, (Unitary.mem_iff.mp (hu t)).2, one_mul, mul_one]
  rw [h1, CStarRing.norm_mem_unitary_mul _ (hu t),
    star_mul_sub_one_eq hK hM hs hK' hM' hs' hV hW hδ]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ) fun s _ ↦ ?_).trans_eq
    (by rw [sub_zero])
  rw [norm_neg, norm_smul, Complex.norm_I, one_mul, CStarRing.norm_mul_mem_unitary _ (hw s),
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu s))]
  exact hδ s

/-- The first order of the evolution in the difference of the generators. -/
private theorem norm_evolution_sub_sub_le (t : ℝ) :
    ‖W t - V t + Complex.I • (V t * ∫ s in (0 : ℝ)..t, star (V s) * (K' s - K s) * V s)‖ ≤
      (δ * |t|) ^ 2 := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0)
  have hu := hV.mem_unitary hK hM hs
  have hu' : ∀ s, ‖V s‖ ≤ ‖(1 : A)‖ := fun s ↦ by
    rw [← mul_one (V s), CStarRing.norm_mem_unitary_mul _ (hu s)]
  have hw' : ∀ s, ‖W s‖ ≤ ‖(1 : A)‖ := fun s ↦ by
    rw [← mul_one (W s), CStarRing.norm_mem_unitary_mul _ (hW.mem_unitary hK' hM' hs' s)]
  have hint : ∀ X : ℝ → A, Continuous X → (∀ s, ‖X s‖ ≤ ‖(1 : A)‖) →
      IntervalIntegrable (fun s ↦ star (V s) * (K' s - K s) * X s) volume 0 t := fun X hX hXn ↦
    intervalIntegrable_of_norm_le (u := fun _ ↦ δ * ‖(1 : A)‖)
      (aestronglyMeasurable_star_mul_mul hV.continuous hX (hK'.sub hK)) continuous_const
      (fun s ↦ by
        rw [mul_assoc, CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu s))]
        exact (norm_mul_le _ _).trans (mul_le_mul (hδ s) (hXn s) (norm_nonneg _) hδ0)) _ _
  have h1 : W t - V t + Complex.I • (V t * ∫ s in (0 : ℝ)..t, star (V s) * (K' s - K s) * V s) =
      V t * -(Complex.I • ∫ s in (0 : ℝ)..t, star (V s) * (K' s - K s) * (W s - V s)) := by
    have h2 := star_mul_sub_one_eq hK hM hs hK' hM' hs' hV hW hδ t
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_smul] at h2
    have h3 : W t - V t = V t * (star (V t) * W t - 1) := by
      rw [mul_sub, ← mul_assoc, (Unitary.mem_iff.mp (hu t)).2, one_mul, mul_one]
    simp only [mul_sub (star (V _) * (K' _ - K _))]
    rw [h3, h2, intervalIntegral.integral_sub (hint W hW.continuous hw') (hint V hV.continuous hu'),
      smul_sub, neg_sub, mul_sub, mul_neg, mul_smul_comm, mul_smul_comm]
    abel
  rw [h1, CStarRing.norm_mem_unitary_mul _ (hu t), norm_neg, norm_smul, Complex.norm_I, one_mul]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ * (δ * |t|))
    fun s hs1 ↦ ?_).trans_eq (by rw [sub_zero]; ring)
  rw [mul_assoc, CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu s))]
  refine (norm_mul_le _ _).trans (mul_le_mul (hδ s) ((norm_evolution_sub_le hK hM hs hK' hM'
    hs' hV hW hδ s).trans (mul_le_mul_of_nonneg_left ?_ hδ0)) (norm_nonneg _) hδ0)
  simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs1)

end Two

variable {K₀ K₁ : ℝ → A} {M : ℝ} (h0 : AEStronglyMeasurable K₀ volume)
  (h1 : AEStronglyMeasurable K₁ volume) (hM0 : ∀ s, ‖K₀ s‖ ≤ M) (hM1 : ∀ s, ‖K₁ s‖ ≤ M)
  (hs0 : ∀ s, IsSelfAdjoint (K₀ s)) (hs1 : ∀ s, IsSelfAdjoint (K₁ s))

private theorem lineMap_eq (r s : ℝ) :
    lineMap (K₀ s) (K₁ s) r = r • (K₁ s - K₀ s) + K₀ s := lineMap_apply_module' _ _ _

include h0 h1 in
private theorem aestronglyMeasurable_lineMap (r : ℝ) :
    AEStronglyMeasurable (fun s ↦ lineMap (K₀ s) (K₁ s) r) volume := by
  simp only [lineMap_eq]
  exact ((h1.sub h0).const_smul r).add h0

include hM0 hM1 in
private theorem norm_sub_le_two_mul (s : ℝ) : ‖K₁ s - K₀ s‖ ≤ 2 * M :=
  (norm_sub_le _ _).trans ((add_le_add (hM1 s) (hM0 s)).trans_eq (two_mul M).symm)

include hM0 hM1 in
private theorem norm_lineMap_le (r s : ℝ) :
    ‖lineMap (K₀ s) (K₁ s) r‖ ≤ |r| * (2 * M) + M := by
  rw [lineMap_eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hM0 s))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_two_mul hM0 hM1 s) (abs_nonneg r)

include hs0 hs1 in
private theorem isSelfAdjoint_lineMap (r s : ℝ) : IsSelfAdjoint (lineMap (K₀ s) (K₁ s) r) := by
  rw [lineMap_eq]
  exact ((IsSelfAdjoint.all r).smul ((hs1 s).sub (hs0 s))).add (hs0 s)

include h0 h1 hM0 hM1 hs0 hs1

/-- **The derivative of the evolution with respect to a parameter of the generator**: if `V_r` is
the evolution of `(1 - r) K₀ + r K₁`, then
`d/dr V_r(t) = -i V_r(t) ∫₀ᵗ V_r(s)* (K₁(s) - K₀(s)) V_r(s) ds`. -/
theorem hasDerivAt_evolution {V : ℝ → ℝ → A}
    (hV : ∀ r, IsEvolution (fun s ↦ lineMap (K₀ s) (K₁ s) r) (V r)) (r t : ℝ) :
    HasDerivAt (fun r ↦ V r t) (-(Complex.I • (V r t *
      ∫ s in (0 : ℝ)..t, star (V r s) * (K₁ s - K₀ s) * V r s))) r := by
  have hb : ∀ r', ‖V r' t - V r t - (r' - r) • -(Complex.I • (V r t *
      ∫ s in (0 : ℝ)..t, star (V r s) * (K₁ s - K₀ s) * V r s))‖ ≤
      (2 * M * |t|) ^ 2 * ‖(r' - r) ^ 2‖ := fun r' ↦ by
    have hd : ∀ s, lineMap (K₀ s) (K₁ s) r' - lineMap (K₀ s) (K₁ s) r =
        (r' - r) • (K₁ s - K₀ s) := fun s ↦ by
      rw [lineMap_eq, lineMap_eq, add_sub_add_right_eq_sub, ← sub_smul]
    have h2 := norm_evolution_sub_sub_le (δ := |r' - r| * (2 * M))
      (aestronglyMeasurable_lineMap h0 h1 r) (norm_lineMap_le hM0 hM1 r)
      (isSelfAdjoint_lineMap hs0 hs1 r) (aestronglyMeasurable_lineMap h0 h1 r')
      (norm_lineMap_le hM0 hM1 r') (isSelfAdjoint_lineMap hs0 hs1 r') (hV r) (hV r')
      (fun s ↦ by
        rw [hd, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_sub_le_two_mul hM0 hM1 s) (abs_nonneg _)) t
    simp only [hd, mul_smul_comm, smul_mul_assoc, intervalIntegral.integral_smul] at h2
    rw [smul_neg, sub_neg_eq_add, smul_comm (r' - r)]
    refine h2.trans_eq ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (r' - r)]
    ring
  rw [hasDerivAt_iff_isLittleO]
  refine (Asymptotics.IsBigO.of_bound _ (.of_forall hb)).trans_isLittleO ?_
  have h3 : (fun x : ℝ ↦ x ^ 2) =o[nhds 0] fun x ↦ x := by
    simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) one_lt_two
  exact h3.comp_tendsto (by simpa using (continuous_sub_right r).tendsto r)

omit hs0 hs1 in
/-- The primitive `G` of the difference of the generators. -/
private theorem primitive_facts :
    LocallyLipschitz (fun t ↦ ∫ s in (0 : ℝ)..t, (K₁ s - K₀ s)) ∧
      ∀ᵐ t, HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, (K₁ s - K₀ s)) (K₁ t - K₀ t) t := by
  have h2 := norm_sub_le_two_mul hM0 hM1
  refine ⟨locallyLipschitz_integral (h1.sub h0) continuous_const h2 0, ?_⟩
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral
    (locallyIntegrable_of_norm_le (h1.sub h0) continuous_const h2)] with t ht
  exact ht 0

/-- **Integration by parts**: if `∫₀ᵗ (K₁ - K₀) = 0`, the first-order term is a commutator with the
primitive `G` of `K₁ - K₀`. -/
private theorem integral_star_mul_mul_eq {V : ℝ → A} {r : ℝ}
    (hV : IsEvolution (fun s ↦ lineMap (K₀ s) (K₁ s) r) V) {t : ℝ}
    (hG : ∫ s in (0 : ℝ)..t, (K₁ s - K₀ s) = 0) :
    ∫ s in (0 : ℝ)..t, star (V s) * (K₁ s - K₀ s) * V s = -(Complex.I • ∫ s in (0 : ℝ)..t,
        star (V s) * ⁅lineMap (K₀ s) (K₁ s) r, ∫ u in (0 : ℝ)..s, (K₁ u - K₀ u)⁆ * V s) := by
  have hm := aestronglyMeasurable_lineMap h0 h1 r
  have hn := norm_lineMap_le hM0 hM1 r
  have hs := isSelfAdjoint_lineMap hs0 hs1 r
  have hu := hV.mem_unitary hm hn hs
  have hVl := hV.locallyLipschitz hm hn
  obtain ⟨hGl, hGd⟩ := primitive_facts h0 h1 hM0 hM1
  set G : ℝ → A := fun t ↦ ∫ s in (0 : ℝ)..t, (K₁ s - K₀ s)
  have hGc := hGl.continuous
  have hD : AEStronglyMeasurable (fun s ↦ K₁ s - K₀ s) volume := h1.sub h0
  have hnorm : ∀ s X, ‖star (V s) * X * V s‖ = ‖X‖ := fun s X ↦ by
    rw [CStarRing.norm_mul_mem_unitary _ (hu s),
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu s))]
  have hcm : AEStronglyMeasurable (fun s ↦ ⁅lineMap (K₀ s) (K₁ s) r, G s⁆) volume :=
    (hm.mul hGc.aestronglyMeasurable).sub (hGc.aestronglyMeasurable.mul hm)
  have hcn : ∀ s, ‖⁅lineMap (K₀ s) (K₁ s) r, G s⁆‖ ≤ 2 * ((|r| * (2 * M) + M) * ‖G s‖) :=
    fun s ↦ by
      rw [Ring.lie_def]
      have h2 := mul_le_mul_of_nonneg_right (hn s) (norm_nonneg (G s))
      linarith [norm_sub_le (lineMap (K₀ s) (K₁ s) r * G s) (G s * lineMap (K₀ s) (K₁ s) r),
        norm_mul_le (lineMap (K₀ s) (K₁ s) r) (G s), norm_mul_le (G s) (lineMap (K₀ s) (K₁ s) r),
        mul_comm ‖G s‖ ‖lineMap (K₀ s) (K₁ s) r‖]
  have hm1 := aestronglyMeasurable_star_mul_mul hV.continuous hV.continuous hD
  have hm2 := aestronglyMeasurable_star_mul_mul hV.continuous hV.continuous hcm
  have hu1 : Continuous fun _ : ℝ ↦ 2 * M := continuous_const
  have hu2 : Continuous fun s ↦ 2 * ((|r| * (2 * M) + M) * ‖G s‖) := by fun_prop
  have hb1 : ∀ s, ‖star (V s) * (K₁ s - K₀ s) * V s‖ ≤ 2 * M := fun s ↦
    (hnorm s _).trans_le (norm_sub_le_two_mul hM0 hM1 s)
  have hb2 : ∀ s, ‖Complex.I • (star (V s) * ⁅lineMap (K₀ s) (K₁ s) r, G s⁆ * V s)‖ ≤
      2 * ((|r| * (2 * M) + M) * ‖G s‖) := fun s ↦ by
    rw [norm_smul, Complex.norm_I, one_mul, hnorm]
    exact hcn s
  have hi2 : IntervalIntegrable
      (fun s ↦ Complex.I • (star (V s) * ⁅lineMap (K₀ s) (K₁ s) r, G s⁆ * V s)) volume 0 t :=
    intervalIntegrable_of_norm_le (hm2.const_smul Complex.I) hu2 hb2 _ _
  have key := sub_eq_integral_of_ae_hasDerivAt
    (f := fun s ↦ star (V s) * G s * V s)
    (g := fun s ↦ star (V s) * (K₁ s - K₀ s) * V s +
      Complex.I • (star (V s) * ⁅lineMap (K₀ s) (K₁ s) r, G s⁆ * V s))
    (((star_isometry.lipschitzWith.locallyLipschitz.comp hVl).mul_of_normedRing
      hGl).mul_of_normedRing hVl) (hm1.add (hm2.const_smul Complex.I)) (hu1.add hu2)
    (fun s ↦ (norm_add_le _ _).trans (add_le_add (hb1 s) (hb2 s))) ?_ 0 t
  · have h2 : G t = 0 := hG
    have h3 : G 0 = 0 := intervalIntegral.integral_same
    rw [h2, h3, intervalIntegral.integral_add (intervalIntegrable_of_norm_le hm1 hu1 hb1 _ _)
      hi2,
      intervalIntegral.integral_smul] at key
    simp only [mul_zero, zero_mul, sub_zero] at key
    exact eq_neg_of_add_eq_zero_left key.symm
  · filter_upwards [hV.ae_hasDerivAt hm hn, hGd] with s h2 h3
    refine ((h2.star.fun_mul h3).fun_mul h2).congr_deriv ?_
    rw [star_neg, star_smul, star_mul, (hs s).star_eq, Complex.star_def, Complex.conj_I,
      Ring.lie_def]
    simp only [neg_smul, neg_neg, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_assoc,
      mul_neg, smul_sub, add_mul]
    abel

omit h0 h1 hM0 hM1 in
private theorem isSelfAdjoint_primitive (s : ℝ) :
    IsSelfAdjoint (∫ u in (0 : ℝ)..s, (K₁ u - K₀ u)) := by
  rw [isSelfAdjoint_iff, star_intervalIntegral]
  simp only [star_sub, (hs0 _).star_eq, (hs1 _).star_eq]

variable {V₀ V₁ : ℝ → A} (hV₀ : IsEvolution K₀ V₀) (hV₁ : IsEvolution K₁ V₁) {t : ℝ} (ht : 0 ≤ t)
  (hG : ∫ s in (0 : ℝ)..t, (K₁ s - K₀ s) = 0) {b : ℝ → ℝ} (hb : IntervalIntegrable b volume 0 t)
include hV₀ hV₁ ht hG hb

omit ht hb in
/-- The evolutions `V_r` of the generators between `K₀` and `K₁`, and their derivatives with respect
to `r`: `d/dr V_r(t) = -V_r(t) P_r` with the skew `P_r = ∫₀ᵗ V_r* [K_r, G] V_r`. -/
private theorem exists_family : ∃ V : ℝ → ℝ → A,
    (∀ r, IsEvolution (fun s ↦ lineMap (K₀ s) (K₁ s) r) (V r)) ∧ V 0 = V₀ ∧ V 1 = V₁ ∧
    (∀ r s, V r s ∈ unitary A) ∧ ∀ r,
      IntervalIntegrable (fun s ↦ star (V r s) *
        ⁅lineMap (K₀ s) (K₁ s) r, ∫ u in (0 : ℝ)..s, (K₁ u - K₀ u)⁆ * V r s) volume 0 t ∧
      star (∫ s in (0 : ℝ)..t, star (V r s) *
        ⁅lineMap (K₀ s) (K₁ s) r, ∫ u in (0 : ℝ)..s, (K₁ u - K₀ u)⁆ * V r s) =
        -∫ s in (0 : ℝ)..t, star (V r s) *
          ⁅lineMap (K₀ s) (K₁ s) r, ∫ u in (0 : ℝ)..s, (K₁ u - K₀ u)⁆ * V r s ∧
      HasDerivAt (fun r ↦ V r t) (-(V r t * ∫ s in (0 : ℝ)..t, star (V r s) *
        ⁅lineMap (K₀ s) (K₁ s) r, ∫ u in (0 : ℝ)..s, (K₁ u - K₀ u)⁆ * V r s)) r := by
  choose V hV using fun r ↦ exists_isEvolution (aestronglyMeasurable_lineMap h0 h1 r)
    (norm_lineMap_le hM0 hM1 r)
  have hu := fun r ↦ (hV r).mem_unitary (aestronglyMeasurable_lineMap h0 h1 r)
    (norm_lineMap_le hM0 hM1 r) (isSelfAdjoint_lineMap hs0 hs1 r)
  have hsaG := isSelfAdjoint_primitive hs0 hs1
  obtain ⟨hGl, -⟩ := primitive_facts h0 h1 hM0 hM1
  set G : ℝ → A := fun t ↦ ∫ s in (0 : ℝ)..t, (K₁ s - K₀ s) with hGdef
  have hGc := hGl.continuous
  refine ⟨V, hV, (by simpa using hV 0 : IsEvolution K₀ (V 0)).unique h0 hM0 hs0 hV₀,
    (by simpa using hV 1 : IsEvolution K₁ (V 1)).unique h1 hM1 hs1 hV₁, hu,
    fun r ↦ ⟨?_, ?_, ?_⟩⟩
  · have hm := aestronglyMeasurable_lineMap h0 h1 r
    have hn := norm_lineMap_le hM0 hM1 r
    refine intervalIntegrable_of_norm_le (u := fun s ↦ 2 * ((|r| * (2 * M) + M) * ‖G s‖))
      (aestronglyMeasurable_star_mul_mul (hV r).continuous (hV r).continuous
        ((hm.mul hGc.aestronglyMeasurable).sub (hGc.aestronglyMeasurable.mul hm)))
      (by fun_prop) (fun s ↦ ?_) _ _
    rw [CStarRing.norm_mul_mem_unitary _ (hu r s),
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu r s))]
    change ‖lineMap (K₀ s) (K₁ s) r * G s - G s * lineMap (K₀ s) (K₁ s) r‖ ≤ _
    have h2 := mul_le_mul_of_nonneg_right (hn s) (norm_nonneg (G s))
    linarith [norm_sub_le (lineMap (K₀ s) (K₁ s) r * G s) (G s * lineMap (K₀ s) (K₁ s) r),
      norm_mul_le (lineMap (K₀ s) (K₁ s) r) (G s), norm_mul_le (G s) (lineMap (K₀ s) (K₁ s) r),
      mul_comm ‖G s‖ ‖lineMap (K₀ s) (K₁ s) r‖]
  · rw [star_intervalIntegral]
    have h2 : ∀ v k g : A, star k = k → star g = g →
        star (star v * ⁅k, g⁆ * v) = -(star v * ⁅k, g⁆ * v) := fun v k g hk hg ↦ by
      rw [star_mul, star_mul, star_star, Ring.lie_def, star_sub, star_mul, star_mul, hk, hg]
      noncomm_ring
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦
      h2 _ _ _ (isSelfAdjoint_lineMap hs0 hs1 r s).star_eq (hsaG s).star_eq
  · refine (hasDerivAt_evolution h0 h1 hM0 hM1 hs0 hs1 hV r t).congr_deriv ?_
    rw [integral_star_mul_mul_eq h0 h1 hM0 hM1 hs0 hs1 (hV r) hG, mul_neg, mul_smul_comm, smul_neg,
      smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

/-- **Two generators with the same integral over `[0, t]`, under a linear map.** Let
`G(s) = ∫₀ˢ (K₁ - K₀)`, with `G(t) = 0`, and let `L` be linear and bounded, for example the
evaluation at a vector. If `‖L(V(t) V(s)* [K_r(s), G(s)] V(s))‖ ≤ b(s)` for `0 ≤ r ≤ 1`,
`K_r = (1 - r) K₀ + r K₁` and the evolution `V` of `K_r`, then `‖L(V₁(t)) - L(V₀(t))‖ ≤ ∫₀ᵗ b`. -/
theorem norm_apply_evolution_sub_le_of_primitive {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (L : A →L[ℝ] F)
    (hC : ∀ r ∈ Icc (0 : ℝ) 1, ∀ V, IsEvolution (fun s ↦ lineMap (K₀ s) (K₁ s) r) V →
      ∀ s ∈ Ioc 0 t, ‖L (V t * (star (V s) *
        ⁅lineMap (K₀ s) (K₁ s) r, ∫ u in (0 : ℝ)..s, (K₁ u - K₀ u)⁆ * V s))‖ ≤ b s) :
    ‖L (V₁ t) - L (V₀ t)‖ ≤ ∫ s in (0 : ℝ)..t, b s := by
  obtain ⟨V, hV, e0, e1, -, hd⟩ := exists_family h0 h1 hM0 hM1 hs0 hs1 hV₀ hV₁ hG
  have key := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := ∫ s in (0 : ℝ)..t, b s)
    (fun r _ ↦ (L.hasFDerivAt.comp_hasDerivAt r (hd r).2.2).hasDerivWithinAt)
    (fun r hr ↦ ?_) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  · simpa [e0, e1] using key
  · have h3 := (L.comp (ContinuousLinearMap.mul ℝ A (V r t))).intervalIntegral_comp_comm (hd r).1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply'] at h3
    rw [map_neg, norm_neg, ← h3]
    exact intervalIntegral.norm_integral_le_of_norm_le ht
      (.of_forall fun s hs ↦ hC r hr _ (hV r) s hs) hb

/-- **Two generators with the same integral over `[0, t]`.** Let `G(s) = ∫₀ˢ (K₁ - K₀)`, with
`G(t) = 0`. If `‖[(1 - r) K₀(s) + r K₁(s), G(s)]‖ ≤ b(s)` for `0 ≤ r ≤ 1`, then
`‖V₁(t) - V₀(t)‖ ≤ ∫₀ᵗ b`. -/
theorem norm_evolution_sub_le_of_primitive
    (hC : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc 0 t,
      ‖⁅lineMap (K₀ s) (K₁ s) r, ∫ u in (0 : ℝ)..s, (K₁ u - K₀ u)⁆‖ ≤ b s) :
    ‖V₁ t - V₀ t‖ ≤ ∫ s in (0 : ℝ)..t, b s := by
  refine norm_apply_evolution_sub_le_of_primitive h0 h1 hM0 hM1 hs0 hs1 hV₀ hV₁ ht hG hb
    (.id ℝ A) fun r hr V hV s hs ↦ ?_
  have hu := hV.mem_unitary (aestronglyMeasurable_lineMap h0 h1 r)
    (norm_lineMap_le hM0 hM1 r) (isSelfAdjoint_lineMap hs0 hs1 r)
  rw [ContinuousLinearMap.id_apply, CStarRing.norm_mem_unitary_mul _ (hu t),
    CStarRing.norm_mul_mem_unitary _ (hu s),
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu s))]
  exact hC r hr s hs

/-- **Two generators with the same integral over `[0, t]`, on one element.** Let
`G(s) = ∫₀ˢ (K₁ - K₀)`, with `G(t) = 0`. If
`‖[[K_r(s), G(s)], V(s) X V(s)*]‖ ≤ b(s)` for `0 ≤ r ≤ 1`, `K_r = (1 - r) K₀ + r K₁` and the
evolution `V` of `K_r`, then `‖V₁(t) X V₁(t)* - V₀(t) X V₀(t)*‖ ≤ ∫₀ᵗ b`. For generators that are
sums of local terms only the terms near `X` contribute. -/
theorem norm_conj_evolution_sub_le_of_primitive (X : A)
    (hC : ∀ r ∈ Icc (0 : ℝ) 1, ∀ V, IsEvolution (fun s ↦ lineMap (K₀ s) (K₁ s) r) V →
      ∀ s ∈ Ioc 0 t, ‖⁅⁅lineMap (K₀ s) (K₁ s) r, ∫ u in (0 : ℝ)..s, (K₁ u - K₀ u)⁆,
        V s * X * star (V s)⁆‖ ≤ b s) :
    ‖V₁ t * X * star (V₁ t) - V₀ t * X * star (V₀ t)‖ ≤ ∫ s in (0 : ℝ)..t, b s := by
  obtain ⟨V, hV, e0, e1, hu, hd⟩ := exists_family h0 h1 hM0 hM1 hs0 hs1 hV₀ hV₁ hG
  have key := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := ∫ s in (0 : ℝ)..t, b s)
    (fun r _ ↦ (((hd r).2.2.mul_const X).fun_mul (hd r).2.2.star).hasDerivWithinAt)
    (fun r hr ↦ ?_) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  · simpa [e0, e1] using key
  · have h2 : ∀ v P : A, star P = -P → -(v * P) * X * star v + v * X * star (-(v * P)) =
        -(v * (P * X - X * P) * star v) := fun v P hP ↦ by
      rw [star_neg, star_mul, hP]
      noncomm_ring
    have h3 := (((ContinuousLinearMap.mul ℝ A).flip X) -
      ContinuousLinearMap.mul ℝ A X).intervalIntegral_comp_comm (hd r).1
    simp only [_root_.sub_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply'] at h3
    rw [h2 _ _ (hd r).2.1, norm_neg, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (hu r t)),
      CStarRing.norm_mem_unitary_mul _ (hu r t), ← h3]
    refine intervalIntegral.norm_integral_le_of_norm_le ht (.of_forall fun s hs ↦ ?_) hb
    rw [star_mul_mul_commutator (hu r s), CStarRing.norm_mul_mem_unitary _ (hu r s),
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu r s))]
    exact hC r hr _ (hV r) s hs

/-- **Two generators with the same integral over `[0, t]`, in the Heisenberg picture and under a
linear map**, for example the expectation in a state. Let `G(s) = ∫₀ˢ (K₁ - K₀)`, with `G(t) = 0`,
and `X(s) = V(s) V(t)* X V(t) V(s)*`. If `‖L(V(s)* [[K_r(s), G(s)], X(s)] V(s))‖ ≤ b(s)` for
`0 ≤ r ≤ 1`, `K_r = (1 - r) K₀ + r K₁` and the evolution `V` of `K_r`, then
`‖L(V₁(t)* X V₁(t)) - L(V₀(t)* X V₀(t))‖ ≤ ∫₀ᵗ b`. -/
theorem norm_apply_star_conj_evolution_sub_le_of_primitive {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (L : A →L[ℝ] F) (X : A)
    (hC : ∀ r ∈ Icc (0 : ℝ) 1, ∀ V, IsEvolution (fun s ↦ lineMap (K₀ s) (K₁ s) r) V →
      ∀ s ∈ Ioc 0 t, ‖L (star (V s) *
        ⁅⁅lineMap (K₀ s) (K₁ s) r, ∫ u in (0 : ℝ)..s, (K₁ u - K₀ u)⁆,
          V s * (star (V t) * X * V t) * star (V s)⁆ * V s)‖ ≤ b s) :
    ‖L (star (V₁ t) * X * V₁ t) - L (star (V₀ t) * X * V₀ t)‖ ≤ ∫ s in (0 : ℝ)..t, b s := by
  obtain ⟨V, hV, e0, e1, hu, hd⟩ := exists_family h0 h1 hM0 hM1 hs0 hs1 hV₀ hV₁ hG
  have key := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := ∫ s in (0 : ℝ)..t, b s)
    (fun r _ ↦ (L.hasFDerivAt.comp_hasDerivAt r
      (((hd r).2.2.star.mul_const X).fun_mul (hd r).2.2)).hasDerivWithinAt)
    (fun r hr ↦ ?_) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  · simpa [e0, e1] using key
  · have h2 : ∀ v P : A, star P = -P → star (-(v * P)) * X * v + star v * X * -(v * P) =
        P * (star v * X * v) - star v * X * v * P := fun v P hP ↦ by
      rw [star_neg, star_mul, hP]
      noncomm_ring
    have h3 := (L.comp (((ContinuousLinearMap.mul ℝ A).flip (star (V r t) * X * V r t)) -
      ContinuousLinearMap.mul ℝ A
        (star (V r t) * X * V r t))).intervalIntegral_comp_comm (hd r).1
    simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply'] at h3
    rw [h2 _ _ (hd r).2.1, ← h3]
    refine intervalIntegral.norm_integral_le_of_norm_le ht (.of_forall fun s hs ↦ ?_) hb
    rw [star_mul_mul_commutator (hu r s)]
    exact hC r hr _ (hV r) s hs

end Evolution

end ManyBody

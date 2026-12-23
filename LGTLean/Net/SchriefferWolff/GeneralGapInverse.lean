/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.AdjointSeries
import LGTLean.Net.SchriefferWolff.GapInverse
import LGTLean.Net.SchriefferWolff.GapKernel
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Topology.PartitionOfUnity

/-!
# The inverse of a commutator across a gap, for parts of the spectrum in general position

Let `H₀` be a self-adjoint element of a C*-algebra whose spectrum splits into two parts at
distance at least `Δ`, in any relative position; the parts may interlace. The commutator
`[H₀, ·]` is then invertible on the block-off-diagonal elements, with an inverse of norm at most
`12 / (π Δ) < 4 / Δ` (`ManyBody.exists_isGapInverse_of_hasSpectralGap`). With
`LGTLean.Net.SchriefferWolff.Perturbation` this gives the Schrieffer–Wolff expansion for the
spectral projection of any separated part of the spectrum.

The best constant for parts in general position is `π / (2 Δ)` (Bhatia, Davis and McIntosh), and
it is not reached here. When one part lies in a ball and the other outside the concentric ball of
radius larger by `Δ`, `ManyBody.exists_isGapInverse` gives `1 / Δ`.

With `τ_t(X) = exp(i t H₀) X exp(-i t H₀)` and the kernel `φ = ManyBody.gapKernel`, the inverse is
`L X = (3 i / 2) ∫ φ(t) ∫_0^{4 π t / Δ} τ_s(𝒪(X)) ds dt`. The commutator with `H₀` turns the inner
integral into `-i (τ_{4 π t / Δ} - 1)`, and the average `∫ φ(t) τ_{4 π t / Δ}(Y) dt` vanishes for
block-off-diagonal `Y` since the Fourier transform of `φ` vanishes on the energy differences. In
an infinite-dimensional algebra the last step replaces `exp(-i t H₀)` on one part of the spectrum
by finite sums `Σ_j exp(-i t y_j) u_j(H₀)` from a partition of unity.

The file states no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, `L0inv` (line 931), for the operator; Bhatia, Davis and McIntosh, Linear
Algebra Appl. 52 (1983) 45, for the method.

## Main results

* `ManyBody.exists_isGapInverse_of_hasSpectralGap` — the inverse and its norm.
-/

open MeasureTheory Set Real

namespace ManyBody

/-! ### The averaged primitive of a bounded one-parameter group -/

section Group

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

private theorem exists_averaged_primitive {a : B} (ha : ∀ s : ℝ, ‖NormedSpace.exp (s • a)‖ ≤ 1)
    {l : ℝ} (hl : 0 ≤ l) :
    ∃ K : B, ‖K‖ ≤ l * (2 / π ^ 2) ∧ Commute a K ∧
      K * a = (∫ t, gapKernel t • NormedSpace.exp ((l * t) • a)) - (2 / 3 : ℂ) • 1 := by
  set S : ℝ → B := fun T ↦ ∫ s in (0 : ℝ)..T, NormedSpace.exp (s • a) with hS
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • a))
      (NormedSpace.exp (s • a) * a) s := fun s ↦ hasDerivAt_exp_smul_const a s
  have hc : Continuous fun s : ℝ ↦ NormedSpace.exp (s • a) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt
  have hSc : Continuous S := intervalIntegral.continuous_primitive
    (fun x y ↦ hc.intervalIntegrable x y) 0
  have hSa : ∀ T, S T * a = NormedSpace.exp (T • a) - 1 := fun T ↦ by
    have h1 : S T * a = ∫ s in (0 : ℝ)..T, NormedSpace.exp (s • a) * a :=
      ((ContinuousLinearMap.mul ℂ B).flip a |>.intervalIntegral_comp_comm
        (hc.intervalIntegrable 0 T)).symm
    rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((hc.mul continuous_const).intervalIntegrable _ _), zero_smul, NormedSpace.exp_zero]
  have haS : ∀ T, a * S T = S T * a := fun T ↦ by
    have h1 : a * S T = ∫ s in (0 : ℝ)..T, a * NormedSpace.exp (s • a) :=
      ((ContinuousLinearMap.mul ℂ B) a |>.intervalIntegral_comp_comm
        (hc.intervalIntegrable 0 T)).symm
    rw [h1, hSa, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_exp_smul_const' a s)
      ((continuous_const.mul hc).intervalIntegrable _ _), zero_smul, NormedSpace.exp_zero]
  have hSn : ∀ T, ‖S T‖ ≤ |T| := fun T ↦ by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
      (f := fun s : ℝ ↦ NormedSpace.exp (s • a)) (C := 1) fun s _ ↦ ha s
    simpa using this
  have hbound : ∀ t, ‖gapKernel t • S (l * t)‖ ≤ l * (|t| * ‖gapKernel t‖) := fun t ↦ by
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (hSn _) (norm_nonneg _)).trans_eq ?_
    rw [abs_mul, abs_of_nonneg hl]
    ring
  have hcl : Continuous fun t : ℝ ↦ l * t := by fun_prop
  have hint : Integrable fun t ↦ gapKernel t • S (l * t) :=
    (integrable_abs_mul_norm_gapKernel.const_mul l).mono'
      (continuous_gapKernel.smul (hSc.comp hcl)).aestronglyMeasurable (.of_forall hbound)
  have hint2 : Integrable fun t ↦ gapKernel t • NormedSpace.exp ((l * t) • a) := by
    refine integrable_gapKernel.norm.mono'
      (continuous_gapKernel.smul (hc.comp hcl)).aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (ha _)
  refine ⟨∫ t, gapKernel t • S (l * t), ?_, ?_, ?_⟩
  · refine (norm_integral_le_of_norm_le (integrable_abs_mul_norm_gapKernel.const_mul l)
      (.of_forall hbound)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left integral_abs_mul_norm_gapKernel_le hl
  · have h1 : a * (∫ t, gapKernel t • S (l * t)) = ∫ t, a * (gapKernel t • S (l * t)) :=
      ((ContinuousLinearMap.mul ℂ B) a |>.integral_comp_comm hint).symm
    have h2 : (∫ t, gapKernel t • S (l * t)) * a = ∫ t, (gapKernel t • S (l * t)) * a :=
      ((ContinuousLinearMap.mul ℂ B).flip a |>.integral_comp_comm hint).symm
    rw [Commute, SemiconjBy, h1, h2]
    simp_rw [mul_smul_comm, smul_mul_assoc, haS]
  · have h1 : (∫ t, gapKernel t • S (l * t)) * a = ∫ t, (gapKernel t • S (l * t)) * a :=
      ((ContinuousLinearMap.mul ℂ B).flip a |>.integral_comp_comm hint).symm
    rw [h1]
    simp_rw [smul_mul_assoc, hSa, smul_sub]
    rw [integral_sub hint2 (integrable_gapKernel.smul_const _), integral_smul_const,
      integral_gapKernel]

end Group

/-! ### The average of the evolution across the gap -/

variable {A : Type*} [CStarAlgebra A] {H : A} {s : Set ℝ} {Δ : ℝ}

/-- `exp (i r H)` as a function of `H`. -/
private noncomputable def phase (H : A) (r : ℝ) : A :=
  cfc (fun z : ℂ ↦ Complex.exp (r * Complex.I * z)) H

private theorem continuousOn_phase (r : ℝ) (S : Set ℂ) :
    ContinuousOn (fun z : ℂ ↦ Complex.exp (r * Complex.I * z)) S :=
  Continuous.continuousOn (by fun_prop)

private theorem exists_real (hH : IsSelfAdjoint H) {z : ℂ} (hz : z ∈ spectrum ℂ H) :
    ∃ x ∈ spectrum ℝ H, (x : ℂ) = z :=
  ⟨z.re, by
    rw [← spectrum.algebraMap_mem_iff ℂ]
    rwa [Complex.coe_algebraMap, ← hH.mem_spectrum_eq_re hz], (hH.mem_spectrum_eq_re hz).symm⟩

private theorem phase_eq (hH : IsSelfAdjoint H) (r : ℝ) :
    phase H r = NormedSpace.exp (((r : ℂ) * Complex.I) • H) := by
  have := hH.isStarNormal
  have h1 : IsStarNormal (((r : ℂ) * Complex.I) • H) := by infer_instance
  rw [← CFC.complex_exp_eq_normedSpace_exp, phase,
    cfc_comp_const_mul ((r : ℂ) * Complex.I) Complex.exp H]

private theorem norm_phase_le (hH : IsSelfAdjoint H) (r : ℝ) : ‖phase H r‖ ≤ 1 := by
  have := hH.isStarNormal
  refine norm_cfc_le zero_le_one fun z hz ↦ ?_
  obtain ⟨x, -, rfl⟩ := exists_real hH hz
  rw [show (r : ℂ) * Complex.I * x = ((r * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- The indicator function of `s`, on the complex plane. -/
private noncomputable def ind (s : Set ℝ) (z : ℂ) : ℂ := (s.indicator (fun _ ↦ (1 : ℝ)) z.re : ℝ)

private theorem spectralProj_eq_ind (hH : IsSelfAdjoint H) (s : Set ℝ) :
    spectralProj s H = cfc (ind s) H := by
  rw [spectralProj, cfc_real_eq_complex _ hH]
  rfl

private theorem continuousOn_ind (hH : IsSelfAdjoint H) (h : HasSpectralGap H s Δ) (hΔ : 0 < Δ) :
    ContinuousOn (ind s) (spectrum ℂ H) := by
  refine Complex.continuous_ofReal.comp_continuousOn
    ((h.continuousOn hΔ).comp Complex.continuous_re.continuousOn fun z hz ↦ ?_)
  obtain ⟨x, hx, rfl⟩ := exists_real hH hz
  simpa using hx

/-- For a point `y` of the spectrum outside `s`, the average of the evolution relative to the
energy `y` vanishes on the spectral subspace of `s`. -/
private theorem spectralProj_mul_average (hH : IsSelfAdjoint H) (h : HasSpectralGap H s Δ)
    (hΔ : 0 < Δ) {y : ℝ} (hy : y ∈ spectrum ℝ H \ s) :
    spectralProj s H * ∫ t, (gapKernel t * Complex.exp (-(4 * π / Δ * t * y : ℝ) * Complex.I)) •
      phase H (4 * π / Δ * t) = 0 := by
  have := hH.isStarNormal
  have h1 : ∀ t : ℝ, (gapKernel t * Complex.exp (-(4 * π / Δ * t * y : ℝ) * Complex.I)) •
      phase H (4 * π / Δ * t) = cfc (fun z : ℂ ↦
        gapKernel t * Complex.exp (((4 * π / Δ * t : ℝ) : ℂ) * Complex.I * (z - y))) H := by
    intro t
    rw [phase, ← cfc_smul _ _ H (continuousOn_phase _ _)]
    refine cfc_congr fun z _ ↦ ?_
    simp only [smul_eq_mul]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [h1]
  have hcont : Continuous (Function.uncurry fun (t : ℝ) (z : ℂ) ↦
      gapKernel t * Complex.exp (((4 * π / Δ * t : ℝ) : ℂ) * Complex.I * (z - y))) := by
    have := continuous_gapKernel
    unfold Function.uncurry
    fun_prop
  have hnorm : ∀ t : ℝ, ∀ z ∈ spectrum ℂ H,
      ‖gapKernel t * Complex.exp (((4 * π / Δ * t : ℝ) : ℂ) * Complex.I * (z - y))‖ ≤
        ‖gapKernel t‖ := by
    intro t z hz
    obtain ⟨x, -, rfl⟩ := exists_real hH hz
    rw [norm_mul, show ((4 * π / Δ * t : ℝ) : ℂ) * Complex.I * (x - y) =
      ((4 * π / Δ * t * (x - y) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  set ψ : ℂ → ℂ := fun z ↦ ∫ t : ℝ,
    gapKernel t * Complex.exp (((4 * π / Δ * t : ℝ) : ℂ) * Complex.I * (z - y)) with hψ
  have hψc : ContinuousOn ψ (spectrum ℂ H) :=
    continuousOn_of_dominated (bound := fun t ↦ ‖gapKernel t‖)
      (fun z _ ↦ (hcont.comp (Continuous.prodMk_left z)).aestronglyMeasurable)
      (fun z hz ↦ .of_forall fun t ↦ hnorm t z hz) integrable_gapKernel.norm
      (.of_forall fun t ↦ (hcont.comp (Continuous.prodMk_right t)).continuousOn)
  have hψH : cfc ψ H = ∫ t : ℝ, cfc (fun z : ℂ ↦
      gapKernel t * Complex.exp (((4 * π / Δ * t : ℝ) : ℂ) * Complex.I * (z - y))) H :=
    cfc_integral _ (fun t ↦ ‖gapKernel t‖) H hcont.continuousOn
      (.of_forall fun t ↦ hnorm t) integrable_gapKernel.norm.hasFiniteIntegral
  have hzero : cfc (fun z ↦ ind s z * ψ z) H = 0 := by
    rw [← cfc_zero (R := ℂ) H]
    refine cfc_congr fun z hz ↦ ?_
    obtain ⟨x, hx, rfl⟩ := exists_real hH hz
    by_cases hxs : x ∈ s
    · have h2 : 2 ≤ |2 / Δ * (x - y)| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / Δ), div_mul_eq_mul_div, le_div_iff₀ hΔ]
        exact mul_le_mul_of_nonneg_left (h x ⟨hx, hxs⟩ y hy) zero_le_two
      have h3 := integral_gapKernel_mul_exp h2
      have h4 : ∫ t : ℝ, gapKernel t *
          Complex.exp (((4 * π / Δ * t : ℝ) : ℂ) * Complex.I * ((x : ℂ) - y)) = 0 := by
        rw [← h3]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        simp only
        congr 2
        push_cast
        ring
      exact mul_eq_zero_of_right _ h4
    · simp [ind, hxs]
  rw [← hψH, spectralProj_eq_ind hH, ← cfc_mul _ _ H (continuousOn_ind hH h hΔ) hψc, hzero]

/-- On the spectral subspace of `s`, the evolution is approximated by a finite sum of phases, up
to an error `|r| δ`. -/
private theorem exists_phase_approx (hH : IsSelfAdjoint H) (h : HasSpectralGap H s Δ)
    (hΔ : 0 < Δ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (y : Fin n → ℝ) (G : Fin n → A), (∀ j, y j ∈ spectrum ℝ H ∩ s) ∧
      ∀ r : ℝ, ‖phase H r * spectralProj s H -
        ∑ j, Complex.exp ((r * y j : ℝ) * Complex.I) • G j‖ ≤ |r| * δ := by
  have := hH.isStarNormal
  have hcl : IsCompact (spectrum ℝ H ∩ s) := by
    have hcpt : IsCompact (spectrum ℝ H) := spectrum.isCompact (𝕜 := ℝ) H
    have h1 : spectrum ℝ H ∩ s =
        spectrum ℝ H ∩ (s.indicator fun _ ↦ (1 : ℝ)) ⁻¹' {1} := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [h1]
    exact hcpt.of_isClosed_subset ((h.continuousOn hΔ).preimage_isClosed_of_isClosed
      hcpt.isClosed isClosed_singleton) inter_subset_left
  obtain ⟨T, hTs, hTc⟩ := hcl.elim_nhds_subcover (fun x ↦ Metric.ball x δ)
    fun x _ ↦ Metric.ball_mem_nhds x hδ
  set n := T.card
  set y : Fin n → ℝ := fun j ↦ (T.equivFin.symm j : ℝ) with hy
  obtain ⟨u, hu1, hu2, hu3, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (s := fun j ↦ Metric.ball (y j) δ) (fun _ ↦ Metric.isOpen_ball) hcl (fun x hx ↦ by
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hTc hx)
      exact mem_iUnion.mpr ⟨T.equivFin ⟨c, hc⟩, by simpa [hy] using hxc⟩)
  have hcu : ∀ j, ContinuousOn (fun z : ℂ ↦ ind s z * (u j z.re : ℝ)) (spectrum ℂ H) := fun j ↦
    (continuousOn_ind hH h hΔ).mul (Continuous.continuousOn (by fun_prop))
  refine ⟨n, y, fun j ↦ cfc (fun z : ℂ ↦ ind s z * (u j z.re : ℝ)) H,
    fun j ↦ hTs _ (T.equivFin.symm j).property, fun r ↦ ?_⟩
  have h1 : phase H r * spectralProj s H -
      ∑ j, Complex.exp ((r * y j : ℝ) * Complex.I) •
        cfc (fun z : ℂ ↦ ind s z * (u j z.re : ℝ)) H =
      cfc (fun z : ℂ ↦ Complex.exp (r * Complex.I * z) * ind s z -
        ∑ j, Complex.exp ((r * y j : ℝ) * Complex.I) * (ind s z * (u j z.re : ℝ))) H := by
    have h2 : ∀ j, ContinuousOn (fun z : ℂ ↦ Complex.exp ((r * y j : ℝ) * Complex.I) *
        (ind s z * (u j z.re : ℝ))) (spectrum ℂ H) := fun j ↦ continuousOn_const.mul (hcu j)
    have h3 := cfc_sub (fun z : ℂ ↦ Complex.exp (r * Complex.I * z) * ind s z)
      (fun z : ℂ ↦ ∑ j, Complex.exp ((r * y j : ℝ) * Complex.I) * (ind s z * (u j z.re : ℝ))) H
      ((continuousOn_phase r _).mul (continuousOn_ind hH h hΔ))
      (continuousOn_finsetSum _ fun j _ ↦ h2 j)
    have h4 := cfc_sum (fun (j : Fin n) (z : ℂ) ↦ Complex.exp ((r * y j : ℝ) * Complex.I) *
      (ind s z * (u j z.re : ℝ))) H Finset.univ (fun j _ ↦ h2 j)
    have h5 : (∑ j : Fin n, fun z : ℂ ↦ Complex.exp ((r * y j : ℝ) * Complex.I) *
        (ind s z * (u j z.re : ℝ))) = fun z : ℂ ↦ ∑ j, Complex.exp ((r * y j : ℝ) * Complex.I) *
          (ind s z * (u j z.re : ℝ)) := by
      ext z
      rw [Finset.sum_apply]
    rw [h5] at h4
    rw [h3, h4, cfc_mul _ _ H (continuousOn_phase r _) (continuousOn_ind hH h hΔ),
      ← spectralProj_eq_ind hH]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cfc_const_mul _ _ H (hcu j)]
  rw [h1]
  refine norm_cfc_le (by positivity) fun z hz ↦ ?_
  obtain ⟨x, hx, rfl⟩ := exists_real hH hz
  by_cases hxs : x ∈ s
  · have hind : ind s x = 1 := by simp [ind, hxs]
    have hsum : ∑ j, ((u j x : ℝ) : ℂ) = 1 := by
      have := hu2 ⟨hx, hxs⟩
      simp only [Finset.sum_apply, Pi.one_apply] at this
      exact_mod_cast this
    have h2 : Complex.exp (r * Complex.I * x) * ind s x -
        ∑ j, Complex.exp ((r * y j : ℝ) * Complex.I) * (ind s x * (u j (x : ℂ).re : ℝ)) =
        ∑ j, ((u j x : ℝ) : ℂ) * (Complex.exp ((r * x : ℝ) * Complex.I) -
          Complex.exp ((r * y j : ℝ) * Complex.I)) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, hind, one_mul, mul_one]
      congr 1
      · congr 1
        push_cast
        ring
      · exact Finset.sum_congr rfl fun j _ ↦ by rw [one_mul, Complex.ofReal_re, mul_comm]
    rw [h2]
    have h3 : ∀ j, ‖((u j x : ℝ) : ℂ) * (Complex.exp ((r * x : ℝ) * Complex.I) -
        Complex.exp ((r * y j : ℝ) * Complex.I))‖ ≤ u j x * (|r| * δ) := by
      intro j
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hu3 j x).1]
      by_cases h0 : u j x = 0
      · simp [h0]
      · have h4 : x ∈ Metric.ball (y j) δ := hu1 j (subset_tsupport _ h0)
        refine mul_le_mul_of_nonneg_left ?_ (hu3 j x).1
        have h5 : Complex.exp ((r * x : ℝ) * Complex.I) - Complex.exp ((r * y j : ℝ) * Complex.I) =
            Complex.exp ((r * y j : ℝ) * Complex.I) *
              (Complex.exp (Complex.I * (r * (x - y j) : ℝ)) - 1) := by
          rw [mul_sub, ← Complex.exp_add, mul_one]
          congr 2
          push_cast
          ring
        rw [h5, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (Metric.mem_ball.mp h4).le (abs_nonneg r)
    refine (norm_sum_le_of_le _ fun j _ ↦ h3 j).trans_eq ?_
    rw [← Finset.sum_mul]
    have h4 : ∑ j, u j x = 1 := by exact_mod_cast hsum
    rw [h4, one_mul]
  · have hind : ind s x = 0 := by simp [ind, hxs]
    simp only [hind, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, norm_zero]
    positivity

private theorem continuous_phase (hH : IsSelfAdjoint H) : Continuous fun r : ℝ ↦ phase H r := by
  let _ := NormedAlgebra.restrictScalars ℚ ℂ A
  simp_rw [phase_eq hH]
  exact NormedSpace.exp_continuous.comp (by fun_prop)

private theorem average_term (hH : IsSelfAdjoint H) (h : HasSpectralGap H s Δ) (hΔ : 0 < Δ)
    (Y : A) {y : ℝ} (hy : y ∈ spectrum ℝ H ∩ sᶜ) (G : A) :
    Integrable (fun t ↦ gapKernel t • (spectralProj s H * phase H (4 * π / Δ * t) * Y *
      Complex.exp ((-(4 * π / Δ * t) * y : ℝ) * Complex.I) • G)) ∧
      ∫ t, gapKernel t • (spectralProj s H * phase H (4 * π / Δ * t) * Y *
        Complex.exp ((-(4 * π / Δ * t) * y : ℝ) * Complex.I) • G) = 0 := by
  have h1 : ∀ t, gapKernel t • (spectralProj s H * phase H (4 * π / Δ * t) * Y *
      Complex.exp ((-(4 * π / Δ * t) * y : ℝ) * Complex.I) • G) =
      spectralProj s H * ((gapKernel t * Complex.exp (-(4 * π / Δ * t * y : ℝ) * Complex.I)) •
        phase H (4 * π / Δ * t)) * (Y * G) := by
    intro t
    have h2 : ((-(4 * π / Δ * t) * y : ℝ) : ℂ) = -((4 * π / Δ * t * y : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h2, mul_smul_comm, smul_smul, mul_smul_comm, smul_mul_assoc, ← mul_assoc]
  simp_rw [h1]
  have h2 : Integrable fun t : ℝ ↦ (gapKernel t *
      Complex.exp (-(4 * π / Δ * t * y : ℝ) * Complex.I)) • phase H (4 * π / Δ * t) := by
    refine integrable_gapKernel.norm.mono' ?_ (.of_forall fun t ↦ ?_)
    · have h3 : Continuous fun t : ℝ ↦ phase H (4 * π / Δ * t) :=
        (continuous_phase hH).comp (by fun_prop)
      exact ((continuous_gapKernel.mul (by fun_prop)).smul h3).aestronglyMeasurable
    · rw [norm_smul, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_phase_le hH _)
  set F : A →L[ℂ] A := ContinuousLinearMap.mulLeftRight ℂ A (spectralProj s H) (Y * G)
  have h3 := F.integral_comp_comm h2
  have h4 : F (∫ t, (gapKernel t * Complex.exp (-(4 * π / Δ * t * y : ℝ) * Complex.I)) •
      phase H (4 * π / Δ * t)) = 0 := by
    rw [ContinuousLinearMap.mulLeftRight_apply,
      spectralProj_mul_average hH h hΔ ⟨hy.1, hy.2⟩, zero_mul]
  exact ⟨F.integrable_comp h2, h3.trans h4⟩

/-- The average of the evolution of `Y` has no matrix elements from `sᶜ` to `s`. -/
private theorem average_corner (hH : IsSelfAdjoint H) (h : HasSpectralGap H s Δ) (hΔ : 0 < Δ)
    (Y : A) :
    ∫ t, gapKernel t • (spectralProj s H * phase H (4 * π / Δ * t) * Y *
      (phase H (-(4 * π / Δ * t)) * spectralProj sᶜ H)) = 0 := by
  have := hH.isStarNormal
  set l := 4 * π / Δ with hl
  have hl0 : 0 < l := by positivity
  have hp := isStarProjection_spectralProj h hΔ
  have hpc := continuous_phase hH
  have hEn : ∀ t, ‖spectralProj s H * phase H (l * t)‖ ≤ 1 := fun t ↦
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hp.norm_le).trans
      (norm_phase_le hH _))
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]
  set M := ∫ t, |t| * ‖gapKernel t‖ with hM
  have hM0 : 0 ≤ M := integral_nonneg fun t ↦ mul_nonneg (abs_nonneg t) (norm_nonneg _)
  set δ := ε / (‖Y‖ * l * M + 1) with hδ
  have hden : 0 < ‖Y‖ * l * M + 1 := by positivity
  obtain ⟨n, y, G, hy, hG⟩ := exists_phase_approx hH h.compl hΔ (div_pos hε hden : 0 < δ)
  -- the approximants average to zero
  have hterm := fun j ↦ average_term hH h hΔ Y (hy j) (G j)
  rw [← hl] at hterm
  set W : ℝ → A := fun t ↦ gapKernel t • (spectralProj s H * phase H (l * t) * Y *
    (phase H (-(l * t)) * spectralProj sᶜ H))
  set W' : ℝ → A := fun t ↦ ∑ j, gapKernel t • (spectralProj s H * phase H (l * t) * Y *
    Complex.exp ((-(l * t) * y j : ℝ) * Complex.I) • G j)
  have hW' : ∫ t, W' t = 0 := by
    rw [integral_finsetSum _ fun j _ ↦ (hterm j).1]
    exact Finset.sum_eq_zero fun j _ ↦ (hterm j).2
  have hW'i : Integrable W' := integrable_finsetSum _ fun j _ ↦ (hterm j).1
  have hbound : ∀ t, ‖W t - W' t‖ ≤ ‖Y‖ * l * δ * (|t| * ‖gapKernel t‖) := by
    intro t
    have h1 : W t - W' t = gapKernel t • (spectralProj s H * phase H (l * t) * Y *
        (phase H (-(l * t)) * spectralProj sᶜ H -
          ∑ j, Complex.exp ((-(l * t) * y j : ℝ) * Complex.I) • G j)) := by
      rw [mul_sub, smul_sub, Finset.mul_sum, Finset.smul_sum]
    rw [h1, norm_smul]
    have h2 := hG (-(l * t))
    rw [abs_neg, abs_mul, abs_of_pos hl0] at h2
    have h3 : ‖spectralProj s H * phase H (l * t) * Y‖ ≤ ‖Y‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hEn t))
    calc _ ≤ ‖gapKernel t‖ * (‖Y‖ * (l * |t| * δ)) := by
          refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
          exact mul_le_mul h3 h2 (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  have hWc : Continuous W := by
    have h3 : Continuous fun t : ℝ ↦ phase H (l * t) := hpc.comp (by fun_prop)
    have h4 : Continuous fun t : ℝ ↦ phase H (-(l * t)) := hpc.comp (by fun_prop)
    exact continuous_gapKernel.smul (((continuous_const.mul h3).mul continuous_const).mul
      (h4.mul continuous_const))
  have hdi : Integrable fun t ↦ W t - W' t :=
    (integrable_abs_mul_norm_gapKernel.const_mul (‖Y‖ * l * δ)).mono'
      (hWc.aestronglyMeasurable.sub hW'i.aestronglyMeasurable) (.of_forall hbound)
  have hWi : Integrable W := (hdi.add hW'i).congr (.of_forall fun t ↦ sub_add_cancel _ _)
  have h1 : ∫ t, W t = ∫ t, (W t - W' t) := by rw [integral_sub hWi hW'i, hW', sub_zero]
  rw [h1]
  refine (norm_integral_le_of_norm_le
    (integrable_abs_mul_norm_gapKernel.const_mul (‖Y‖ * l * δ)) (.of_forall hbound)).trans ?_
  rw [integral_const_mul, ← hM, hδ]
  have h2 : ‖Y‖ * l * (ε / (‖Y‖ * l * M + 1)) * M = ε * (‖Y‖ * l * M / (‖Y‖ * l * M + 1)) := by
    ring
  rw [h2]
  exact mul_le_of_le_one_right hε.le ((div_le_one hden).mpr (by linarith))

/-! ### Existence -/

/-- **The inverse of the commutator across a gap, for parts of the spectrum in general position.**
If the points of the spectrum of the self-adjoint element `H₀` in `s` have distance at least `Δ`
from the others, then `[H₀, ·]` has on the block-off-diagonal elements an inverse of norm at most
`12 / (π Δ)`. The optimal constant is `π / (2 Δ)`. Source: arXiv:1105.0675, `L0inv`, line 931,
which states no bound. -/
theorem exists_isGapInverse_of_hasSpectralGap {H₀ : A} (hΔ : 0 < Δ) (hH : IsSelfAdjoint H₀)
    (h : HasSpectralGap H₀ s Δ) :
    ∃ L : A →L[ℂ] A, IsGapInverse (spectralProj s H₀) H₀ (12 / (π * Δ)) L := by
  set p := spectralProj s H₀ with hpdef
  have hp : IsStarProjection p := isStarProjection_spectralProj h hΔ
  have hpc : Commute p H₀ := commute_spectralProj s H₀
  set l := 4 * π / Δ with hl
  have hl0 : 0 < l := by positivity
  set a : A →L[ℂ] A := Complex.I • adMap H₀
  have hexp : ∀ (r : ℝ) (Y : A), NormedSpace.exp (r • a) Y = phase H₀ r * Y * phase H₀ (-r) := by
    intro r Y
    have h1 : r • a = adMap (((r : ℂ) * Complex.I) • H₀) := by
      ext Z
      change r • (Complex.I • ⁅H₀, Z⁆) = ⁅((r : ℂ) * Complex.I) • H₀, Z⁆
      rw [Ring.lie_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, ← smul_sub, mul_smul,
        Complex.coe_smul]
    rw [h1, exp_adMap_apply, phase_eq hH, phase_eq hH, Complex.ofReal_neg, neg_mul, neg_smul]
  have hnorm : ∀ r : ℝ, ‖NormedSpace.exp (r • a)‖ ≤ 1 := fun r ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Y ↦ by
      rw [hexp, one_mul]
      refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (norm_phase_le hH _)).trans ((norm_mul_le _ _).trans ?_))
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_phase_le hH _)
  obtain ⟨K, hKn, hKc, hK⟩ := exists_averaged_primitive hnorm hl0.le
  have hint : Integrable fun t : ℝ ↦ gapKernel t • NormedSpace.exp ((l * t) • a) := by
    have hc : Continuous fun r : ℝ ↦ NormedSpace.exp (r • a) :=
      continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_exp_smul_const a r).continuousAt
    refine integrable_gapKernel.norm.mono' (continuous_gapKernel.smul
      (hc.comp (by fun_prop : Continuous fun t : ℝ ↦ l * t))).aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hnorm _)
  -- the average vanishes on block-off-diagonal elements
  have hav : ∀ Y, IsOffDiag p Y →
      (∫ t, gapKernel t • NormedSpace.exp ((l * t) • a)) Y = 0 := by
    intro Y hY
    have hph : ∀ r, Commute p (phase H₀ r) := fun r ↦ by
      rw [hpdef, spectralProj_eq_ind hH]
      exact cfc_commute_cfc _ _ H₀
    have h1 : spectralProj sᶜ H₀ = 1 - p := spectralProj_compl hH h hΔ
    have hq : ∀ r, Commute (1 - p) (phase H₀ r) := fun r ↦ (Commute.one_left _).sub_left (hph r)
    have h2 : ∀ (r : ℝ) (e f : A), (∀ r, Commute e (phase H₀ r)) → (∀ r, Commute f (phase H₀ r)) →
        e * phase H₀ r * Y * (phase H₀ (-r) * f) = phase H₀ r * (e * Y * f) * phase H₀ (-r) := by
      intro r e f he hf
      rw [(he r).eq, ← (hf (-r)).eq]
      noncomm_ring
    have h3 := average_corner hH h hΔ Y
    have h4 := average_corner hH h.compl hΔ Y
    rw [compl_compl, h1] at h4
    rw [h1] at h3
    simp_rw [← hpdef, ← hl, h2 _ p (1 - p) hph hq, ← hexp] at h3
    simp_rw [← hpdef, ← hl, h2 _ (1 - p) p hq hph, ← hexp] at h4
    have h5 : ∀ Z, (∫ t, gapKernel t • NormedSpace.exp ((l * t) • a)) Z =
        ∫ t, gapKernel t • NormedSpace.exp ((l * t) • a) Z :=
      fun Z ↦ ContinuousLinearMap.integral_apply hint Z
    rw [← hY.offDiag_eq hp.isIdempotentElem, offDiag, map_add, h5, h5, h3, h4, add_zero]
  -- the projection onto the block-off-diagonal elements
  set O : A →L[ℂ] A := ContinuousLinearMap.mulLeftRight ℂ A p (1 - p) +
    ContinuousLinearMap.mulLeftRight ℂ A (1 - p) p
  have hoff := isOffDiag_offDiag (p := p) hp.isIdempotentElem
  have hax : ∀ Y, a Y = Complex.I • ⁅H₀, Y⁆ := fun _ ↦ rfl
  -- `K a = -(2 / 3)` on block-off-diagonal elements
  have hKa : ∀ Y, IsOffDiag p Y → K (a Y) = -((2 / 3 : ℂ) • Y) := fun Y hY ↦ by
    have h1 := congrArg (fun T : A →L[ℂ] A ↦ T Y) hK
    change K (a Y) = (∫ t, gapKernel t • NormedSpace.exp ((l * t) • a)) Y - (2 / 3 : ℂ) • Y at h1
    rw [h1, hav Y hY, zero_sub]
  have haK : ∀ Y, a (K Y) = K (a Y) := fun Y ↦ congrArg (fun T : A →L[ℂ] A ↦ T Y) hKc
  set c : ℂ := -(3 / 2) * Complex.I with hcdef
  have hLx : ∀ X, (c • O.comp (K.comp O)) X = c • offDiag p (K (offDiag p X)) := fun _ ↦ rfl
  refine ⟨c • O.comp (K.comp O), fun X ↦ ?_, fun X ↦ ?_, fun Y hY ↦ ?_, fun X ↦ ?_⟩
  · rw [hLx]
    exact (hoff _).smul c
  · have h1 : ∀ Z, ⁅H₀, offDiag p Z⁆ = offDiag p ⁅H₀, Z⁆ := fun Z ↦ by
      have h2 : ⁅H₀, Z⁆ = ⁅H₀, diag p Z⁆ + ⁅H₀, offDiag p Z⁆ := by
        nth_rw 1 [← diag_add_offDiag p Z]
        simp only [Ring.lie_def, mul_add, add_mul]
        abel
      have h3 : Commute p ⁅H₀, diag p Z⁆ := by
        have h4 := commute_diag hp.isIdempotentElem Z
        rw [Ring.lie_def]
        exact (hpc.mul_right h4).sub_right (h4.mul_right hpc)
      rw [h2, offDiag_add, offDiag_eq_zero hp.isIdempotentElem h3, zero_add,
        ((hoff Z).lie_left hpc).offDiag_eq hp.isIdempotentElem]
    have h2 : ⁅H₀, K (offDiag p X)⁆ = ((2 / 3 : ℂ) * Complex.I) • offDiag p X := by
      have h3 := haK (offDiag p X)
      rw [hKa _ (hoff X), hax] at h3
      have h4 := congrArg ((-Complex.I) • ·) h3
      simp only [smul_smul, smul_neg] at h4
      rw [neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h4
      rw [h4, ← neg_smul]
      congr 1
      ring
    have h5 : offDiag p (((2 / 3 : ℂ) * Complex.I) • offDiag p X) =
        ((2 / 3 : ℂ) * Complex.I) • offDiag p X :=
      ((hoff X).smul _).offDiag_eq hp.isIdempotentElem
    rw [hLx, Ring.lie_def, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← Ring.lie_def, h1, h2, h5,
      smul_smul, hcdef, mul_mul_mul_comm, Complex.I_mul_I]
    norm_num
  · have h1 : ⁅H₀, Y⁆ = (-Complex.I) • a Y := by
      rw [hax, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    have h2 : K ⁅H₀, Y⁆ = ((2 / 3 : ℂ) * Complex.I) • Y := by
      rw [h1, map_smul, hKa Y hY, smul_neg, smul_smul, ← neg_smul]
      congr 1
      ring
    rw [hLx, (hY.lie_left hpc).offDiag_eq hp.isIdempotentElem, h2,
      (hY.smul _).offDiag_eq hp.isIdempotentElem, smul_smul, hcdef, mul_mul_mul_comm,
      Complex.I_mul_I]
    norm_num
  · have hc : ‖c‖ = 3 / 2 := by
      rw [hcdef, norm_mul, Complex.norm_I, mul_one, norm_neg]
      norm_num
    have h1 : ‖offDiag p (K (offDiag p X))‖ ≤ l * (2 / π ^ 2) * ‖X‖ :=
      (norm_offDiag_le hp _).trans ((K.le_opNorm _).trans
        (mul_le_mul hKn (norm_offDiag_le hp X) (norm_nonneg _) (by positivity)))
    rw [hLx, norm_smul, hc]
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq ?_
    rw [hl]
    have := Real.pi_ne_zero
    field_simp
    ring

end ManyBody

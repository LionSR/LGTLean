/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GapAverage
import LGTLean.Net.SchriefferWolff.GapInverse
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Topology.PartitionOfUnity

/-!
# The inverse of a commutator across a gap, for parts of the spectrum in general position

Let `H₀` be a self-adjoint element of a C*-algebra whose spectrum splits into two parts at
distance at least `Δ`, in any relative position; the parts may interlace. The commutator
`[H₀, ·]` is then invertible on the block-off-diagonal elements, with an inverse of norm at most
`π / (2 Δ)` (`ManyBody.exists_isGapInverse_of_hasSpectralGap`). With
`LGTLean.Net.SchriefferWolff.Perturbation` this gives the Schrieffer–Wolff expansion for the
spectral projection of any separated part of the spectrum.

The constant is that of Bhatia, Davis and McIntosh; it is the best one for parts in general
position (McEachin, Proc. Amer. Math. Soc. 115 (1992) 161), which is not proved here.
When one part lies in a ball and the other outside the concentric ball of radius larger by `Δ`,
`ManyBody.exists_isGapInverse` gives `1 / Δ`.

The inverse is `X ↦ 𝒮(𝒪(X))` with `𝒮(Y) = -i ∫ G(Δ t) τ_t(Y) dt` the average
`LGT.GapAverage.primitive` of the evolution `τ_t(Y) = exp(i t H₀) Y exp(-i t H₀)`. The spectrum
of `H₀` may be infinite. For `Y = p Y (1 - p)` the factor `exp(-i t H₀) (1 - p)` is approximated by
finite sums `Σ_j exp(-i t y_j) u_j(H₀)` from a partition of unity; for each term the integral is a
function of `H₀` on the left of `Y`, computed by the Fourier transform of `G`.

The file states no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, `L0inv` (line 931), for the operator; Bhatia, Davis and McIntosh, Linear
Algebra Appl. 52–53 (1983) 45, for the kernel and the constant.

## Main results

* `ManyBody.HasSpectralGap.lie_primitive` — `[𝒮(Y), H₀] = -Y` for block-off-diagonal `Y`.
* `ManyBody.exists_isGapInverse_of_hasSpectralGap` — the inverse and its norm.
* `ManyBody.exists_isGapInverse_periodicAverage` — the average over a period is an inverse, for
  a generator with integer spectrum.
-/

open MeasureTheory Set Real Filter Topology

open LGT.PeriodicAverage (flow flow_mul_left flow_mul_right norm_flow_le continuous_flow)

open LGT.GapKernel LGT.GapAverage

namespace ManyBody

variable {A : Type*} [CStarAlgebra A] {H : A} {s : Set ℝ} {Δ : ℝ}

/-! ### The evolution as a function of the generator -/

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

private theorem continuous_phase (hH : IsSelfAdjoint H) : Continuous fun r : ℝ ↦ phase H r := by
  let _ := NormedAlgebra.restrictScalars ℚ ℂ A
  simp_rw [phase_eq hH]
  exact NormedSpace.exp_continuous.comp (by fun_prop)

private theorem flow_eq_phase (hH : IsSelfAdjoint H) (t : ℝ) (X : A) :
    flow H t X = phase H t * X * phase H (-t) := by
  rw [phase_eq hH, phase_eq hH, flow]
  simp only [← Complex.coe_smul, smul_smul]

/-- The scalar transform of the kernel at the energy `y`. -/
private noncomputable def transform (Δ y : ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, kernel (Δ * t) * Complex.exp (t * Complex.I * (z - y))

private theorem continuous_phase_sub (y : ℝ) : Continuous (Function.uncurry fun (t : ℝ) (z : ℂ) ↦
    Complex.exp (t * Complex.I * (z - y))) := by
  unfold Function.uncurry
  fun_prop

private theorem norm_integrand (hH : IsSelfAdjoint H) (Δ y t : ℝ) {z : ℂ}
    (hz : z ∈ spectrum ℂ H) :
    ‖(kernel (Δ * t) : ℂ) * Complex.exp (t * Complex.I * (z - y))‖ ≤ ‖kernel (Δ * t)‖ := by
  obtain ⟨x, -, rfl⟩ := exists_real hH hz
  rw [norm_mul, show (t : ℂ) * Complex.I * (x - y) = ((t * (x - y) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]

private theorem continuousOn_transform (hH : IsSelfAdjoint H) (hΔ : 0 < Δ) (y : ℝ) :
    ContinuousOn (transform Δ y) (spectrum ℂ H) := by
  have hK := integrable_kernel_mul hΔ
  have hKm : AEStronglyMeasurable (fun t ↦ (kernel (Δ * t) : ℂ)) volume :=
    hK.ofReal.aestronglyMeasurable
  have hg := continuous_phase_sub y
  exact continuousOn_of_dominated (bound := fun t ↦ ‖kernel (Δ * t)‖)
    (fun z _ ↦ hKm.mul (hg.comp (Continuous.prodMk_left z)).aestronglyMeasurable)
    (fun z hz ↦ .of_forall fun t ↦ norm_integrand hH Δ y t hz) hK.norm
    (.of_forall fun t ↦
      (continuous_const.mul (hg.comp (Continuous.prodMk_right t))).continuousOn)

private theorem integrable_mkD (hH : IsSelfAdjoint H) (hΔ : 0 < Δ) (y : ℝ) :
    Integrable fun t : ℝ ↦ ContinuousMap.mkD ((spectrum ℂ H).domRestrict fun z : ℂ ↦
      (kernel (Δ * t) : ℂ) * Complex.exp (t * Complex.I * (z - y))) 0 := by
  have hK := integrable_kernel_mul hΔ
  have hKm : AEStronglyMeasurable (fun t ↦ (kernel (Δ * t) : ℂ)) volume :=
    hK.ofReal.aestronglyMeasurable
  have hg := continuous_phase_sub y
  have hgc : ∀ t : ℝ, Continuous fun z : ℂ ↦ Complex.exp (t * Complex.I * (z - y)) := fun t ↦
    Complex.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hfc : ∀ t : ℝ, Continuous fun z : ℂ ↦
      (kernel (Δ * t) : ℂ) * Complex.exp (t * Complex.I * (z - y)) := fun t ↦
    continuous_const.mul (hgc t)
  refine ⟨?_, ContinuousMap.hasFiniteIntegral_mkD_restrict_of_bound (fun (t : ℝ) (z : ℂ) ↦
    (kernel (Δ * t) : ℂ) * Complex.exp (t * Complex.I * (z - y))) 0
    (.of_forall fun t ↦ (hfc t).continuousOn) (fun t ↦ ‖kernel (Δ * t)‖)
    hK.norm.hasFiniteIntegral (.of_forall fun t z hz ↦ norm_integrand hH Δ y t hz)⟩
  have h3 : AEStronglyMeasurable (fun t : ℝ ↦ ContinuousMap.mkD ((spectrum ℂ H).domRestrict
      fun z : ℂ ↦ Complex.exp (t * Complex.I * (z - y))) 0) volume :=
    ContinuousMap.aeStronglyMeasurable_mkD_restrict_of_uncurry
      (fun (t : ℝ) (z : ℂ) ↦ Complex.exp (t * Complex.I * (z - y))) 0 hg.continuousOn
  have h4 : ∀ t : ℝ, ContinuousMap.mkD ((spectrum ℂ H).domRestrict fun z : ℂ ↦
      (kernel (Δ * t) : ℂ) * Complex.exp (t * Complex.I * (z - y))) 0 =
      (kernel (Δ * t) : ℂ) • ContinuousMap.mkD ((spectrum ℂ H).domRestrict
        fun z : ℂ ↦ Complex.exp (t * Complex.I * (z - y))) 0 := fun t ↦ by
    ext z
    rw [smul_apply, ContinuousMap.mkD_apply_of_continuousOn (hgc t).continuousOn,
      ContinuousMap.mkD_apply_of_continuousOn (hfc t).continuousOn, smul_eq_mul]
  simp_rw [h4]
  exact hKm.smul h3

private theorem cfc_transform (hH : IsSelfAdjoint H) (hΔ : 0 < Δ) (y : ℝ) :
    cfc (transform Δ y) H = ∫ t : ℝ, cfc (fun z : ℂ ↦
      (kernel (Δ * t) : ℂ) * Complex.exp (t * Complex.I * (z - y))) H :=
  cfc_integral' (fun (t : ℝ) (z : ℂ) ↦
    (kernel (Δ * t) : ℂ) * Complex.exp (t * Complex.I * (z - y))) H
    (.of_forall fun t ↦ (continuous_const.mul
      ((continuous_phase_sub y).comp (Continuous.prodMk_right t))).continuousOn)
    (integrable_mkD hH hΔ y) hH.isStarNormal

private theorem transform_eq (hΔ : 0 < Δ) {x y : ℝ} (h : Δ ≤ |x - y|) :
    ((x : ℂ) - y) * transform Δ y x = Complex.I := by
  have h3 : transform Δ y x = Complex.I / ((x - y : ℝ) : ℂ) := by
    rw [← integral_kernel_mul_mul_exp hΔ h, transform]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only
    congr 2
    push_cast
    ring
  have h4 : ((x : ℂ) - y) ≠ 0 := by
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (abs_pos.mp (hΔ.trans_le h))
  rw [h3]
  push_cast
  field_simp

/-- For a point `y` of the spectrum outside `s`, the transform of the evolution at the energy `y`
is `i (H - y)⁻¹` on the spectral subspace of `s`. -/
private theorem spectralProj_mul_transform (hH : IsSelfAdjoint H) (h : HasSpectralGap H s Δ)
    (hΔ : 0 < Δ) {y : ℝ} (hy : y ∈ spectrum ℝ H \ s) :
    spectralProj s H * ((H - (y : ℂ) • 1) *
      ∫ t : ℝ, (kernel (Δ * t) * Complex.exp ((-t * y : ℝ) * Complex.I)) • phase H t) =
      Complex.I • spectralProj s H := by
  have := hH.isStarNormal
  have h1 : ∀ t : ℝ, (kernel (Δ * t) * Complex.exp ((-t * y : ℝ) * Complex.I)) • phase H t =
      cfc (fun z : ℂ ↦ (kernel (Δ * t) : ℂ) * Complex.exp (t * Complex.I * (z - y))) H := by
    intro t
    rw [phase, ← cfc_smul _ _ H (continuousOn_phase _ _)]
    refine cfc_congr fun z _ ↦ ?_
    simp only [smul_eq_mul]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hHy : H - (y : ℂ) • 1 = cfc (fun z : ℂ ↦ z - y) H := by
    rw [cfc_sub (fun z : ℂ ↦ z) (fun _ ↦ (y : ℂ)) H, cfc_id' ℂ H, cfc_const _ H,
      Algebra.algebraMap_eq_smul_one]
  have hc1 : ContinuousOn (fun z : ℂ ↦ z - y) (spectrum ℂ H) :=
    (continuous_id.sub continuous_const).continuousOn
  have hci := continuousOn_ind hH h hΔ
  have hψc := continuousOn_transform hH hΔ y
  simp_rw [h1]
  rw [← cfc_transform hH hΔ y, spectralProj_eq_ind hH, hHy,
    ← cfc_mul (fun z : ℂ ↦ z - y) (transform Δ y) H hc1 hψc,
    ← cfc_mul (ind s) (fun z : ℂ ↦ (z - y) * transform Δ y z) H hci
      (hc1.mul hψc), ← cfc_smul _ _ H hci]
  refine cfc_congr fun z hz ↦ ?_
  obtain ⟨x, hx, rfl⟩ := exists_real hH hz
  by_cases hxs : x ∈ s
  · rw [transform_eq hΔ (h x ⟨hx, hxs⟩ y hy), smul_eq_mul, mul_comm]
  · simp [ind, hxs]

/-- A partition of the spectral projection of `s` into functions `cfc w_j H` localized near points
`y_j` of the spectrum: a sum `Σ_j c_j(H) w_j(H)` is bounded by the values of the `c_j` within `δ`
of the `y_j`. -/
private theorem exists_partition (hH : IsSelfAdjoint H) (h : HasSpectralGap H s Δ)
    (hΔ : 0 < Δ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (y : Fin n → ℝ) (w : Fin n → ℂ → ℂ), (∀ j, y j ∈ spectrum ℝ H ∩ s) ∧
      (∀ j, ContinuousOn (w j) (spectrum ℂ H)) ∧ ∑ j, cfc (w j) H = spectralProj s H ∧
      ∀ (c : Fin n → ℂ → ℂ) (C : ℝ), 0 ≤ C → (∀ j, Continuous (c j)) →
        (∀ j, ∀ x : ℝ, |x - y j| < δ → ‖c j x‖ ≤ C) → ‖∑ j, cfc (c j) H * cfc (w j) H‖ ≤ C := by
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
  set w : Fin n → ℂ → ℂ := fun j z ↦ ind s z * (u j z.re : ℝ) with hw
  have hcu : ∀ j, ContinuousOn (w j) (spectrum ℂ H) := fun j ↦
    (continuousOn_ind hH h hΔ).mul (Continuous.continuousOn (by fun_prop))
  have hsum : ∀ x ∈ spectrum ℝ H ∩ s, ∑ j, u j x = 1 := fun x hx ↦ by
    have := hu2 hx
    simpa only [Finset.sum_apply, Pi.one_apply] using this
  have hfs : ∀ g : Fin n → ℂ → ℂ, (∑ j, g j) = fun z ↦ ∑ j, g j z := fun g ↦ by
    funext z
    rw [Finset.sum_apply]
  refine ⟨n, y, w, fun j ↦ hTs _ (T.equivFin.symm j).property, hcu, ?_, fun c C hC hc hcC ↦ ?_⟩
  · rw [← cfc_sum w H Finset.univ fun j _ ↦ hcu j, spectralProj_eq_ind hH, hfs]
    refine cfc_congr fun z hz ↦ ?_
    obtain ⟨x, hx, rfl⟩ := exists_real hH hz
    by_cases hxs : x ∈ s
    · simp only [hw]
      rw [← Finset.mul_sum, ← Complex.ofReal_sum, Complex.ofReal_re, hsum x ⟨hx, hxs⟩,
        Complex.ofReal_one, mul_one]
    · simp [hw, ind, hxs]
  · have h1 : ∑ j, cfc (c j) H * cfc (w j) H = cfc (fun z ↦ ∑ j, c j z * w j z) H := by
      rw [← hfs fun j z ↦ c j z * w j z, cfc_sum (fun j z ↦ c j z * w j z) H Finset.univ
        fun j _ ↦ (hc j).continuousOn.mul (hcu j)]
      exact Finset.sum_congr rfl fun j _ ↦ (cfc_mul _ _ H (hc j).continuousOn (hcu j)).symm
    rw [h1]
    refine norm_cfc_le hC fun z hz ↦ ?_
    obtain ⟨x, hx, rfl⟩ := exists_real hH hz
    by_cases hxs : x ∈ s
    · have h3 : ∀ j, ‖c j x * w j x‖ ≤ C * u j x := by
        intro j
        have h4 : w j x = (u j x : ℝ) := by simp [hw, ind, hxs]
        rw [h4, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hu3 j x).1]
        by_cases h0 : u j x = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_right
            (hcC j x (Metric.mem_ball.mp (hu1 j (subset_tsupport _ h0)))) (hu3 j x).1
      refine (norm_sum_le_of_le _ fun j _ ↦ h3 j).trans_eq ?_
      rw [← Finset.mul_sum, hsum x ⟨hx, hxs⟩, mul_one]
    · have h3 : ∀ j, w j x = 0 := fun j ↦ by simp [hw, ind, hxs]
      simp only [h3, mul_zero, Finset.sum_const_zero, norm_zero]
      exact hC

private theorem norm_exp_sub_exp_le (r x y : ℝ) :
    ‖Complex.exp (r * Complex.I * x) - Complex.exp (r * Complex.I * y)‖ ≤ |r| * |x - y| := by
  have h5 : Complex.exp (r * Complex.I * x) - Complex.exp (r * Complex.I * y) =
      Complex.exp ((r * y : ℝ) * Complex.I) *
        (Complex.exp (Complex.I * (r * (x - y) : ℝ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2 <;> (push_cast; ring)
  rw [h5, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← abs_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- On the spectral subspace of `s`, the evolution is approximated by finite sums of phases with
coefficients that are almost eigenvectors of `H`. -/
private theorem exists_phase_approx (hH : IsSelfAdjoint H) (h : HasSpectralGap H s Δ)
    (hΔ : 0 < Δ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (y : Fin n → ℝ) (G : Fin n → A), (∀ j, y j ∈ spectrum ℝ H ∩ s) ∧
      (∀ j, Commute H (G j)) ∧ ∑ j, G j = spectralProj s H ∧
      (∀ r : ℝ, ‖phase H r * spectralProj s H -
        ∑ j, Complex.exp ((r * y j : ℝ) * Complex.I) • G j‖ ≤ |r| * δ) ∧
      (∀ r : ℝ, ‖∑ j, Complex.exp ((r * y j : ℝ) * Complex.I) • G j‖ ≤ 1) ∧
      ∀ r : ℝ, ‖∑ j, Complex.exp ((r * y j : ℝ) * Complex.I) •
        ((H - (y j : ℂ) • 1) * G j)‖ ≤ δ := by
  have := hH.isStarNormal
  obtain ⟨n, y, w, hy, hw, hsum, hb⟩ := exists_partition hH h hΔ hδ
  have he : ∀ r x : ℝ, ((r * x : ℝ) : ℂ) * Complex.I = r * Complex.I * x := fun r x ↦ by
    push_cast
    ring
  have hcst : ∀ (c : ℂ), c • (1 : A) = cfc (fun _ : ℂ ↦ c) H := fun c ↦ by
    rw [cfc_const _ H, Algebra.algebraMap_eq_smul_one]
  have hsub : ∀ c : ℂ → ℂ, Continuous c → ∀ a : ℂ,
      cfc c H - a • 1 = cfc (fun z ↦ c z - a) H := fun c hc a ↦ by
    rw [hcst, cfc_sub c (fun _ ↦ a) H hc.continuousOn continuousOn_const]
  refine ⟨n, y, fun j ↦ cfc (w j) H, hy,
    fun j ↦ by simpa only [cfc_id' ℂ H] using cfc_commute_cfc (fun z : ℂ ↦ z) (w j) H, hsum,
    fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
  · have h1 := hb (fun j z ↦ Complex.exp (r * Complex.I * z) - Complex.exp (r * Complex.I * y j))
      (|r| * δ) (by positivity) (fun j ↦ by fun_prop) fun j x hx ↦
        (norm_exp_sub_exp_le r x (y j)).trans (mul_le_mul_of_nonneg_left hx.le (abs_nonneg r))
    convert h1 using 2
    rw [← hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hsub _ (by fun_prop), sub_mul, smul_one_mul, phase, he]
  · have h1 := hb (fun j _ ↦ Complex.exp (r * Complex.I * y j)) 1 zero_le_one
      (fun j ↦ continuous_const) fun j x _ ↦ by rw [← he, Complex.norm_exp_ofReal_mul_I]
    convert h1 using 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hcst, smul_one_mul, he]
  · have h1 := hb (fun j z ↦ Complex.exp (r * Complex.I * y j) • (z - y j)) δ hδ.le
      (fun j ↦ by fun_prop) fun j x hx ↦ by
        rw [norm_smul, ← he, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_sub,
          Complex.norm_real]
        exact hx.le
    convert h1 using 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cfc_smul _ (fun z : ℂ ↦ z - y j) H, ← hsub (fun z ↦ z) continuous_id, cfc_id' ℂ H, he,
      smul_mul_assoc]

/-! ### The commutator equation -/

/-- The equation for one corner, with a finite sum in place of the evolution on the right. -/
private theorem lie_corner_approx (hH : IsSelfAdjoint H) (h : HasSpectralGap H s Δ) (hΔ : 0 < Δ)
    {Y : A} (hY : spectralProj s H * Y = Y) (hY' : Y * spectralProj sᶜ H = Y) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ Φ : ℝ → A, Continuous Φ ∧ (∀ t, ‖Φ t‖ ≤ 1) ∧
      (∀ t, ‖phase H (-t) * spectralProj sᶜ H - Φ t‖ ≤ |t| * δ) ∧
      ‖⁅H, ∫ t, kernel (Δ * t) • (phase H t * Y * Φ t)⁆ - Complex.I • Y‖ ≤
        π / (2 * Δ) * (‖Y‖ * δ) := by
  obtain ⟨n, y, G, hy, hGc, hG, h1, h2, h3⟩ := exists_phase_approx hH h.compl hΔ hδ
  have hpc := continuous_phase hH
  have hK := integrable_kernel_mul hΔ
  set Φ : ℝ → A := fun t ↦ ∑ j, Complex.exp ((-t * y j : ℝ) * Complex.I) • G j with hΦ
  have hΦc : Continuous Φ := continuous_finsetSum _ fun j _ ↦
    Continuous.smul (by fun_prop) continuous_const
  have hcom : ∀ t, Commute H (phase H t) := fun t ↦ by
    rw [phase_eq hH]
    let _ := NormedAlgebra.restrictScalars ℚ ℂ A
    exact ((Commute.refl H).smul_right _).exp_right
  refine ⟨Φ, hΦc, fun t ↦ h2 (-t), fun t ↦ (h1 (-t)).trans_eq (by rw [abs_neg]), ?_⟩
  -- integrability of bounded continuous functions times the kernel
  have hint : ∀ (Z : ℝ → A) (C : ℝ), Continuous Z → (∀ t, ‖Z t‖ ≤ C) →
      Integrable fun t ↦ kernel (Δ * t) • Z t := fun Z C hZ hC ↦
    (hK.norm.mul_const C).mono' (hK.aestronglyMeasurable.smul hZ.aestronglyMeasurable)
      (.of_forall fun t ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _))
  have hEY : ∀ t, ‖phase H t * Y‖ ≤ ‖Y‖ := fun t ↦
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_phase_le hH t))
  have hEYc : Continuous fun t ↦ phase H t * Y := hpc.mul continuous_const
  set Ψ : ℝ → A := fun t ↦ ∑ j, Complex.exp ((-t * y j : ℝ) * Complex.I) •
    ((H - (y j : ℂ) • 1) * G j) with hΨ
  have hΨc : Continuous Ψ := continuous_finsetSum _ fun j _ ↦
    Continuous.smul (by fun_prop) continuous_const
  have hi1 : Integrable fun t ↦ kernel (Δ * t) • (phase H t * Y * Φ t) :=
    hint _ ‖Y‖ (hEYc.mul hΦc) fun t ↦ (norm_mul_le _ _).trans
      ((mul_le_mul (hEY t) (h2 (-t)) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _))
  have hb2 : ∀ t, ‖phase H t * Y * Ψ t‖ ≤ ‖Y‖ * δ := fun t ↦ (norm_mul_le _ _).trans
    (mul_le_mul (hEY t) (h3 (-t)) (norm_nonneg _) (norm_nonneg _))
  have hi2 : Integrable fun t ↦ kernel (Δ * t) • (phase H t * Y * Ψ t) :=
    hint _ _ (hEYc.mul hΨc) hb2
  -- the first terms of the commutator, one for every `j`
  have hterm : ∀ j, Integrable (fun t ↦ kernel (Δ * t) •
      ((H - (y j : ℂ) • 1) * (phase H t * Y * Complex.exp ((-t * y j : ℝ) * Complex.I) • G j))) ∧
      ∫ t, kernel (Δ * t) • ((H - (y j : ℂ) • 1) *
        (phase H t * Y * Complex.exp ((-t * y j : ℝ) * Complex.I) • G j)) =
        Complex.I • (Y * G j) := fun j ↦ by
    have hR : Integrable fun t : ℝ ↦
        (kernel (Δ * t) * Complex.exp ((-t * y j : ℝ) * Complex.I)) • phase H t := by
      have := hint (fun t ↦ Complex.exp ((-t * y j : ℝ) * Complex.I) • phase H t) 1
        (Continuous.smul (by fun_prop) hpc) fun t ↦ by
          rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
          exact norm_phase_le hH t
      refine this.congr (.of_forall fun t ↦ ?_)
      simp only
      rw [← Complex.coe_smul, smul_smul]
    set F : A →L[ℂ] A :=
      ContinuousLinearMap.mulLeftRight ℂ A (H - (y j : ℂ) • 1) (Y * G j)
    have e : ∀ t : ℝ, kernel (Δ * t) • ((H - (y j : ℂ) • 1) *
        (phase H t * Y * Complex.exp ((-t * y j : ℝ) * Complex.I) • G j)) =
        F ((kernel (Δ * t) * Complex.exp ((-t * y j : ℝ) * Complex.I)) • phase H t) := fun t ↦ by
      rw [ContinuousLinearMap.mulLeftRight_apply, ← Complex.coe_smul, mul_smul_comm, mul_smul_comm,
        smul_smul, mul_smul_comm, smul_mul_assoc]
      simp only [mul_assoc]
    simp_rw [e]
    refine ⟨F.integrable_comp hR, ?_⟩
    rw [F.integral_comp_comm hR, ContinuousLinearMap.mulLeftRight_apply]
    -- `H - y` and the integral commute with the projection
    set R := ∫ t : ℝ, (kernel (Δ * t) * Complex.exp ((-t * y j : ℝ) * Complex.I)) • phase H t
      with hRdef
    have h4 := spectralProj_mul_transform hH h hΔ ⟨(hy j).1, (hy j).2⟩
    rw [← hRdef] at h4
    have hpp : ∀ t, Commute (spectralProj s H) (phase H t) := fun t ↦ by
      rw [spectralProj_eq_ind hH]
      exact cfc_commute_cfc _ _ H
    have h5 : Commute (spectralProj s H) R := by
      have h6 := (LGT.PeriodicAverage.adCLM (spectralProj s H)).integral_comp_comm hR
      simp only [LGT.PeriodicAverage.adCLM_apply, ((hpp _).smul_right _).lie_eq,
        integral_zero] at h6
      exact sub_eq_zero.mp h6.symm
    have h7 : Commute (spectralProj s H) (H - (y j : ℂ) • 1) :=
      (commute_spectralProj s H).sub_right ((Commute.one_right _).smul_right _)
    calc (H - (y j : ℂ) • 1) * R * (Y * G j)
        = (H - (y j : ℂ) • 1) * R * (spectralProj s H * Y * G j) := by rw [hY]
      _ = ((H - (y j : ℂ) • 1) * R * spectralProj s H) * (Y * G j) := by noncomm_ring
      _ = Complex.I • (Y * G j) := by
          rw [← (h7.mul_right h5).eq, h4, smul_mul_assoc, ← mul_assoc, hY]
  have hlie : ⁅H, ∫ t, kernel (Δ * t) • (phase H t * Y * Φ t)⁆ =
      Complex.I • Y - ∫ t, kernel (Δ * t) • (phase H t * Y * Ψ t) := by
    have h4 := (LGT.PeriodicAverage.adCLM H).integral_comp_comm hi1
    rw [← LGT.PeriodicAverage.adCLM_apply, ← h4]
    have h5 : ∀ t, LGT.PeriodicAverage.adCLM H (kernel (Δ * t) • (phase H t * Y * Φ t)) =
        (∑ j, kernel (Δ * t) • ((H - (y j : ℂ) • 1) *
          (phase H t * Y * Complex.exp ((-t * y j : ℝ) * Complex.I) • G j))) -
        kernel (Δ * t) • (phase H t * Y * Ψ t) := fun t ↦ by
      rw [map_smul, LGT.PeriodicAverage.adCLM_apply, Ring.lie_def, ← Finset.smul_sum, ← smul_sub]
      congr 1
      have h6 : phase H t * Y * Φ t * H = ∑ j, phase H t * Y *
          Complex.exp ((-t * y j : ℝ) * Complex.I) • (H * G j) := by
        rw [mul_assoc, hΦ, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_mul_assoc, (hGc j).eq]
      have h7 : H * (phase H t * Y * Φ t) = ∑ j, H * (phase H t * Y *
          Complex.exp ((-t * y j : ℝ) * Complex.I) • G j) := by
        rw [hΦ, Finset.mul_sum, Finset.mul_sum]
      rw [h6, h7, hΨ, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [sub_mul, smul_sub, mul_sub, smul_one_mul, mul_smul_comm]
      abel
    simp_rw [h5]
    rw [integral_sub (integrable_finsetSum _ fun j _ ↦ (hterm j).1) hi2,
      integral_finsetSum _ fun j _ ↦ (hterm j).1]
    simp_rw [(hterm _).2]
    rw [← Finset.smul_sum, ← Finset.mul_sum, hG, hY']
  rw [hlie, sub_sub_cancel_left, norm_neg, ← integral_abs_kernel_mul hΔ, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hK.norm.mul_const _) (.of_forall fun t ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hb2 t) (norm_nonneg _)

/-- The equation for one corner. -/
private theorem lie_corner (hH : IsSelfAdjoint H) (h : HasSpectralGap H s Δ) (hΔ : 0 < Δ)
    {Y : A} (hY : spectralProj s H * Y = Y) (hY' : Y * spectralProj sᶜ H = Y) :
    ⁅H, ∫ t, kernel (Δ * t) • flow H t Y⁆ = Complex.I • Y := by
  have hK := integrable_kernel_mul hΔ
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ by positivity
  choose Φ hΦc hΦ1 hΦ hΦl using fun n : ℕ ↦ lie_corner_approx hH h hΔ hY hY' (hδ n)
  have hfl : ∀ t, flow H t Y = phase H t * Y * (phase H (-t) * spectralProj sᶜ H) := fun t ↦ by
    have h1 : Commute (spectralProj sᶜ H) (phase H (-t)) := by
      rw [spectralProj_eq_ind hH]
      exact cfc_commute_cfc _ _ H
    rw [flow_eq_phase hH, ← h1.eq]
    nth_rw 1 [← hY']
    noncomm_ring
  have hEY : ∀ t, ‖phase H t * Y‖ ≤ ‖Y‖ := fun t ↦
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_phase_le hH t))
  have hlim : Tendsto (fun n ↦ ∫ t, kernel (Δ * t) • (phase H t * Y * Φ n t)) atTop
      (𝓝 (∫ t, kernel (Δ * t) • flow H t Y)) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖kernel (Δ * t)‖ * ‖Y‖)
      (fun n ↦ hK.aestronglyMeasurable.smul
        (((continuous_phase hH).mul continuous_const).mul (hΦc n)).aestronglyMeasurable)
      (hK.norm.mul_const _) (fun n ↦ .of_forall fun t ↦ ?_) (.of_forall fun t ↦ ?_)
    · rw [norm_smul]
      refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
      exact (mul_le_mul (hEY t) (hΦ1 n t) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    · rw [hfl]
      refine (tendsto_const_nhds.mul ?_).const_smul _
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul |t|)
      rw [norm_sub_rev, inv_eq_one_div]
      exact hΦ n t
  have h1 := ((LGT.PeriodicAverage.adCLM H).continuous.tendsto _).comp hlim
  have h2 : Tendsto (fun n ↦ ⁅H, ∫ t, kernel (Δ * t) • (phase H t * Y * Φ n t)⁆) atTop
      (𝓝 (Complex.I • Y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hΦl ?_
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ‖Y‖).const_mul (π / (2 * Δ))
  exact tendsto_nhds_unique h1 h2

/-- **The commutator equation across a gap**: for a block-off-diagonal element `Y`, the average
`𝒮(Y)` of its evolution solves `[𝒮(Y), H] = -Y`. -/
theorem HasSpectralGap.lie_primitive (h : HasSpectralGap H s Δ) (hH : IsSelfAdjoint H)
    (hΔ : 0 < Δ) {Y : A} (hY : IsOffDiag (spectralProj s H) Y) : ⁅primitive hH hΔ Y, H⁆ = -Y := by
  have hp := (isStarProjection_spectralProj h hΔ).isIdempotentElem
  have hq : spectralProj sᶜ H = 1 - spectralProj s H := spectralProj_compl hH h hΔ
  have hlie : ∀ Z : A, ⁅H, ∫ t, kernel (Δ * t) • flow H t Z⁆ = Complex.I • Z →
      ⁅primitive hH hΔ Z, H⁆ = -Z := fun Z hZ ↦ by
    rw [primitive_apply, LGT.PeriodicAverage.smul_lie', ← neg_neg ⁅_, H⁆, Ring.lie_def, neg_sub,
      ← Ring.lie_def, hZ, smul_neg, neg_smul, neg_neg, smul_smul, Complex.I_mul_I, neg_one_smul]
  have h1 := hlie _ (lie_corner hH h hΔ (Y := spectralProj s H * Y)
    (by rw [← mul_assoc, hp.eq]) (by rw [hq, mul_assoc, ← hY.mul_left_eq, ← mul_assoc, hp.eq]))
  have h2 := hlie _ (lie_corner hH h.compl hΔ (Y := (1 - spectralProj s H) * Y)
    (by rw [hq, ← mul_assoc, hp.one_sub.eq])
    (by rw [compl_compl, mul_assoc, hY.mul_right_eq, ← mul_assoc, hp.one_sub.eq]))
  have h3 : Y = spectralProj s H * Y + (1 - spectralProj s H) * Y := by noncomm_ring
  rw [h3, map_add, neg_add, ← h1, ← h2]
  simp only [Ring.lie_def]
  noncomm_ring

/-! ### Existence -/

/-- A solution of the commutator equation on the block-off-diagonal elements that respects the
blocks gives the inverse of the commutator. -/
theorem exists_isGapInverse_of_solution {p H : A} {κ : ℝ} (hp : IsStarProjection p)
    (hpc : Commute p H) (hκ : 0 ≤ κ) (S : A →ₗ[ℂ] A) (hS : ∀ X, ‖S X‖ ≤ κ * ‖X‖)
    (hl : ∀ X P, Commute P H → S (P * X) = P * S X)
    (hr : ∀ X P, Commute P H → S (X * P) = S X * P)
    (hlie : ∀ Y, IsOffDiag p Y → ⁅S Y, H⁆ = -Y) :
    ∃ L : A →L[ℂ] A, IsGapInverse p H κ L ∧ ∀ X, L X = S (offDiag p X) := by
  set O : A →L[ℂ] A := ContinuousLinearMap.mulLeftRight ℂ A p (1 - p) +
    ContinuousLinearMap.mulLeftRight ℂ A (1 - p) p
  have hoff := isOffDiag_offDiag (p := p) hp.isIdempotentElem
  have hneg : ∀ Y, ⁅H, S Y⁆ = -⁅S Y, H⁆ := fun Y ↦ by rw [Ring.lie_def, Ring.lie_def, neg_sub]
  have hSoff : ∀ Y, IsOffDiag p Y → IsOffDiag p (S Y) := fun Y hY ↦ by
    have h1 := congrArg S hY
    rwa [map_add, hl _ _ hpc, hr _ _ hpc] at h1
  refine ⟨(S.mkContinuous κ hS).comp O, ⟨fun X ↦ hSoff _ (hoff X), fun X ↦ ?_,
    fun {Y Z} hY h ↦ ?_, fun X ↦ ?_⟩, fun X ↦ rfl⟩
  · refine mem_graph_innerDerivation.mpr ?_
    change ⁅H, S (offDiag p X)⁆ = _
    rw [hneg, hlie _ (hoff X), neg_neg]
  · rw [← mem_graph_innerDerivation.mp h]
    change S (offDiag p ⁅H, Y⁆) = Y
    rw [(hY.lie_left hpc).offDiag_eq hp.isIdempotentElem, Ring.lie_def, map_sub,
      hl _ _ (Commute.refl H), hr _ _ (Commute.refl H), ← Ring.lie_def, hneg, hlie Y hY, neg_neg]
  · exact (hS _).trans (mul_le_mul_of_nonneg_left (norm_offDiag_le hp X) hκ)

/-- **The inverse of the commutator across a gap, for parts of the spectrum in general position.**
If the points of the spectrum of the self-adjoint element `H₀` in `s` have distance at least `Δ`
from the others, then `[H₀, ·]` has on the block-off-diagonal elements an inverse of norm at most
`π / (2 Δ)`. Source: arXiv:1105.0675, `L0inv`, line 931, which states no bound; the constant is
that of Bhatia, Davis and McIntosh. -/
theorem exists_isGapInverse_of_hasSpectralGap {H₀ : A} (hΔ : 0 < Δ) (hH : IsSelfAdjoint H₀)
    (h : HasSpectralGap H₀ s Δ) :
    ∃ L : A →L[ℂ] A, IsGapInverse (spectralProj s H₀) H₀ (π / (2 * Δ)) L := by
  obtain ⟨L, hL, -⟩ := exists_isGapInverse_of_solution (isStarProjection_spectralProj h hΔ)
    (commute_spectralProj s H₀) (by positivity) (primitive hH hΔ) (norm_primitive_le hH hΔ)
    (fun X _ hP ↦ primitive_mul_left hH hΔ X hP) (fun X _ hP ↦ primitive_mul_right hH hΔ X hP)
    fun _ hY ↦ h.lie_primitive hH hΔ hY
  exact ⟨L, hL⟩

/-- **A generator of a periodic evolution**: if `exp (2 π i N) = 1`, the average over a period of
`LGT.PeriodicAverage` inverts the commutator on the block-off-diagonal elements, for every
separated part of the spectrum. -/
theorem exists_isGapInverse_periodicAverage {N : A} (hN : IsSelfAdjoint N)
    (hper : NormedSpace.exp ((2 * π) • (Complex.I • N)) = 1) (h : HasSpectralGap N s Δ)
    (hΔ : 0 < Δ) :
    ∃ L : A →L[ℂ] A, IsGapInverse (spectralProj s N) N (π / 2) L ∧
      ∀ X, L X = LGT.PeriodicAverage.primitive N (offDiag (spectralProj s N) X) := by
  have hp := isStarProjection_spectralProj h hΔ
  have hpc := commute_spectralProj s N
  refine exists_isGapInverse_of_solution hp hpc (by positivity) (LGT.PeriodicAverage.primitive N)
    (fun X ↦ LGT.PeriodicAverage.norm_primitive_le X hN)
    (fun X _ hP ↦ LGT.PeriodicAverage.primitive_mul_left X hP)
    (fun X _ hP ↦ LGT.PeriodicAverage.primitive_mul_right X hP) fun Y hY ↦ ?_
  have h1 : IsOffDiag (spectralProj s N) (LGT.PeriodicAverage.average N Y) := by
    have h2 := congrArg (LGT.PeriodicAverage.average N) hY
    rwa [map_add, LGT.PeriodicAverage.average_mul_left _ hpc,
      LGT.PeriodicAverage.average_mul_right _ hpc] at h2
  have h2 : Commute (spectralProj s N) (LGT.PeriodicAverage.average N Y) :=
    (LGT.PeriodicAverage.commute_average_self Y hper).cfc_real _
  rw [LGT.PeriodicAverage.lie_primitive Y hper, h1.eq_zero hp.isIdempotentElem h2, zero_sub]

end ManyBody

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.QuasiAdiabatic.Filter
import LGTLean.Reduction.QuasiAdiabatic.GapProjection
import LGTLean.Reduction.QuasiAdiabatic.Propagator
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# The quasi-adiabatic flow of a gapped family

Let `H(s)`, `0 ≤ s ≤ 1`, be a path of self-adjoint elements of a C⋆-algebra with the continuous
derivative `V(s)` and a gap `Δ` above the least point `E(s)` of the spectrum
(`ManyBody.IsUniformlyGappedPath`), with spectral projections `P(s)` of any rank. The propagator `U(s)` of
the generators `K(s)` of `LGTLean/Reduction/QuasiAdiabatic/Filter.lean` is close to a unitary that
carries `P(0)` into `P(s)`:

* `ManyBody.IsUniformlyGappedPath.exists_unitary_intertwining` — there are unitaries `Y` with
  `Y P(0) = P(s) Y` and an error of at most `s (v/Δ) e^{-Δ² σ² / 2}` between `U(s)` and `Y` on the
  range of `P(0)`, for `‖V(s)‖ ≤ v`.

The error comes from the Gaussian filter of width `σ`, which does not vanish at the gap. For the
sources see `LGTLean/Reduction/QuasiAdiabatic/Filter.lean`.

The statements mention no gauge theory; the file moves to QICLean with `ManyBody.LocalNet`.
-/

open MeasureTheory ProbabilityTheory Set
open LGT.PeriodicAverage (flow)
open scoped NNReal

noncomputable section

namespace ManyBody

variable {𝒜 : Type*} [CStarAlgebra 𝒜]

/-! ### The filtered matrix elements above the gap -/

section Filter

variable {H V : 𝒜} {E Δ : ℝ}

theorem exp_eq_cfc (hH : IsSelfAdjoint H) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • (Complex.I • H)) =
      cfc (fun z : ℂ ↦ Complex.exp (t * (Complex.I * z))) H := by
  have hn : IsStarNormal H := hH.isStarNormal
  have h1 : (t : ℂ) • (Complex.I • H) = cfc (fun z : ℂ ↦ t * (Complex.I * z)) H := by
    rw [smul_smul, ← cfc_const_mul_id (t * Complex.I : ℂ) H]
    exact cfc_congr fun z _ ↦ mul_assoc _ _ _
  have h2 : IsStarNormal (cfc (fun z : ℂ ↦ t * (Complex.I * z)) H) := cfc_predicate _ _
  rw [h1, ← CFC.complex_exp_eq_normedSpace_exp h2, ← cfc_comp' Complex.exp _ H]

theorem re_mem_spectrum (hH : IsSelfAdjoint H) {z : ℂ} (hz : z ∈ spectrum ℂ H) :
    z.re ∈ spectrum ℝ H ∧ z = z.re := by
  have h1 := hH.mem_spectrum_eq_re hz
  refine ⟨?_, h1⟩
  rw [h1] at hz
  exact spectrum.of_algebraMap_mem ℂ (by simpa using hz)

namespace HasGapAbove

variable (h : HasGapAbove H E Δ)

include h

theorem reducedResolvent_mul_exp (t : ℝ) :
    reducedResolvent H E * NormedSpace.exp ((t : ℂ) • (Complex.I • H)) =
      cfc (fun z : ℂ ↦ ((z.re - E)⁻¹ : ℝ) * Complex.exp (t * (Complex.I * z))) H := by
  have hH := h.isSelfAdjoint
  have hn : IsStarNormal H := hH.isStarNormal
  have hc : ContinuousOn (fun z : ℂ ↦ (((z.re - E)⁻¹ : ℝ) : ℂ)) (spectrum ℂ H) := by
    refine Complex.continuous_ofReal.comp_continuousOn (h.continuousOn_inv.comp
      Complex.continuous_re.continuousOn fun z hz ↦ (re_mem_spectrum hH hz).1)
  rw [reducedResolvent, cfc_real_eq_complex _ hH, exp_eq_cfc hH, ← cfc_mul _ _ H]

theorem exp_neg_mul_gapProjection (t : ℝ) :
    NormedSpace.exp ((-t : ℂ) • (Complex.I • H)) * gapProjection H E =
      Complex.exp (-t * (Complex.I * E)) • gapProjection H E := by
  have hH := h.isSelfAdjoint
  have hn : IsStarNormal H := hH.isStarNormal
  have hc : ContinuousOn (fun z : ℂ ↦ (((z.re - E)⁻¹ : ℝ) : ℂ)) (spectrum ℂ H) := by
    refine Complex.continuous_ofReal.comp_continuousOn (h.continuousOn_inv.comp
      Complex.continuous_re.continuousOn fun z hz ↦ (re_mem_spectrum hH hz).1)
  have h1 : gapProjection H E = cfc (fun z : ℂ ↦ 1 - ((z.re - E)⁻¹ : ℝ) * (z - E)) H := by
    have h2 : H - (E : ℂ) • 1 = cfc (fun z : ℂ ↦ z - E) H := by
      rw [cfc_sub (fun z : ℂ ↦ z) (fun _ ↦ (E : ℂ)) H, cfc_id' ℂ H, cfc_const (E : ℂ) H,
        Algebra.algebraMap_eq_smul_one]
    rw [cfc_sub (fun _ : ℂ ↦ (1 : ℂ)) _ H, cfc_const_one ℂ H, cfc_mul _ _ H, ← h2, gapProjection,
      reducedResolvent, cfc_real_eq_complex _ hH]
  have h3 := exp_eq_cfc hH (-t)
  rw [Complex.ofReal_neg] at h3
  rw [h3, h1, ← cfc_mul _ _ H, ← cfc_const_mul _ _ H]
  refine cfc_congr fun z hz ↦ ?_
  obtain ⟨h4, h5⟩ := re_mem_spectrum hH hz
  rcases eq_or_ne z.re E with h6 | h6
  · rw [h5, h6]
  · have h7 : ((z.re - E)⁻¹ : ℝ) * (z - E) = 1 := by
      rw [h5, Complex.ofReal_re, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (sub_ne_zero.2 h6), Complex.ofReal_one]
    rw [h7, sub_self, mul_zero, mul_zero]

/-- **The matrix elements of the averaged element between the spectral subspace of `E` and the rest
are small**: `‖(H - E)⁻¹ (1 - P) Ṽ P‖ ≤ (‖V‖/Δ) e^{-Δ² σ² / 2}`. -/
theorem norm_reducedResolvent_mul_gaussianAverage_mul_le (σ : ℝ≥0) (V : 𝒜) :
    ‖reducedResolvent H E * gaussianAverage σ H V * gapProjection H E‖ ≤
      ‖V‖ / Δ * Real.exp (-(Δ * σ) ^ 2 / 2) := by
  have hH := h.isSelfAdjoint
  have hΔ := h.pos
  have hn : IsStarNormal H := hH.isStarNormal
  set μ := gaussianReal 0 (σ ^ 2)
  set f : ℝ → ℂ → ℂ := fun x z ↦
    ((z.re - E)⁻¹ : ℝ) * Complex.exp (x * (Complex.I * (z - E))) with hf
  have hc : ContinuousOn (fun z : ℂ ↦ (((z.re - E)⁻¹ : ℝ) : ℂ)) (spectrum ℂ H) := by
    refine Complex.continuous_ofReal.comp_continuousOn (h.continuousOn_inv.comp
      Complex.continuous_re.continuousOn fun z hz ↦ (re_mem_spectrum hH hz).1)
  have hfn : ∀ x, ∀ z ∈ spectrum ℂ H, ‖f x z‖ ≤ 1 / Δ := fun x z hz ↦ by
    obtain ⟨h1, h2⟩ := re_mem_spectrum hH hz
    have h3 : (x : ℂ) * (Complex.I * (z - E)) = ((x * (z.re - E) : ℝ) : ℂ) * Complex.I := by
      rw [h2]; push_cast; simp only [Complex.ofReal_re]; ring
    rw [hf]
    simp only
    rw [norm_mul, h3, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
    rcases h.eq_or_le _ h1 with h4 | h4
    · rw [h4]
      simpa using hΔ.le
    · rw [Real.norm_of_nonneg (inv_nonneg.2 (by linarith)), one_div]
      exact inv_anti₀ hΔ (by linarith)
  have hfc : ContinuousOn (Function.uncurry f) (univ ×ˢ spectrum ℂ H) := by
    refine ContinuousOn.mul (hc.comp continuousOn_snd fun p hp ↦ hp.2) ?_
    fun_prop
  -- the integrand
  have h1 : ∀ x, reducedResolvent H E * flow H x V * gapProjection H E =
      cfc (f x) H * (V * gapProjection H E) := fun x ↦ by
    have h2 : cfc (f x) H = Complex.exp (-x * (Complex.I * E)) •
        (reducedResolvent H E * NormedSpace.exp ((x : ℂ) • (Complex.I • H))) := by
      rw [h.reducedResolvent_mul_exp, ← cfc_const_mul _ _ H (by fun_prop)]
      refine cfc_congr fun z _ ↦ ?_
      simp only [hf]
      rw [mul_left_comm _ ((((z.re - E)⁻¹ : ℝ) : ℂ)), ← Complex.exp_add]
      congr 2
      ring
    rw [flow_eq_exp_mul_mul_exp, h2, smul_mul_assoc, mul_assoc, mul_assoc _ _ (gapProjection H E),
      h.exp_neg_mul_gapProjection]
    simp only [mul_smul_comm, mul_assoc]
  have h3 : reducedResolvent H E * gaussianAverage σ H V * gapProjection H E =
      cfc (fun z ↦ ∫ x, f x z ∂μ) H * (V * gapProjection H E) := by
    have hi := integrable_flow_gaussianReal hH V (σ ^ 2)
    have hi' : Integrable (fun x ↦ reducedResolvent H E * flow H x V) μ :=
      hi.const_mul' _
    rw [cfc_integral f (fun _ ↦ 1 / Δ) H hfc (.of_forall hfn) (integrable_const _).2,
      ← integral_mul_const_of_integrable, gaussianAverage, ← integral_const_mul_of_integrable hi,
      ← integral_mul_const_of_integrable hi']
    · exact integral_congr_ae (.of_forall h1)
    · exact integrable_cfc f (fun _ ↦ 1 / Δ) H hfc (.of_forall hfn) (integrable_const _).2
  have h4 : ‖cfc (fun z ↦ ∫ x, f x z ∂μ) H‖ ≤ 1 / Δ * Real.exp (-(Δ * σ) ^ 2 / 2) := by
    refine norm_cfc_le (by positivity) fun z hz ↦ ?_
    obtain ⟨h1, h2⟩ := re_mem_spectrum hH hz
    have h5 : ∫ x, f x z ∂μ = ((z.re - E)⁻¹ * Real.exp (-((z.re - E) * σ) ^ 2 / 2) : ℝ) := by
      have h6 := charFun_gaussianReal (μ := 0) (v := σ ^ 2) (z.re - E)
      rw [charFun_apply_real] at h6
      simp only [hf]
      rw [integral_const_mul]
      push_cast
      push_cast at h6
      congr 1
      refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans (h6.trans ?_)
      · congr 1
        rw [h2]
        simp only [Complex.ofReal_re]
        ring
      · congr 1
        ring
    rw [h5, Complex.norm_real, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rcases h.eq_or_le _ h1 with h4 | h4
    · rw [h4]
      simp only [sub_self, inv_zero, norm_zero, zero_mul]
      positivity
    · refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
      · rw [Real.norm_of_nonneg (inv_nonneg.2 (by linarith)), one_div]
        exact inv_anti₀ hΔ (by linarith)
      · have h7 : Δ * σ ≤ (z.re - E) * σ := mul_le_mul_of_nonneg_right (by linarith) σ.property
        have h8 := pow_le_pow_left₀ (by positivity) h7 2
        linarith
  rw [h3]
  calc _ ≤ 1 / Δ * Real.exp (-(Δ * σ) ^ 2 / 2) * (‖V‖ * 1) :=
        (norm_mul_le _ _).trans (mul_le_mul h4 ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (IsStarProjection.norm_le _ h.isStarProjection_gapProjection)
            (norm_nonneg _))) (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- The part of the generator that leads out of the spectral subspace of `E`. -/
theorem I_smul_one_sub_mul_quasiAdiabaticGenerator_mul (σ : ℝ≥0) (V : 𝒜) :
    Complex.I • ((1 - gapProjection H E) * quasiAdiabaticGenerator σ H V * gapProjection H E) =
      reducedResolvent H E * gaussianAverage σ H V * gapProjection H E -
        reducedResolvent H E * V * gapProjection H E := by
  have h1 := I_smul_lie_quasiAdiabaticGenerator (σ := σ) h.isSelfAdjoint V
  set K := quasiAdiabaticGenerator σ H V
  rw [← sub_mul, ← mul_sub, ← h1, gapProjection, sub_sub_cancel, ← gapProjection, Ring.lie_def,
    mul_smul_comm, smul_mul_assoc]
  congr 1
  have h2 := h.mul_gapProjection
  calc _ = reducedResolvent H E * (H * K * gapProjection H E) -
        (E : ℂ) • (reducedResolvent H E * (K * gapProjection H E)) := by
        simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
    _ = _ := by
        rw [mul_sub, sub_mul, mul_assoc (reducedResolvent H E) (K * H), mul_assoc K H, h2]
        simp only [mul_smul_comm, mul_assoc]

end HasGapAbove

end Filter

/-! ### The flow -/

variable {H V U : ℝ → 𝒜} {E : ℝ → ℝ} {Δ v : ℝ} {σ : ℝ≥0}

theorem continuousOn_quasiAdiabaticGenerator (σ : ℝ≥0) {S : Set ℝ}
    (hs : ∀ s ∈ S, IsSelfAdjoint (H s)) (hH : ContinuousOn H S) (hV : ContinuousOn V S) :
    ContinuousOn (fun s ↦ quasiAdiabaticGenerator σ (H s) (V s)) S := by
  intro s hsS
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Filter.Tendsto (fun t ↦ σ * ‖V t - V s‖ + σ ^ 2 * (‖H t - H s‖ * ‖V s‖))
      (nhdsWithin s S) (nhds 0) := by
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 (hV s hsS)).const_mul (σ : ℝ)
    have h3 := ((tendsto_iff_norm_sub_tendsto_zero.1 (hH s hsS)).mul_const ‖V s‖).const_mul
      ((σ : ℝ) ^ 2)
    simpa using h2.add h3
  exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun t ht ↦
      norm_quasiAdiabaticGenerator_sub_le (hs s hsS) (hs t ht) (V s) (V t)) h1

/-- **A path of Hamiltonians with a uniform gap**: `H` is differentiable on `[0, 1]` with the
continuous derivative `V`, and every `H(s)` has the gap `Δ` above the least point `E(s)` of its
spectrum. Nothing is assumed of `E`, and the spectral subspace of `E(s)` may have any dimension. -/
structure IsUniformlyGappedPath (H V : ℝ → 𝒜) (E : ℝ → ℝ) (Δ : ℝ) : Prop where
  /-- the gap -/
  hasGapAbove : ∀ s ∈ Icc (0 : ℝ) 1, HasGapAbove (H s) (E s) Δ
  /-- the derivative -/
  hasDerivWithinAt : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (V s) (Icc 0 1) s
  /-- the derivative is continuous -/
  continuousOn : ContinuousOn V (Icc 0 1)

namespace IsUniformlyGappedPath

variable (h : IsUniformlyGappedPath H V E Δ)

include h

theorem isSelfAdjoint : ∀ s ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (H s) :=
  fun s hs ↦ (h.hasGapAbove s hs).isSelfAdjoint

theorem isSelfAdjoint_deriv : ∀ s ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (V s) := fun s hs ↦
  (uniqueDiffOn_Icc_zero_one s hs).eq_deriv _ ((h.hasDerivWithinAt s hs).star.congr
    (fun t ht ↦ ((h.isSelfAdjoint t ht).star_eq).symm) (h.isSelfAdjoint s hs).star_eq.symm)
      (h.hasDerivWithinAt s hs)

theorem continuousOn_hamiltonian : ContinuousOn H (Icc 0 1) :=
  fun s hs ↦ (h.hasDerivWithinAt s hs).continuousWithinAt

theorem continuousOn_generator (σ : ℝ≥0) :
    ContinuousOn (fun s ↦ quasiAdiabaticGenerator σ (H s) (V s)) (Icc 0 1) :=
  continuousOn_quasiAdiabaticGenerator σ h.isSelfAdjoint h.continuousOn_hamiltonian h.continuousOn

theorem isSelfAdjoint_generator (σ : ℝ≥0) :
    ∀ s ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (quasiAdiabaticGenerator σ (H s) (V s)) := fun s hs ↦
  isSelfAdjoint_quasiAdiabaticGenerator σ (h.isSelfAdjoint s hs) (h.isSelfAdjoint_deriv s hs)

/-- **The quasi-adiabatic flow.** Let `U` be the propagator of the generators
`K(s) = quasiAdiabaticGenerator σ (H s) (V s)`. There is a unitary `W` that carries the spectral
projection `P(0)` of the least point of the spectrum of `H(0)` into the projection `P(s)` of `H(s)`,
and on the range of `P(0)` the unitary `U(s)` agrees with `W` up to
`s (v/Δ) e^{-Δ² σ² / 2}`, `v` a bound of `‖H'‖`. -/
theorem exists_unitary_intertwining
    (hU : IsPropagator (fun s ↦ quasiAdiabaticGenerator σ (H s) (V s)) U)
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, ‖V s‖ ≤ v) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ W ∈ unitary 𝒜, W * gapProjection (H 0) (E 0) = gapProjection (H s) (E s) * W ∧
      ‖(U s - W) * gapProjection (H 0) (E 0)‖ ≤ v / Δ * Real.exp (-(Δ * σ) ^ 2 / 2) * s := by
  set K : ℝ → 𝒜 := fun s ↦ quasiAdiabaticGenerator σ (H s) (V s)
  set P : ℝ → 𝒜 := fun s ↦ gapProjection (H s) (E s) with hP
  set R : ℝ → 𝒜 := fun s ↦ reducedResolvent (H s) (E s) with hR
  have hΔ : 0 < Δ := (h.hasGapAbove s hs).pos
  have hHc := h.continuousOn_hamiltonian
  have hKc : ContinuousOn K (Icc 0 1) := h.continuousOn_generator σ
  have hKs : ∀ s ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (K s) := h.isSelfAdjoint_generator σ
  have hPc : ContinuousOn P (Icc 0 1) := continuousOn_gapProjection h.hasGapAbove hHc
  have hRc : ContinuousOn R (Icc 0 1) := continuousOn_reducedResolvent h.hasGapAbove hHc
  have hVc := h.continuousOn
  have hPs : ∀ s ∈ Icc (0 : ℝ) 1, IsStarProjection (P s) := fun s hs ↦
    (h.hasGapAbove s hs).isStarProjection_gapProjection
  -- the generator of the exact transport
  set X : ℝ → 𝒜 := fun s ↦
    P s * V s * R s - R s * V s * P s + Complex.I • (P s * K s * P s) with hX
  set G : ℝ → 𝒜 := fun s ↦ -Complex.I • X s with hG
  have hGX : ∀ s, Complex.I • G s = X s := fun s ↦ by
    rw [hG, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hXc : ContinuousOn X (Icc 0 1) := by fun_prop
  have hGc : ContinuousOn G (Icc 0 1) := hXc.const_smul _
  have hGs : ∀ s ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (G s) := fun s hs ↦ by
    have h1 := (hPs s hs).isSelfAdjoint.star_eq
    have h2 : star (R s) = R s := (isSelfAdjoint_reducedResolvent _ _).star_eq
    have h3 := (h.isSelfAdjoint_deriv s hs).star_eq
    have h4 := (hKs s hs).star_eq
    simp only [hG, hX, IsSelfAdjoint, star_smul, star_add, star_sub, star_mul, h1, h2, h3, h4,
      star_neg, Complex.star_def, Complex.conj_I, neg_neg, ← mul_assoc]
    module
  obtain ⟨W, hW⟩ := exists_isPropagator hGc
  have hWu : ∀ s ∈ Icc (0 : ℝ) 1, W s ∈ unitary 𝒜 := fun s hs ↦ hW.mem_unitary hGc hGs hs
  have hWd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W (X s * W s) (Icc 0 1) s := fun s hs ↦
    (hW.hasDerivWithinAt s hs).congr_deriv (by rw [← smul_mul_assoc, hGX])
  -- the exact transport
  have hWP : ∀ s ∈ Icc (0 : ℝ) 1, W s * P 0 = P s * W s := by
    obtain ⟨c, hc⟩ := exists_norm_le_of_continuousOn_Icc hXc
    intro s hs
    refine sub_eq_zero.1 (eq_zero_of_norm_derivWithin_le (f := fun s ↦ W s * P 0 - P s * W s)
      (f' := fun s ↦ X s * (W s * P 0 - P s * W s)) (c := c) (by simp [hW.zero])
      (fun t ht ↦ ?_) (fun t ht ↦ (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hc t ht) (norm_nonneg _))) hs)
    have h1 := hasDerivWithinAt_gapProjection h.hasGapAbove ht (h.hasDerivWithinAt t ht)
    refine (((hWd t ht).mul_const (P 0)).sub (h1.mul (hWd t ht))).congr_deriv ?_
    have h2 : P t * P t = P t := (hPs t ht).isIdempotentElem
    have h3 : R t * P t = 0 := (h.hasGapAbove t ht).reducedResolvent_mul_gapProjection
    have h4 : P t * R t = 0 := (h.hasGapAbove t ht).gapProjection_mul_reducedResolvent
    have h5 : X t * P t = -(R t * V t * P t) + Complex.I • (P t * K t * P t) := by
      simp only [hX, add_mul, sub_mul, smul_mul_assoc, mul_assoc, h2, h3, mul_zero, zero_sub]
    have h6 : P t * X t = P t * V t * R t + Complex.I • (P t * K t * P t) := by
      simp only [hX, mul_add, mul_sub, mul_smul_comm, ← mul_assoc, h2, h4, zero_mul, sub_zero]
    calc _ = X t * W t * P 0 - (P t * X t - (R t * V t * P t + P t * V t * R t)) * W t := by
          noncomm_ring
      _ = X t * W t * P 0 - X t * P t * W t := by
          rw [h5, h6]
          congr 2
          abel
      _ = _ := by noncomm_ring
  refine ⟨W s, hWu s hs, hWP s hs, ?_⟩
  -- the difference of the two generators on the range of the projection
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, Complex.I • (K s * P s) - X s * P s =
      R s * gaussianAverage σ (H s) (V s) * P s := fun s hs ↦ by
    have h1 := (h.hasGapAbove s hs).I_smul_one_sub_mul_quasiAdiabaticGenerator_mul σ (V s)
    have h2 : P s * P s = P s := (hPs s hs).isIdempotentElem
    have h3 : R s * P s = 0 := (h.hasGapAbove s hs).reducedResolvent_mul_gapProjection
    have h5 : X s * P s = -(R s * V s * P s) + Complex.I • (P s * K s * P s) := by
      simp only [hX, add_mul, sub_mul, smul_mul_assoc, mul_assoc, h2, h3, mul_zero, zero_sub]
    rw [sub_mul, sub_mul, one_mul, smul_sub] at h1
    rw [h5, eq_sub_iff_add_eq.1 h1.symm |>.symm]
    abel
  have hKG := norm_sub_zero_le_of_norm_derivWithin_le (f := fun s ↦ star (U s) * W s * P 0)
    (f' := fun s ↦ -(star (U s) * (R s * gaussianAverage σ (H s) (V s) * P s) * W s))
    (c := v / Δ * Real.exp (-(Δ * σ) ^ 2 / 2)) (fun t ht ↦ by
      refine (((hU.hasDerivWithinAt_star hKs ht).mul (hWd t ht)).mul_const (P 0)).congr_deriv ?_
      rw [← hd t ht]
      have h1 := hWP t ht
      calc _ = -(Complex.I • (star (U t) * K t * (W t * P 0))) +
            star (U t) * X t * (W t * P 0) := by
            simp only [add_mul, neg_mul, smul_mul_assoc, mul_assoc]
        _ = _ := by
            rw [h1]
            simp only [mul_sub, sub_mul, neg_sub, mul_smul_comm, smul_mul_assoc, mul_assoc]
            abel) (fun t ht ↦ by
      rw [norm_neg, CStarRing.norm_mul_mem_unitary _ (hWu t ht),
        CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hU.mem_unitary hKc hKs ht))]
      refine ((h.hasGapAbove t ht).norm_reducedResolvent_mul_gaussianAverage_mul_le σ
        (V t)).trans ?_
      have := hv t ht
      gcongr) hs
  have h2 := hU.mem_unitary hKc hKs hs
  rw [hU.zero, hW.zero, star_one, one_mul, one_mul, ← CStarRing.norm_mem_unitary_mul _ h2, mul_sub,
    ← mul_assoc, ← mul_assoc, Unitary.mul_star_self_of_mem h2, one_mul, ← sub_mul,
    ← norm_neg, ← neg_mul, neg_sub] at hKG
  exact hKG

end IsUniformlyGappedPath

end ManyBody

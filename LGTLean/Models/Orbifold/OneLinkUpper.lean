/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.OneLinkLower

/-!
# One `U(1)` orbifold link: the lowest level is `O(m)`

For `H = -½ Δ + (m² / 8) (|z|² - 1)²` on functions of `z ∈ ℂ`, the Hamiltonian of one orbifold link
with gauge group `U(1)`, `level m 0` is the infimum of the Rayleigh quotients of `H` over the
rotation-invariant compactly supported `C¹` functions (`OneLinkForm.lean`). There is a constant `K`
with

  `level m 0 ≤ K m` for all `m ≥ 1`.

The trial function is `T(m (|z|² - 1)²)` for a smooth cutoff `T` with `T(s) = 1` for `s ≤ 1/4` and
`T(s) = 0` for `s ≥ 1/2`. It is supported where `| |z|² - 1 | ≤ m^(-1/2)`, its squared norm is at
least `π m^(-1/2)`, and both energy densities are `O(m)` on a set of area `2 π m^(-1/2)`.

The file also proves the localization formula: for real functions with `A² + B² = 1`,
`|∇(A f)|² + |∇(B f)|² = |∇f|² + (|∇A|² + |∇B|²) |f|²`. Both results enter the upper bound of the
levels of angular momentum `ℓ` in `OneLinkRotor.lean`.

## Main definitions

* `LGT.Orbifold.OneLink.defect₁`, `LGT.Orbifold.OneLink.cut`: the functions `|z|² - 1` and `T`.
* `LGT.Orbifold.OneLink.annular`: the trial function.

## Main results

* `LGT.Orbifold.OneLink.exists_level_zero_le`: the bound `level m 0 ≤ K m`.
* `LGT.Orbifold.OneLink.gradSq_localization`: the localization formula.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace LGT.Orbifold.OneLink

variable {ℓ : ℤ} {ψ f : ℂ → ℂ}

/-! ### Functions of `(|z|² - 1)²` -/

/-- The defect `|z|² - 1`. -/
def defect₁ (z : ℂ) : ℝ := ‖z‖ ^ 2 - 1

theorem contDiff_defect₁ {k : WithTop ℕ∞} : ContDiff ℝ k defect₁ :=
  (contDiff_id.norm_sq ℝ).sub contDiff_const

/-- A smooth cutoff `T` with `T(s) = 1` for `s ≤ 1/4` and `T(s) = 0` for `s ≥ 1/2`. -/
def cut (s : ℝ) : ℝ := Real.smoothTransition (2 - 4 * s)

theorem cut_eq_one {s : ℝ} (h : s ≤ 1 / 4) : cut s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cut_eq_zero {s : ℝ} (h : 1 / 2 ≤ s) : cut s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem contDiff_cut {k : ℕ∞} : ContDiff ℝ k cut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

/-- The area of the annulus `| |z|² - 1 | ≤ δ` is `2 π δ`, for `0 ≤ δ ≤ 1`. -/
theorem volume_annulus {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    volume.real {z : ℂ | |defect₁ z| ≤ δ} = 2 * Real.pi * δ := by
  have hs : {z : ℂ | |defect₁ z| ≤ δ} =
      Metric.closedBall 0 √(1 + δ) \ Metric.ball 0 √(1 - δ) := by
    ext z
    rw [mem_ofPred_eq, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt,
      Real.le_sqrt (norm_nonneg _) (by linarith), Real.sqrt_le_left (norm_nonneg _), abs_le,
      defect₁]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
  have hb : ∀ r : ℝ, 0 ≤ r → volume.real (Metric.closedBall (0 : ℂ) √r) = Real.pi * r ∧
      volume.real (Metric.ball (0 : ℂ) √r) = Real.pi * r := by
    intro r hr
    have : √r ^ 2 = r := Real.sq_sqrt hr
    constructor
    · rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (Real.sqrt_nonneg _), this]
      simp [mul_comm]
    · rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (Real.sqrt_nonneg _), this]
      simp [mul_comm]
  have hsub : Metric.ball (0 : ℂ) √(1 - δ) ⊆ Metric.closedBall 0 √(1 + δ) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
      (Real.sqrt_le_sqrt (by linarith)))
  rw [hs, measureReal_sdiff hsub measurableSet_ball measure_closedBall_lt_top.ne,
    (hb _ (by linarith)).1, (hb _ (by linarith)).2]
  ring

/-- The derivative of `z ↦ h(m (|z|² - 1)²)` in the direction `v` is
`h'(m (|z|² - 1)²) · 2 m (|z|² - 1) · 2 ⟨z, v⟩`. -/
theorem fderiv_radial {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (m : ℝ) (z v : ℂ) :
    fderiv ℝ (fun z ↦ ((h (m * defect₁ z ^ 2) : ℝ) : ℂ)) z v =
      ((deriv h (m * defect₁ z ^ 2) * (m * (2 * defect₁ z * (2 * inner ℝ z v))) : ℝ) : ℂ) := by
  have h1 : HasFDerivAt defect₁ (2 • (innerSL ℝ z)) z := by
    have h0 : HasFDerivAt (fun x : ℂ ↦ ‖x‖ ^ 2) (2 • (innerSL ℝ z)) z := by
      simpa using (hasFDerivAt_id (𝕜 := ℝ) z).norm_sq
    exact h0.sub_const 1
  have h2 := (hh.differentiable one_ne_zero (m * defect₁ z ^ 2)).hasDerivAt.comp_hasFDerivAt z
    ((h1.pow 2).const_mul m)
  have h3 := (Complex.ofRealCLM.hasFDerivAt.comp z h2).fderiv
  have h4 : fderiv ℝ (fun z ↦ ((h (m * defect₁ z ^ 2) : ℝ) : ℂ)) z = _ := h3
  rw [h4]
  simp
  ring

/-- The squared gradient of `z ↦ h(m (|z|² - 1)²)` is
`16 m² h'(m (|z|² - 1)²)² (|z|² - 1)² |z|²`. -/
theorem gradSq_radial {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (m : ℝ) (z : ℂ) :
    gradSq (fun z ↦ ((h (m * defect₁ z ^ 2) : ℝ) : ℂ)) z =
      16 * m ^ 2 * deriv h (m * defect₁ z ^ 2) ^ 2 * defect₁ z ^ 2 * ‖z‖ ^ 2 := by
  have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [gradSq, fderiv_radial hh, fderiv_radial hh, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, h1]
  simp [Complex.inner]
  ring

/-! ### The level of angular momentum zero is `O(m)` -/

/-- The derivative of the cutoff `T` is bounded on `[0, ∞)`. -/
theorem exists_deriv_cut_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ s, 0 ≤ s → |deriv cut s| ≤ B := by
  have hc : Continuous (deriv cut) := (contDiff_cut (k := 1)).continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  refine ⟨B, hB0, fun s hs ↦ ?_⟩
  rcases le_or_gt s 1 with h | h
  · exact hB s ⟨hs, h⟩
  · have : cut =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [lt_mem_nhds h] with y hy using cut_eq_zero (by linarith)
    rw [this.deriv_eq]
    simpa using hB0

theorem deriv_cut_eq_zero {s : ℝ} (h : 1 / 2 < s) : deriv cut s = 0 := by
  have : cut =ᶠ[𝓝 s] fun _ ↦ 0 := by
    filter_upwards [lt_mem_nhds h] with y hy using cut_eq_zero hy.le
  rw [this.deriv_eq]
  simp

/-- The trial function `T(m (|z|² - 1)²)`, supported in the annulus `| |z|² - 1 | ≤ m^(-1/2)`. -/
def annular (m : ℝ) (z : ℂ) : ℂ := ((cut (m * defect₁ z ^ 2) : ℝ) : ℂ)

theorem isTrial_annular {m : ℝ} (hm : 1 ≤ m) : IsTrial 0 (annular m) where
  contDiff := Complex.ofRealCLM.contDiff.comp ((contDiff_cut (k := 1)).comp
    (contDiff_const.mul (contDiff_defect₁.pow 2)))
  hasCompactSupport := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2) fun z hz ↦ ?_
    rw [mem_closedBall_zero_iff, not_le] at hz
    have h1 : 1 ≤ defect₁ z := by unfold defect₁; nlinarith
    rw [annular, cut_eq_zero (by nlinarith), Complex.ofReal_zero]
  equivariant w z hw := by simp [annular, defect₁, hw]

/-- **The lowest level of angular momentum zero is `O(m)`**: there is `K ≥ 0` such that, for all
`m ≥ 1`, the trial function `annular m` is not zero and `level m 0 ≤ K m`. -/
theorem exists_level_zero_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℝ, 1 ≤ m →
    0 < normSq (annular m) ∧ level m 0 ≤ K * m := by
  obtain ⟨B, hB0, hB⟩ := exists_deriv_cut_bound
  refine ⟨2 * (8 * B ^ 2 + 1), by positivity, fun m hm ↦ ?_⟩
  have hm0 : 0 < m := by linarith
  have ht := isTrial_annular hm
  set q := √m with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hm0
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 hm
  have hq2 : q ^ 2 = m := Real.sq_sqrt hm0.le
  set S₁ : Set ℂ := {z | |defect₁ z| ≤ 1 / (2 * q)} with hS₁
  set S₂ : Set ℂ := {z | |defect₁ z| ≤ 1 / q} with hS₂
  have hd : Continuous defect₁ := (contDiff_defect₁ (k := 0)).continuous
  have hm1 : MeasurableSet S₁ := (isClosed_le hd.abs continuous_const).measurableSet
  have hm2 : MeasurableSet S₂ := (isClosed_le hd.abs continuous_const).measurableSet
  have hv1 : volume.real S₁ = Real.pi / q := by
    rw [hS₁, volume_annulus (by positivity) (by
      rw [div_le_one (by positivity)]; linarith)]; field_simp
  have hv2 : volume.real S₂ = 2 * Real.pi / q := by
    rw [hS₂, volume_annulus (by positivity) (by rwa [div_le_one hq0])]; field_simp
  have hf1 : volume S₁ ≠ ⊤ := fun h ↦ by
    have : volume.real S₁ = 0 := by rw [Measure.real, h]; rfl
    rw [hv1] at this
    exact (by positivity : Real.pi / q ≠ 0) this
  have hf2 : volume S₂ ≠ ⊤ := fun h ↦ by
    have : volume.real S₂ = 0 := by rw [Measure.real, h]; rfl
    rw [hv2] at this
    exact (by positivity : 2 * Real.pi / q ≠ 0) this
  have hN : Real.pi / q ≤ normSq (annular m) := by
    have hi := integrable_norm_sq ht.contDiff ht.hasCompactSupport
    calc Real.pi / q = ∫ _z in S₁, (1 : ℝ) := by rw [setIntegral_const, hv1]; simp
      _ ≤ ∫ z in S₁, ‖annular m z‖ ^ 2 := by
          refine setIntegral_mono_on (integrableOn_const hf1) hi.integrableOn hm1 fun z hz ↦ ?_
          have h1 : defect₁ z ^ 2 ≤ (1 / (2 * q)) ^ 2 := by
            rw [← sq_abs (defect₁ z)]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
          have h2 : m * (1 / (2 * q)) ^ 2 = 1 / 4 := by rw [← hq2]; field_simp; norm_num
          rw [annular, cut_eq_one (by nlinarith [mul_le_mul_of_nonneg_left h1 hm0.le])]
          simp
      _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hN0 : 0 < normSq (annular m) := lt_of_lt_of_le (by positivity) hN
  refine ⟨hN0, level_le ht hN0 ?_⟩
  have hE : energy 1 m (annular m) ≤ ∫ z in S₂, (8 * B ^ 2 + 1) * m := by
    rw [← integral_indicator hm2]
    refine integral_mono (integrable_energy ht.contDiff ht.hasCompactSupport _ _)
      ((integrable_indicator_iff hm2).2 (integrableOn_const hf2)) fun z ↦ ?_
    simp only
    have hg : gradSq (annular m) z = _ := gradSq_radial (contDiff_cut (k := 1)) m z
    rw [hg]
    set y := m * defect₁ z ^ 2 with hy
    have hy0 : 0 ≤ y := by positivity
    have hx : ‖z‖ ^ 2 - 1 = defect₁ z := rfl
    rw [hx]
    by_cases hz : z ∈ S₂
    · rw [indicator_of_mem hz]
      rcases le_or_gt y (1 / 2) with h | h
      · have h1 : deriv cut y ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs (deriv cut y)]; exact pow_le_pow_left₀ (abs_nonneg _) (hB y hy0) 2
        have h2 : ‖z‖ ^ 2 ≤ 2 := by
          have h3 : |defect₁ z| ≤ 1 := (show |defect₁ z| ≤ 1 / q from hz).trans
            (by rwa [div_le_one hq0])
          have := (abs_le.1 h3).2
          unfold defect₁ at this
          linarith
        have h4 : ‖annular m z‖ ^ 2 ≤ 1 := by
          rw [annular, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          exact pow_le_one₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
        have h5 : 1 / 2 * (16 * m ^ 2 * deriv cut y ^ 2 * defect₁ z ^ 2 * ‖z‖ ^ 2) =
            8 * m * (deriv cut y ^ 2 * (y * ‖z‖ ^ 2)) := by rw [hy]; ring
        have h6 : y * ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
        have h7 : deriv cut y ^ 2 * (y * ‖z‖ ^ 2) ≤ B ^ 2 * 1 := by gcongr
        have h8 : m ^ 2 / 8 * defect₁ z ^ 2 * ‖annular m z‖ ^ 2 ≤ m := by
          have : m ^ 2 / 8 * defect₁ z ^ 2 = m / 8 * y := by rw [hy]; ring
          rw [this]
          calc _ ≤ m / 8 * (1 / 2) * 1 := by gcongr
            _ ≤ m := by linarith
        rw [h5]
        nlinarith
      · rw [deriv_cut_eq_zero h, annular, ← hy, cut_eq_zero h.le]
        have : 0 ≤ (8 * B ^ 2 + 1) * m := by positivity
        simpa using this
    · rw [indicator_of_notMem hz]
      have h1 : 1 / q < |defect₁ z| := not_le.1 hz
      have h2 : 1 / 2 < y := by
        have h3 : (1 / q) ^ 2 < defect₁ z ^ 2 := by
          rw [← sq_abs (defect₁ z)]; exact pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
        have h4 : m * (1 / q) ^ 2 = 1 := by rw [← hq2]; field_simp
        nlinarith [mul_lt_mul_of_pos_left h3 hm0]
      rw [deriv_cut_eq_zero h2, annular, ← hy, cut_eq_zero h2.le]
      simp
  rw [setIntegral_const, hv2, smul_eq_mul] at hE
  refine hE.trans ?_
  calc _ = 2 * (8 * B ^ 2 + 1) * m * (Real.pi / q) := by ring
    _ ≤ _ := by gcongr

/-! ### Localization -/

/-- **The localization formula**: for real `C¹` functions with `A² + B² = 1` and a `C¹` function
`f`, `|∇(A f)|² + |∇(B f)|² = |∇f|² + (|∇A|² + |∇B|²) |f|²`. -/
theorem gradSq_localization {A B : ℂ → ℝ} (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hAB : ∀ z, A z ^ 2 + B z ^ 2 = 1) (hf : ContDiff ℝ 1 f) (z : ℂ) :
    gradSq (fun z ↦ (A z : ℂ) * f z) z + gradSq (fun z ↦ (B z : ℂ) * f z) z =
      gradSq f z + (gradSq (fun z ↦ (A z : ℂ)) z + gradSq (fun z ↦ (B z : ℂ)) z) *
        ‖f z‖ ^ 2 := by
  have hdA := (hA.differentiable one_ne_zero z).hasFDerivAt
  have hdB := (hB.differentiable one_ne_zero z).hasFDerivAt
  have hdf := (hf.differentiable one_ne_zero z).hasFDerivAt
  have key : ∀ C : ℂ → ℝ, HasFDerivAt C (fderiv ℝ C z) z → ∀ v,
      fderiv ℝ (fun z ↦ (C z : ℂ) * f z) z v =
        C z * fderiv ℝ f z v + (fderiv ℝ C z v : ℂ) * f z ∧
      fderiv ℝ (fun z ↦ (C z : ℂ)) z v = (fderiv ℝ C z v : ℂ) := by
    intro C hC v
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp z hC
    have h2 : fderiv ℝ (fun z ↦ (C z : ℂ)) z = _ := h1.fderiv
    have h3 : fderiv ℝ (fun z ↦ (C z : ℂ) * f z) z = _ := (h1.mul hdf).fderiv
    constructor
    · rw [h3]
      simp
      ring
    · rw [h2]; simp
  have horth : ∀ v, A z * fderiv ℝ A z v + B z * fderiv ℝ B z v = 0 := by
    intro v
    have h1 := (hdA.pow 2).add (hdB.pow 2)
    have h2 : (fun z ↦ A z ^ 2 + B z ^ 2) = fun _ ↦ (1 : ℝ) := funext hAB
    have h3 : HasFDerivAt (fun z ↦ A z ^ 2 + B z ^ 2) _ z := h1
    rw [h2] at h3
    have h4 := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) (h3.unique (hasFDerivAt_const 1 z))
    simp at h4
    linarith
  have hid : ∀ (a b α β : ℝ) (p w : ℂ), a ^ 2 + b ^ 2 = 1 → a * α + b * β = 0 →
      ‖(a : ℂ) * p + (α : ℂ) * w‖ ^ 2 + ‖(b : ℂ) * p + (β : ℂ) * w‖ ^ 2 =
        ‖p‖ ^ 2 + (‖(α : ℂ)‖ ^ 2 + ‖(β : ℂ)‖ ^ 2) * ‖w‖ ^ 2 := by
    intro a b α β p w h1 h2
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (p.re ^ 2 + p.im ^ 2) * h1 + 2 * (p.re * w.re + p.im * w.im) * h2
  have e1 := hid _ _ _ _ (fderiv ℝ f z 1) (f z) (hAB z) (horth 1)
  have e2 := hid _ _ _ _ (fderiv ℝ f z Complex.I) (f z) (hAB z) (horth Complex.I)
  simp only [gradSq, (key A hdA _).1, (key B hdB _).1, (key A hdA _).2, (key B hdB _).2]
  linarith

end LGT.Orbifold.OneLink

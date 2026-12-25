/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.LinkOrbit
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The distribution of the determinant near one

For the flat measure on complex matrices, the integral of `exp (-β |det Z - 1|²)` is of order `1/β`,
from above with the weight `exp (-‖Z Zᴴ - 1‖²)` and from below on every neighbourhood of the
unitary group. Hence the two integrals are comparable uniformly in `β ≥ 1`
(`LGT.Orbifold.exists_integral_det_le`). This makes the infinite-mass limit uniform in the ratio of
the two masses of arXiv:2506.00755v4, `eq:deltaS_orbifold`.

The proof multiplies one row of `Z` by `λ ∈ ℂ` near `1`, which multiplies the determinant by `λ`,
and integrates over `λ`.
-/

open Matrix MeasureTheory Set Filter
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false

noncomputable section

namespace LGT.Orbifold

/-! ### Changes of variables with bounded distortion -/

section Distortion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A linear change of variables multiplies integrals by a constant that is bounded above and below
in terms of the distortion of the norm. -/
theorem exists_integral_comp_bounds {k : ℝ} (hk : 0 < k) :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ ∀ e : E ≃L[ℝ] E, (∀ x, ‖e x‖ ≤ k * ‖x‖) →
      (∀ x, ‖x‖ ≤ k * ‖e x‖) → ∃ c, c₀ ≤ c ∧ c ≤ c₁ ∧ ∀ g : E → ℝ,
        (∫ x, g (e x) ∂μ = c * ∫ x, g x ∂μ) ∧
          (Integrable g μ → Integrable (fun x ↦ g (e x)) μ) := by
  set B : ℝ → ℝ := fun r ↦ μ.real (Metric.closedBall 0 r) with hB
  have hfin : ∀ r, μ (Metric.closedBall (0 : E) r) ≠ ⊤ := fun r ↦ measure_closedBall_lt_top.ne
  have hpos : ∀ r, 0 < r → 0 < B r := fun r hr ↦
    ENNReal.toReal_pos (Metric.measure_closedBall_pos μ _ hr).ne' (hfin r)
  refine ⟨B 1 / B k, B k / B 1, div_pos (hpos 1 one_pos) (hpos k hk),
    div_pos (hpos k hk) (hpos 1 one_pos), fun e he he' ↦ ?_⟩
  have hm : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  set c := (μ.map e).addHaarScalarFactor μ
  have hc : μ.map e = c • μ := Measure.isAddLeftInvariant_eq_smul (μ.map e) μ
  have hreal : ∀ r, μ.real (e ⁻¹' Metric.closedBall 0 r) = c * B r := by
    intro r
    have h : (μ.map e) (Metric.closedBall 0 r) = (c • μ) (Metric.closedBall 0 r) := by rw [hc]
    rw [Measure.map_apply e.continuous.measurable measurableSet_closedBall] at h
    rw [Measure.real, h, _root_.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul]
    rfl
  refine ⟨c, ?_, ?_, fun g ↦ ?_⟩
  · rw [div_le_iff₀ (hpos k hk), ← hreal]
    have hsub : Metric.closedBall (0 : E) 1 ⊆ e ⁻¹' Metric.closedBall 0 k := fun x hx ↦ by
      rw [mem_preimage, mem_closedBall_zero_iff]
      exact (he x).trans (mul_le_of_le_one_right hk.le (mem_closedBall_zero_iff.1 hx))
    refine measureReal_mono hsub ?_
    refine ((measure_mono fun x hx ↦ ?_).trans_lt
      (measure_closedBall_lt_top (x := (0 : E)) (r := k * k))).ne
    rw [mem_preimage, mem_closedBall_zero_iff] at hx
    rw [mem_closedBall_zero_iff]
    exact (he' x).trans (by gcongr)
  · rw [le_div_iff₀ (hpos 1 one_pos), ← hreal]
    refine measureReal_mono (fun x hx ↦ ?_) (hfin k)
    rw [mem_preimage, mem_closedBall_zero_iff] at hx
    rw [mem_closedBall_zero_iff]
    exact (he' x).trans (mul_le_of_le_one_right hk.le hx)
  · have hem : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    constructor
    · rw [← hem.integral_map, hc, integral_smul_nnreal_measure]
      rfl
    · intro hg
      have h : Integrable g (μ.map e) := by rw [hc]; exact hg.smul_measure_nnreal
      exact hem.integrable_map_iff.1 h

end Distortion

/-! ### Gaussian integrals over a disc -/

/-- `∫ exp (-β |λ d - 1|²) dλ` over the disc of radius `1/2` around `1` is at most `K / β`,
uniformly in `d`. -/
theorem exists_disc_integral_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ β : ℝ, 1 ≤ β → ∀ d : ℂ,
    ∫ z in Metric.closedBall (1 : ℂ) (1 / 2), Real.exp (-(β * ‖z * d - 1‖ ^ 2)) ≤ K / β := by
  have hint := integrable_exp_neg_norm_sq (volume : Measure ℂ)
  set K₀ := ∫ w : ℂ, Real.exp (-‖w‖ ^ 2) with hK₀
  have hK₀0 : 0 ≤ K₀ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  set b := volume.real (Metric.closedBall (1 : ℂ) (1 / 2))
  have hb : 0 ≤ b := measureReal_nonneg
  refine ⟨4 * K₀ + 16 * b, by positivity, fun β hβ d ↦ ?_⟩
  have hβ0 : 0 < β := by linarith
  rcases le_or_gt (1 / 2) ‖d‖ with hd | hd
  · have hd0 : d ≠ 0 := by rintro rfl; norm_num at hd
    set R := √β / 2 with hR
    have hR0 : 0 < R := by positivity
    have hR2 : R ^ 2 = β / 4 := by rw [hR, div_pow, Real.sq_sqrt hβ0.le]; norm_num
    have h1 : ∀ z : ℂ, Real.exp (-(β * ‖z * d - 1‖ ^ 2)) ≤
        Real.exp (-‖R • (z - d⁻¹)‖ ^ 2) := by
      intro z
      have h2 : z * d - 1 = d * (z - d⁻¹) := by field_simp
      rw [h2, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hR0, mul_pow, mul_pow, hR2]
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have h3 : 1 / 4 ≤ ‖d‖ ^ 2 := by nlinarith
      have h4 : 0 ≤ β * ‖z - d⁻¹‖ ^ 2 := by positivity
      nlinarith
    have h5 : Integrable fun z : ℂ ↦ Real.exp (-‖R • (z - d⁻¹)‖ ^ 2) :=
      (hint.comp_smul hR0.ne').comp_sub_right d⁻¹
    have h6 : ∫ z : ℂ, Real.exp (-‖R • (z - d⁻¹)‖ ^ 2) = K₀ * 4 / β := by
      rw [integral_sub_right_eq_self (fun z : ℂ ↦ Real.exp (-‖R • z‖ ^ 2)) d⁻¹,
        Measure.integral_comp_smul_of_nonneg volume (fun w : ℂ ↦ Real.exp (-‖w‖ ^ 2)) R
          (hR := hR0.le), Complex.finrank_real_complex, hR2, smul_eq_mul, ← hK₀]
      field_simp
    calc _ ≤ ∫ z in Metric.closedBall (1 : ℂ) (1 / 2), Real.exp (-‖R • (z - d⁻¹)‖ ^ 2) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
            h5.integrableOn (Eventually.of_forall h1)
      _ ≤ ∫ z : ℂ, Real.exp (-‖R • (z - d⁻¹)‖ ^ 2) :=
          setIntegral_le_integral h5 (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      _ ≤ _ := by rw [h6]; gcongr; linarith
  · have h1 : ∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 2),
        ‖Real.exp (-(β * ‖z * d - 1‖ ^ 2))‖ ≤ 16 / β := by
      intro z hz
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have h2 : ‖z‖ ≤ 3 / 2 := by
        have := norm_le_norm_add_norm_sub' z 1
        rw [mem_closedBall_iff_norm] at hz
        rw [norm_one] at this
        linarith
      have h3 : 1 / 4 ≤ ‖z * d - 1‖ := by
        have h4 : ‖z * d‖ ≤ 3 / 4 := by
          rw [norm_mul]; nlinarith [norm_nonneg z, norm_nonneg d]
        have := norm_sub_norm_le 1 (z * d)
        rw [norm_one, norm_sub_rev] at this
        linarith
      have h5 : β / 16 ≤ β * ‖z * d - 1‖ ^ 2 := by nlinarith [sq_nonneg (‖z * d - 1‖ - 1 / 4)]
      calc _ ≤ Real.exp (-(β / 16)) := Real.exp_le_exp.2 (neg_le_neg h5)
        _ ≤ _ := by
          rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) hβ0]
          have := Real.add_one_le_exp (β / 16)
          linarith
    have h := norm_setIntegral_le_of_norm_le_const
      (measure_closedBall_lt_top (μ := (volume : Measure ℂ)) (x := 1) (r := 1 / 2)) h1
    refine (le_abs_self _).trans (h.trans ?_)
    rw [div_mul_eq_mul_div]
    gcongr
    change 16 * b ≤ _
    linarith

/-- The same integral over the disc of radius `ρ` is at least `K / β` for `d` near `1`. -/
theorem exists_le_disc_integral {ρ : ℝ} (hρ : 0 < ρ) : ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, 1 ≤ β →
    ∀ d : ℂ, d ≠ 0 → ‖d‖ ≤ 2 → ‖d⁻¹ - 1‖ ≤ ρ / 2 →
      K / β ≤ ∫ z in Metric.closedBall (1 : ℂ) ρ, Real.exp (-(β * ‖z * d - 1‖ ^ 2)) := by
  refine ⟨Real.exp (-ρ ^ 2) * (Real.pi * (ρ / 2) ^ 2), by positivity, fun β hβ d hd0 hd hd1 ↦ ?_⟩
  have hβ0 : 0 < β := by linarith
  set r := ρ / 2 / √β with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ ρ / 2 := div_le_self (by positivity) (Real.one_le_sqrt.2 hβ)
  have hr2 : β * r ^ 2 = (ρ / 2) ^ 2 := by
    rw [hr, div_pow, Real.sq_sqrt hβ0.le]; field_simp
  have hsub : Metric.closedBall d⁻¹ r ⊆ Metric.closedBall (1 : ℂ) ρ :=
    Metric.closedBall_subset_closedBall' (by rw [dist_eq_norm]; linarith)
  have hcont : Continuous fun z : ℂ ↦ Real.exp (-(β * ‖z * d - 1‖ ^ 2)) := by fun_prop
  have hvol : volume.real (Metric.closedBall d⁻¹ r) = Real.pi * r ^ 2 := by
    rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr0.le]
    simp [mul_comm]
  calc _ = ∫ _z in Metric.closedBall d⁻¹ r, Real.exp (-ρ ^ 2) := by
        rw [setIntegral_const, hvol, smul_eq_mul, ← hr2]; field_simp
    _ ≤ ∫ z in Metric.closedBall d⁻¹ r, Real.exp (-(β * ‖z * d - 1‖ ^ 2)) := by
        refine setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
          (hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
          measurableSet_closedBall fun z hz ↦ Real.exp_le_exp.2 (neg_le_neg ?_)
        have h2 : z * d - 1 = d * (z - d⁻¹) := by field_simp
        rw [mem_closedBall_iff_norm] at hz
        rw [h2, norm_mul]
        calc β * (‖d‖ * ‖z - d⁻¹‖) ^ 2 ≤ β * (2 * r) ^ 2 := by gcongr
          _ = 4 * (β * r ^ 2) := by ring
          _ = _ := by rw [hr2]; ring
    _ ≤ _ := setIntegral_mono_set
        (hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) (Eventually.of_forall hsub)

/-! ### Multiplication of one row -/

section Row

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The diagonal matrix with entry `z` at `i` and `1` elsewhere. -/
def rowMatrix (i : n) (z : ℂ) : Matrix n n ℂ := diagonal (Function.update 1 i z)

theorem rowMatrix_mul (i : n) (z w : ℂ) : rowMatrix i z * rowMatrix i w = rowMatrix i (z * w) := by
  rw [rowMatrix, rowMatrix, rowMatrix, diagonal_mul_diagonal]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

omit [Fintype n] in
theorem rowMatrix_one (i : n) : rowMatrix i 1 = 1 := by
  have h : Function.update (1 : n → ℂ) i 1 = fun _ ↦ 1 := Function.update_eq_self i (1 : n → ℂ)
  rw [rowMatrix, h, diagonal_one]

theorem det_rowMatrix_mul (i : n) (z : ℂ) (Z : Matrix n n ℂ) :
    (rowMatrix i z * Z).det = z * Z.det := by
  rw [det_mul, rowMatrix, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
  simp

omit [Fintype n] in
theorem continuous_rowMatrix (i : n) : Continuous (rowMatrix i) :=
  (continuous_const.update i continuous_id).matrix_diagonal

/-- Multiplication of a row by a nonzero number, as a linear equivalence. -/
def rowEquiv (i : n) (z : ℂ) (hz : z ≠ 0) : Matrix n n ℂ ≃L[ℝ] Matrix n n ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun Z ↦ rowMatrix i z * Z
      map_add' := Matrix.mul_add _
      map_smul' := fun r Z ↦ Matrix.mul_smul _ _ _
      invFun := fun Z ↦ rowMatrix i z⁻¹ * Z
      left_inv := fun Z ↦ by
        change rowMatrix i z⁻¹ * (rowMatrix i z * Z) = Z
        rw [← Matrix.mul_assoc, rowMatrix_mul, inv_mul_cancel₀ hz, rowMatrix_one, Matrix.one_mul]
      right_inv := fun Z ↦ by
        change rowMatrix i z * (rowMatrix i z⁻¹ * Z) = Z
        rw [← Matrix.mul_assoc, rowMatrix_mul, mul_inv_cancel₀ hz, rowMatrix_one,
          Matrix.one_mul] }

theorem rowEquiv_apply (i : n) (z : ℂ) (hz : z ≠ 0) (Z : Matrix n n ℂ) :
    rowEquiv i z hz Z = rowMatrix i z * Z := rfl

theorem ne_zero_of_mem_disc {z : ℂ} (hz : z ∈ Metric.closedBall (1 : ℂ) (1 / 2)) :
    z ≠ 0 ∧ ‖z‖ ≤ 2 ∧ ‖z⁻¹‖ ≤ 2 := by
  rw [mem_closedBall_iff_norm] at hz
  have h1 := norm_sub_norm_le 1 z
  have h2 := norm_le_norm_add_norm_sub' z 1
  rw [norm_one] at h1 h2
  rw [norm_sub_rev] at h1
  have h3 : 1 / 2 ≤ ‖z‖ := by linarith
  have h4 : 0 < ‖z‖ := by linarith
  refine ⟨norm_pos_iff.1 h4, by linarith, ?_⟩
  rw [norm_inv, inv_le_comm₀ h4 two_pos]
  linarith

/-- The distortion of the norm by the multiplication of a row by `z`, `|z - 1| ≤ 1/2`. -/
theorem exists_row_distortion (i : n) : ∃ k : ℝ, 0 < k ∧ ∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 2),
    ∀ Z : Matrix n n ℂ, ‖rowMatrix i z * Z‖ ≤ k * ‖Z‖ ∧ ‖Z‖ ≤ k * ‖rowMatrix i z * Z‖ := by
  obtain ⟨k, hk⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    (continuous_rowMatrix i).continuousOn
  have hk0 : 0 ≤ k := (norm_nonneg _).trans (hk 0 (Metric.mem_closedBall_self (by norm_num)))
  refine ⟨k + 1, by linarith, fun z hz Z ↦ ?_⟩
  obtain ⟨h0, h1, h2⟩ := ne_zero_of_mem_disc hz
  have key : ∀ w : ℂ, ‖w‖ ≤ 2 → ∀ A : Matrix n n ℂ, ‖rowMatrix i w * A‖ ≤ (k + 1) * ‖A‖ := by
    intro w hw A
    have := hk w (mem_closedBall_zero_iff.2 hw)
    refine (norm_mul_le _ _).trans ?_
    gcongr
    linarith
  refine ⟨key z h1 Z, ?_⟩
  have h3 := key z⁻¹ h2 (rowMatrix i z * Z)
  rwa [← Matrix.mul_assoc, rowMatrix_mul, inv_mul_cancel₀ h0, rowMatrix_one, Matrix.one_mul] at h3

/-! ### The two bounds -/

variable [Nonempty n] (μ : Measure (Matrix n n ℂ)) [μ.IsAddHaarMeasure]

omit [Nonempty n] in
theorem integrable_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun Z : Matrix n n ℂ ↦ Real.exp (-(a * ‖Z‖ ^ 2))) μ := by
  have h := (integrable_exp_neg_norm_sq μ).comp_smul (Real.sqrt_pos.2 ha).ne'
  refine h.congr (Eventually.of_forall fun Z ↦ ?_)
  simp only
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ha.le]

theorem exists_integral_det_upper : ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 1 ≤ β →
    ∫ Z : Matrix n n ℂ, Real.exp (-(‖defect Z‖ ^ 2 + β * ‖Z.det - 1‖ ^ 2)) ∂μ ≤ C / β := by
  let i : n := Classical.arbitrary n
  obtain ⟨k, hk, hkd⟩ := exists_row_distortion i
  obtain ⟨c₀, c₁, hc₀, -, hcomp⟩ := exists_integral_comp_bounds μ hk
  obtain ⟨K, hK0, hK⟩ := exists_disc_integral_le
  set B : Set ℂ := Metric.closedBall 1 (1 / 2) with hB
  have hBfin : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  set b := volume.real B with hb
  have hb0 : 0 < b := ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ (by norm_num)).ne' hBfin
  set e := Real.exp (3 * ‖(1 : Matrix n n ℂ)‖ ^ 2) with he
  set a := 2 / k ^ 2 with ha
  have ha0 : 0 < a := by positivity
  set H : Matrix n n ℂ → ℝ := fun Z ↦ e * Real.exp (-(a * ‖Z‖ ^ 2)) with hH
  have hHi : Integrable H μ := (integrable_exp_neg_mul_norm_sq μ ha0).const_mul e
  have hH0 : ∀ Z, 0 ≤ H Z := fun Z ↦ by positivity
  have hHint : 0 ≤ ∫ Z, H Z ∂μ := integral_nonneg hH0
  refine ⟨(∫ Z, H Z ∂μ) * K / (b * c₀), by positivity, fun β hβ ↦ ?_⟩
  have hβ0 : 0 < β := by linarith
  set I := ∫ Z : Matrix n n ℂ, Real.exp (-(‖defect Z‖ ^ 2 + β * ‖Z.det - 1‖ ^ 2)) ∂μ
  have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let φ : ℂ → Matrix n n ℂ → ℝ := fun z Z ↦ Real.exp (-(β * ‖z * Z.det - 1‖ ^ 2))
  have hdet : Continuous (det : Matrix n n ℂ → ℂ) := (contDiff_matrix_det (m := 0)).continuous
  have hφc : Continuous fun p : ℂ × Matrix n n ℂ ↦ φ p.1 p.2 := by
    have : Continuous fun p : ℂ × Matrix n n ℂ ↦ p.2.det := hdet.comp continuous_snd
    fun_prop
  have hφ1 : ∀ z Z, ‖φ z Z‖ ≤ 1 := fun z Z ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hprod : Integrable (fun p : ℂ × Matrix n n ℂ ↦ H p.2 * φ p.1 p.2)
      ((volume.restrict B).prod μ) := by
    have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hBfin.lt_top⟩
    exact (hHi.comp_snd _).mul_bdd (c := 1) hφc.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ hφ1 _ _)
  have h1 : ∀ z ∈ B, c₀ * I ≤ ∫ Z, H Z * φ z Z ∂μ := by
    intro z hz
    have hz0 := (ne_zero_of_mem_disc hz).1
    obtain ⟨c, hc1, -, hc3⟩ := hcomp (rowEquiv i z hz0) (fun Z ↦ (hkd z hz Z).1)
      fun Z ↦ (hkd z hz Z).2
    have h2 := (hc3 fun Z ↦ Real.exp (-(‖defect Z‖ ^ 2 + β * ‖Z.det - 1‖ ^ 2))).1
    refine (mul_le_mul_of_nonneg_right hc1 hI0).trans (h2.symm.le.trans ?_)
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (hHi.mul_bdd (c := 1) (hφc.comp (by fun_prop :
        Continuous fun Z : Matrix n n ℂ ↦ (z, Z))).aestronglyMeasurable
        (Eventually.of_forall fun Z ↦ hφ1 _ _)) (Eventually.of_forall fun Z ↦ ?_)
    simp only [rowEquiv_apply, det_rowMatrix_mul, H, φ]
    rw [he, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 := two_mul_norm_sq_le (κ := 0) le_rfl (rowMatrix i z * Z)
    rw [linkPotential, zero_mul, add_zero] at h3
    have h4 : a * ‖Z‖ ^ 2 ≤ 2 * ‖rowMatrix i z * Z‖ ^ 2 := by
      have h5 : ‖Z‖ ^ 2 ≤ (k * ‖rowMatrix i z * Z‖) ^ 2 := by gcongr; exact (hkd z hz Z).2
      rw [ha, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have h2 : b * (c₀ * I) ≤ ∫ z in B, ∫ Z, H Z * φ z Z ∂μ := by
    calc b * (c₀ * I) = ∫ _z in B, c₀ * I := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ _ := setIntegral_mono_on (integrableOn_const hBfin) hprod.integral_prod_left
          measurableSet_closedBall h1
  have h3 : ∫ z in B, ∫ Z, H Z * φ z Z ∂μ ≤ (∫ Z, H Z ∂μ) * (K / β) := by
    rw [integral_integral_swap hprod, ← integral_mul_const]
    refine integral_mono hprod.integral_prod_right (hHi.mul_const _) fun Z ↦ ?_
    simp only [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hK β hβ Z.det) (hH0 Z)
  rw [div_div, le_div_iff₀ (by positivity)]
  have h4 := h2.trans h3
  rw [mul_div_assoc', le_div_iff₀ hβ0] at h4
  linarith

omit [Nonempty n] in
/-- Near the identity the determinant is close to one, and the multiplication of a row by a number
close to one stays close to the unitary group. -/
theorem exists_row_neighbourhood (i : n) {δ : ℝ} (hδ : 0 < δ) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧
    ∃ r : ℝ, 0 < r ∧ ∀ Z ∈ Metric.ball (1 : Matrix n n ℂ) r,
      (Z.det ≠ 0 ∧ ‖Z.det‖ ≤ 2 ∧ ‖(Z.det)⁻¹ - 1‖ ≤ ρ / 2) ∧
        ∀ z ∈ Metric.closedBall (1 : ℂ) ρ, ‖defect (rowMatrix i z * Z)‖ ^ 2 ≤ δ := by
  have hdet : Continuous (det : Matrix n n ℂ → ℂ) := (contDiff_matrix_det (m := 0)).continuous
  have hdef : Continuous fun Z : Matrix n n ℂ ↦ ‖defect Z‖ ^ 2 :=
    (contDiff_norm_defect_sq (m := 0)).continuous
  -- a neighbourhood of `(1, 1)` on which the multiplied matrix stays close to the unitary group
  have hopen : IsOpen {p : ℂ × Matrix n n ℂ | ‖defect (rowMatrix i p.1 * p.2)‖ ^ 2 < δ} :=
    isOpen_lt (hdef.comp (((continuous_rowMatrix i).comp continuous_fst).mul continuous_snd))
      continuous_const
  have hmem : ((1 : ℂ), (1 : Matrix n n ℂ)) ∈
      {p : ℂ × Matrix n n ℂ | ‖defect (rowMatrix i p.1 * p.2)‖ ^ 2 < δ} := by
    simp [rowMatrix_one, defect, hδ]
  obtain ⟨u, v, hu, hv, h1u, h1v, huv⟩ := isOpen_prod_iff.1 hopen 1 1 hmem
  obtain ⟨ρ₀, hρ₀, hρu⟩ := Metric.isOpen_iff.1 hu 1 h1u
  set ρ := min (ρ₀ / 2) (1 / 2) with hρdef
  have hρ : 0 < ρ := lt_min (half_pos hρ₀) (by norm_num)
  have hρ2 : ρ ≤ 1 / 2 := min_le_right _ _
  have hBu : Metric.closedBall (1 : ℂ) ρ ⊆ u := fun z hz ↦ hρu (Metric.closedBall_subset_ball
    ((min_le_left _ _).trans_lt (half_lt_self hρ₀)) hz)
  -- matrices with determinant close to one
  have hWnhds : {Z : Matrix n n ℂ | Z.det ≠ 0 ∧ ‖Z.det‖ < 2 ∧ ‖(Z.det)⁻¹ - 1‖ < ρ / 2} ∈
      nhds (1 : Matrix n n ℂ) := by
    have h1 : (1 : Matrix n n ℂ).det ≠ 0 := by simp
    have e1 : ∀ᶠ Z in nhds (1 : Matrix n n ℂ), Z.det ≠ 0 :=
      hdet.continuousAt.eventually_ne h1
    have e2 : ∀ᶠ Z in nhds (1 : Matrix n n ℂ), ‖Z.det‖ < 2 :=
      hdet.norm.continuousAt.eventually_lt continuousAt_const (by simp)
    have e3 : ∀ᶠ Z in nhds (1 : Matrix n n ℂ), ‖(Z.det)⁻¹ - 1‖ < ρ / 2 :=
      ((hdet.continuousAt.inv₀ h1).sub continuousAt_const).norm.eventually_lt
        continuousAt_const (by simpa using hρ)
    exact e1.and (e2.and e3)
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hWnhds (hv.mem_nhds h1v))
  refine ⟨ρ, hρ, hρ2, r, hr, fun Z hZ ↦ ?_⟩
  obtain ⟨⟨i1, i2, i3⟩, hZv⟩ := hrW hZ
  refine ⟨⟨i1, i2.le, i3.le⟩, fun z hz ↦ ?_⟩
  have h' : ‖defect (rowMatrix i z * Z)‖ ^ 2 < δ := huv (a := (z, Z)) ⟨hBu hz, hZv⟩
  exact h'.le

theorem exists_integral_det_lower {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 1 ≤ β →
    C / β ≤ ∫ Z in {Z : Matrix n n ℂ | ‖defect Z‖ ^ 2 ≤ δ},
      Real.exp (-(β * ‖Z.det - 1‖ ^ 2)) ∂μ := by
  let i : n := Classical.arbitrary n
  obtain ⟨k, hk, hkd⟩ := exists_row_distortion i
  obtain ⟨c₀, c₁, -, hc₁, hcomp⟩ := exists_integral_comp_bounds μ hk
  have hdet : Continuous (det : Matrix n n ℂ → ℂ) := (contDiff_matrix_det (m := 0)).continuous
  obtain ⟨ρ, hρ, hρ2, r, hr, hrW⟩ := exists_row_neighbourhood i hδ
  obtain ⟨K, hK0, hK⟩ := exists_le_disc_integral hρ
  set B : Set ℂ := Metric.closedBall 1 ρ with hB
  have hBh : B ⊆ Metric.closedBall 1 (1 / 2) := Metric.closedBall_subset_closedBall hρ2
  have hBfin : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  set b := volume.real B with hb
  have hb0 : 0 < b := ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ hρ).ne' hBfin
  set N : Set (Matrix n n ℂ) := Metric.ball 1 r with hN
  have hNfin : μ N ≠ ⊤ := measure_ball_lt_top.ne
  set w := μ.real N with hw
  have hw0 : 0 < w := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ hr).ne' hNfin
  refine ⟨w * K / (b * c₁), by positivity, fun β hβ ↦ ?_⟩
  have hβ0 : 0 < β := by linarith
  set S : Set (Matrix n n ℂ) := {Z | ‖defect Z‖ ^ 2 ≤ δ} with hS
  have hSc : IsCompact S := by
    have := isCompact_linkPotential_le (n := n) (κ := 0) le_rfl δ
    simpa [linkPotential] using this
  let φ : ℂ → Matrix n n ℂ → ℝ := fun z Z ↦ Real.exp (-(β * ‖z * Z.det - 1‖ ^ 2))
  have hφc : Continuous fun p : ℂ × Matrix n n ℂ ↦ φ p.1 p.2 := by
    have : Continuous fun p : ℂ × Matrix n n ℂ ↦ p.2.det := hdet.comp continuous_snd
    fun_prop
  have hφ1 : ∀ z Z, ‖φ z Z‖ ≤ 1 := fun z Z ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  let g : Matrix n n ℂ → ℝ := S.indicator fun Z ↦ Real.exp (-(β * ‖Z.det - 1‖ ^ 2))
  have hg0 : ∀ Z, 0 ≤ g Z := fun Z ↦ indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) Z
  have hgi : Integrable g μ := by
    refine (integrable_indicator_iff hSc.measurableSet).2 ?_
    have : Continuous fun Z : Matrix n n ℂ ↦ Real.exp (-(β * ‖Z.det - 1‖ ^ 2)) := by fun_prop
    exact this.continuousOn.integrableOn_compact hSc
  have hJ : ∫ Z in S, Real.exp (-(β * ‖Z.det - 1‖ ^ 2)) ∂μ = ∫ Z, g Z ∂μ :=
    (integral_indicator hSc.measurableSet).symm
  rw [hJ]
  set J := ∫ Z, g Z ∂μ
  have hJ0 : 0 ≤ J := integral_nonneg hg0
  have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hBfin.lt_top⟩
  have : IsFiniteMeasure (μ.restrict N) := ⟨by simpa using hNfin.lt_top⟩
  have hprod : Integrable (fun p : ℂ × Matrix n n ℂ ↦ φ p.1 p.2)
      ((volume.restrict B).prod (μ.restrict N)) :=
    (integrable_const (1 : ℝ)).mono' hφc.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ hφ1 _ _)
  have h1 : ∀ z ∈ B, ∫ Z in N, φ z Z ∂μ ≤ c₁ * J := by
    intro z hz
    have hz' := hBh hz
    have hz0 := (ne_zero_of_mem_disc hz').1
    obtain ⟨c, -, hc2, hc3⟩ := hcomp (rowEquiv i z hz0) (fun Z ↦ (hkd z hz' Z).1)
      fun Z ↦ (hkd z hz' Z).2
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc2 hJ0)
    rw [← (hc3 g).1]
    refine le_trans ?_ (setIntegral_le_integral ((hc3 g).2 hgi)
      (Eventually.of_forall fun Z ↦ hg0 _) (s := N))
    refine setIntegral_mono_on ?_ ((hc3 g).2 hgi).integrableOn measurableSet_ball fun Z hZ ↦ ?_
    · exact (integrable_const (1 : ℝ)).mono' (hφc.comp (by fun_prop :
        Continuous fun Z : Matrix n n ℂ ↦ (z, Z))).aestronglyMeasurable
        (Eventually.of_forall fun Z ↦ hφ1 _ _)
    · have hin : rowMatrix i z * Z ∈ S := (hrW Z hZ).2 z hz
      rw [rowEquiv_apply]
      simp only [g, indicator_of_mem hin, det_rowMatrix_mul]
      exact le_rfl
  have h2 : ∫ z in B, ∫ Z in N, φ z Z ∂μ ≤ b * (c₁ * J) := by
    calc _ ≤ ∫ _z in B, c₁ * J := setIntegral_mono_on hprod.integral_prod_left
          (integrableOn_const hBfin) measurableSet_closedBall h1
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  have h3 : w * (K / β) ≤ ∫ z in B, ∫ Z in N, φ z Z ∂μ := by
    rw [integral_integral_swap hprod]
    calc w * (K / β) = ∫ _Z in N, K / β ∂μ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ _ := setIntegral_mono_on (integrableOn_const hNfin) hprod.integral_prod_right
          measurableSet_ball fun Z hZ ↦ by
            obtain ⟨⟨i1, i2, i3⟩, -⟩ := hrW Z hZ
            exact hK β hβ Z.det i1 i2 i3
  rw [div_div, div_le_iff₀ (by positivity)]
  have h4 := h3.trans h2
  rw [mul_div_assoc', div_le_iff₀ hβ0] at h4
  linarith

/-- The mass of the region far from the unitary group is comparable with the mass near it,
uniformly in the coefficient `β ≥ 1` of `|det Z - 1|²`. -/
theorem exists_integral_det_le {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 1 ≤ β →
    ∫ Z : Matrix n n ℂ, Real.exp (-(‖defect Z‖ ^ 2 + β * ‖Z.det - 1‖ ^ 2)) ∂μ ≤
      C * ∫ Z in {Z : Matrix n n ℂ | ‖defect Z‖ ^ 2 ≤ δ},
        Real.exp (-(β * ‖Z.det - 1‖ ^ 2)) ∂μ := by
  obtain ⟨A, hA0, hA⟩ := exists_integral_det_upper μ
  obtain ⟨B, hB0, hB⟩ := exists_integral_det_lower μ hδ
  refine ⟨A / B, by positivity, fun β hβ ↦ (hA β hβ).trans ?_⟩
  calc A / β = A / B * (B / β) := by field_simp
    _ ≤ _ := by gcongr; exact hB β hβ

end Row

end LGT.Orbifold

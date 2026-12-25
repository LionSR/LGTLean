/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TransferMatrix.GroupGaussian

/-!
# Temporal weights of a lattice gauge theory

A temporal weight is a family `w τ`, `τ > 0`, of probability densities on `SU(N)` that are class
functions, invariant under inversion, and concentrate at the identity on the scale `√τ` with the
second moments of the heat kernel of `½ Δ` (`LGT.TransferMatrix.IsTemporalWeight`). These are the
properties used by the limit of continuous time; no positivity of character coefficients is needed.

The Wilson weight `exp (Re Tr u / τ)`, normalized, is a temporal weight
(`LGT.TransferMatrix.isTemporalWeight_wilson`). With the usual coupling, the factor
`exp ((β_t / N) Re Tr u)` of a temporal plaquette, this is `τ = N / β_t`. The second moments follow
from an integration by parts on the group, and the other bounds from
`LGT.TransferMatrix.exists_gaussian_bounds`.
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.TransferMatrix

open Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν]

/-- **Temporal weights**: densities on the group that concentrate at the identity on the scale `√τ`
with second moments `τ ‖X‖²` in the directions `X` of the Lie algebra. -/
structure IsTemporalWeight (w : ℝ → specialUnitaryGroup n ℂ → ℝ) : Prop where
  continuous : ∀ τ, 0 < τ → Continuous (w τ)
  nonneg : ∀ τ, 0 < τ → ∀ u, 0 ≤ w τ u
  integral_eq_one : ∀ τ, 0 < τ → ∫ u, w τ u ∂ν = 1
  conj : ∀ τ, 0 < τ → ∀ g u, w τ (g * u * g⁻¹) = w τ u
  inv : ∀ τ, 0 < τ → ∀ u, w τ u⁻¹ = w τ u
  ball : ∃ c : ℝ, 0 < c ∧ ∀ᶠ τ in 𝓝[>] 0, ∀ u, dist1 u ≤ 2 * √τ →
    c ≤ w τ u * ν.real (groupBall (√τ))
  moment_two : ∀ ω : ℝ, 0 < ω → ∀ᶠ τ in 𝓝[>] 0, ∀ X : Matrix n n ℂ, Xᴴ = -X → trace X = 0 →
    |τ⁻¹ * ∫ u, w τ u * inn X u ^ 2 ∂ν - ‖X‖ ^ 2| ≤ ω * ‖X‖ ^ 2
  moment_four : ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ in 𝓝[>] 0, ∫ u, w τ u * dist1 u ^ 4 ∂ν ≤ C * τ ^ 2

/-! ### The Wilson weight -/

/-- **The normalized Wilson weight** `exp (Re Tr u / τ)` of a temporal plaquette. -/
def wilsonWeight (τ : ℝ) (u : specialUnitaryGroup n ℂ) : ℝ :=
  Real.exp ((trace (u : Matrix n n ℂ)).re / τ) /
    ∫ v : specialUnitaryGroup n ℂ, Real.exp ((trace (v : Matrix n n ℂ)).re / τ) ∂ν

theorem dist1_sq (u : specialUnitaryGroup n ℂ) :
    dist1 u ^ 2 = 2 * Fintype.card n - 2 * (trace (u : Matrix n n ℂ)).re := by
  have h1 : (trace ((u : Matrix n n ℂ)ᴴ)).re = (trace (u : Matrix n n ℂ)).re := by
    rw [trace_conjTranspose, Complex.star_def, Complex.conj_re]
  rw [dist1, ← inn_self, inn, conjTranspose_sub, conjTranspose_one, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.sub_mul, unitary_left, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
    trace_sub, trace_sub, trace_sub, trace_one]
  simp only [Complex.sub_re, Complex.natCast_re, h1]
  ring

theorem exp_trace_eq {τ : ℝ} (hτ : 0 < τ) (u : specialUnitaryGroup n ℂ) :
    Real.exp ((trace (u : Matrix n n ℂ)).re / τ) =
      Real.exp (Fintype.card n / τ) * gaussian (√τ) u := by
  rw [gaussian, ← Real.exp_add, Real.sq_sqrt hτ.le, dist1_sq]
  congr 1; field_simp; ring

theorem wilsonWeight_eq {τ : ℝ} (hτ : 0 < τ) (u : specialUnitaryGroup n ℂ) :
    wilsonWeight ν τ u = gaussian (√τ) u / ∫ v, gaussian (√τ) v ∂ν := by
  rw [wilsonWeight]
  simp only [exp_trace_eq hτ]
  rw [integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']

variable [ν.IsHaarMeasure]

theorem integral_gaussian_pos (s : ℝ) : 0 < ∫ v : specialUnitaryGroup n ℂ, gaussian s v ∂ν :=
  integral_exp_pos (integrable_of_continuous_group ν (continuous_gaussian s))

theorem continuous_trace_re :
    Continuous fun u : specialUnitaryGroup n ℂ ↦ (trace (u : Matrix n n ℂ)).re :=
  Complex.continuous_re.comp continuous_subtypeVal.matrix_trace

theorem continuous_wilsonWeight (τ : ℝ) : Continuous (wilsonWeight (n := n) ν τ) :=
  (Real.continuous_exp.comp (continuous_trace_re.div_const _)).div_const _

/-- **Integration by parts** on the group: the derivative along a one-parameter subgroup has
integral zero. -/
theorem integral_fderiv_mul_eq_zero {F : Matrix n n ℂ → ℝ} (hF : ContDiff ℝ 1 F)
    {X : Matrix n n ℂ} (hX : Xᴴ = -X) (hX0 : trace X = 0) :
    ∫ u : specialUnitaryGroup n ℂ, fderiv ℝ F u (X * (u : Matrix n n ℂ)) ∂ν = 0 := by
  let γ : ℝ → specialUnitaryGroup n ℂ := fun s ↦
    ⟨NormedSpace.exp (s • X), exp_mem_specialUnitaryGroup hX hX0 s⟩
  let F' : ℝ → specialUnitaryGroup n ℂ → ℝ := fun s u ↦
    fderiv ℝ F ((γ s * u : specialUnitaryGroup n ℂ) : Matrix n n ℂ)
      (X * ((γ s * u : specialUnitaryGroup n ℂ) : Matrix n n ℂ))
  have hd : ∀ s u, HasDerivAt (fun s ↦ F ((γ s * u : specialUnitaryGroup n ℂ) : Matrix n n ℂ))
      (F' s u) s := fun s u ↦ by
    have h1 := (hasDerivAt_exp_smul_const' X s).mul_const (u : Matrix n n ℂ)
    have h2 := (hF.differentiable one_ne_zero
      ((γ s * u : specialUnitaryGroup n ℂ) : Matrix n n ℂ)).hasFDerivAt.comp_hasDerivAt s h1
    rw [Matrix.mul_assoc] at h2
    exact h2
  have hcont : Continuous fun Y : Matrix n n ℂ ↦ fderiv ℝ F Y (X * Y) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply (continuous_const.mul continuous_id)
  have hcg : Continuous fun u : specialUnitaryGroup n ℂ ↦
      fderiv ℝ F (u : Matrix n n ℂ) (X * (u : Matrix n n ℂ)) :=
    hcont.comp continuous_subtypeVal
  obtain ⟨M, hM⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous hcg
  have hFc : ∀ s, Continuous fun u : specialUnitaryGroup n ℂ ↦
      F ((γ s * u : specialUnitaryGroup n ℂ) : Matrix n n ℂ) := fun s ↦
    hF.continuous.comp (continuous_subtypeVal.comp (continuous_const.mul continuous_id))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (𝕜 := ℝ) (x₀ := (0 : ℝ))
    (F := fun s u ↦ F ((γ s * u : specialUnitaryGroup n ℂ) : Matrix n n ℂ)) (F' := F')
    (bound := fun _ ↦ M) (s := univ) univ_mem
    (Eventually.of_forall fun s ↦ (hFc s).aestronglyMeasurable)
    (integrable_of_continuous_group ν (hFc 0))
    (hcg.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun u s _ ↦ hM _) (integrable_const _)
    (Eventually.of_forall fun u s _ ↦ hd s u)).2
  have hconst : (fun s ↦ ∫ u : specialUnitaryGroup n ℂ,
      F ((γ s * u : specialUnitaryGroup n ℂ) : Matrix n n ℂ) ∂ν) =
      fun _ ↦ ∫ u : specialUnitaryGroup n ℂ, F (u : Matrix n n ℂ) ∂ν := funext fun s ↦
    integral_mul_left_eq_self (fun u : specialUnitaryGroup n ℂ ↦ F (u : Matrix n n ℂ)) (γ s)
  rw [hconst] at h
  have h0 := h.unique (hasDerivAt_const (0 : ℝ) _)
  have hγ : γ 0 = 1 := Subtype.ext (by simp [γ, NormedSpace.exp_zero])
  simpa only [F', hγ, one_mul] using h0

/-- **The second moments of the Wilson weight**, from an integration by parts. -/
theorem integral_exp_mul_inn_sq {τ : ℝ} (hτ : 0 < τ) {X : Matrix n n ℂ} (hX : Xᴴ = -X)
    (hX0 : trace X = 0) :
    τ⁻¹ * ∫ u : specialUnitaryGroup n ℂ,
        Real.exp ((trace (u : Matrix n n ℂ)).re / τ) * inn X u ^ 2 ∂ν =
      ∫ u : specialUnitaryGroup n ℂ,
        Real.exp ((trace (u : Matrix n n ℂ)).re / τ) * inn (Xᴴ * X) u ∂ν := by
  let F : Matrix n n ℂ → ℝ := fun Y ↦ Real.exp ((trace Y).re / τ) * inn X Y
  have h1 : ContDiff ℝ 1 fun Y : Matrix n n ℂ ↦ Real.exp ((trace Y).re / τ) :=
    ((contDiff_reTrace contDiff_id).div_const τ).exp
  have h2 : ContDiff ℝ 1 fun Y : Matrix n n ℂ ↦ inn X Y := contDiff_inn contDiff_const contDiff_id
  have hF : ContDiff ℝ 1 F := h1.mul h2
  have hd : ∀ Y : Matrix n n ℂ, fderiv ℝ F Y (X * Y) = -(τ⁻¹ *
      (Real.exp ((trace Y).re / τ) * inn X Y ^ 2)) +
        Real.exp ((trace Y).re / τ) * inn (Xᴴ * X) Y := fun Y ↦ by
    refine fderiv_eq_of_hasDerivAt hF ?_
    have e1 : ∀ s : ℝ, (trace (Y + s • (X * Y))).re = (trace Y).re - s * inn X Y := fun s ↦ by
      rw [trace_add, trace_smul, Complex.add_re, Complex.smul_re, inn, hX, Matrix.neg_mul,
        trace_neg, Complex.neg_re, smul_eq_mul]; ring
    have e2 : ∀ s : ℝ, inn X (Y + s • (X * Y)) = inn X Y + s * inn (Xᴴ * X) Y := fun s ↦ by
      rw [inn_add_right, inn_smul_right]
      congr 2
      rw [inn, inn, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    have h3 : HasDerivAt (fun s : ℝ ↦ ((trace Y).re - s * inn X Y) / τ) (-inn X Y / τ) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (inn X Y)).const_sub (trace Y).re).div_const τ
    have h4 : HasDerivAt (fun s : ℝ ↦ inn X Y + s * inn (Xᴴ * X) Y) (inn (Xᴴ * X) Y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (inn (Xᴴ * X) Y)).const_add (inn X Y)
    have h5 := h3.exp.mul h4
    simp only [F, e1, e2]
    refine h5.congr_deriv ?_
    simp only [zero_mul, sub_zero, add_zero]
    ring
  have h := integral_fderiv_mul_eq_zero ν hF hX hX0
  simp only [hd] at h
  have c1 : Continuous fun u : specialUnitaryGroup n ℂ ↦
      Real.exp ((trace (u : Matrix n n ℂ)).re / τ) := h1.continuous.comp continuous_subtypeVal
  have c2 : ∀ Z : Matrix n n ℂ, Continuous fun u : specialUnitaryGroup n ℂ ↦ inn Z u := fun Z ↦
    (contDiff_inn (m := 0) contDiff_const contDiff_id).continuous.comp continuous_subtypeVal
  have j1 : Integrable (fun u : specialUnitaryGroup n ℂ ↦ -(τ⁻¹ *
      (Real.exp ((trace (u : Matrix n n ℂ)).re / τ) * inn X u ^ 2))) ν :=
    ((integrable_of_continuous_group ν (c1.mul ((c2 X).pow 2))).const_mul _).neg
  have j2 : Integrable (fun u : specialUnitaryGroup n ℂ ↦
      Real.exp ((trace (u : Matrix n n ℂ)).re / τ) * inn (Xᴴ * X) u) ν :=
    integrable_of_continuous_group ν (c1.mul (c2 _))
  rw [integral_add j1 j2, integral_neg, integral_const_mul] at h
  linarith

/-- **The Wilson weight is a temporal weight.** -/
theorem isTemporalWeight_wilson : IsTemporalWeight ν (wilsonWeight (n := n) ν) := by
  obtain ⟨c, C, hc, hC, hcC⟩ := exists_gaussian_bounds ν
  have hZ : ∀ s, 0 < ∫ v : specialUnitaryGroup n ℂ, gaussian s v ∂ν := integral_gaussian_pos ν
  have hfour : ∀ τ : ℝ, 0 < τ → ∫ u, wilsonWeight ν τ u * dist1 u ^ 4 ∂ν ≤ C * τ ^ 2 := by
    intro τ hτ
    have h := (hcC (√τ) (Real.sqrt_pos.2 hτ)).2
    have e : ∀ u, wilsonWeight ν τ u * dist1 u ^ 4 =
        (dist1 u ^ 4 * gaussian (√τ) u) / ∫ v, gaussian (√τ) v ∂ν := fun u ↦ by
      rw [wilsonWeight_eq ν hτ]; ring
    simp only [e]
    rw [integral_div, div_le_iff₀ (hZ _)]
    have e2 : √τ ^ 4 = τ ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hτ.le]
    rwa [e2] at h
  have hone : ∀ τ : ℝ, 0 < τ → ∫ u, wilsonWeight (n := n) ν τ u ∂ν = 1 := fun τ hτ ↦ by
    simp only [wilsonWeight_eq ν hτ]
    rw [integral_div, div_self (hZ _).ne']
  have hnn : ∀ τ : ℝ, 0 < τ → ∀ u, 0 ≤ wilsonWeight (n := n) ν τ u := fun τ hτ u ↦ by
    rw [wilsonWeight_eq ν hτ]; exact div_nonneg (gaussian_pos _ _).le (hZ _).le
  refine ⟨fun τ _ ↦ continuous_wilsonWeight ν τ, hnn, hone, fun τ _ g u ↦ ?_, fun τ _ u ↦ ?_,
    ⟨c, hc, ?_⟩, fun ω hω ↦ ?_, ⟨C, hC, ?_⟩⟩
  · have e : trace ((g * u * g⁻¹ : specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
        trace (u : Matrix n n ℂ) := by
      change trace ((g : Matrix n n ℂ) * (u : Matrix n n ℂ) * (g : Matrix n n ℂ)ᴴ) = _
      rw [trace_mul_comm, ← Matrix.mul_assoc, unitary_left, Matrix.one_mul]
    rw [wilsonWeight, e, wilsonWeight]
  · have e : (trace ((u⁻¹ : specialUnitaryGroup n ℂ) : Matrix n n ℂ)).re =
        (trace (u : Matrix n n ℂ)).re := by
      change (trace ((u : Matrix n n ℂ)ᴴ)).re = _
      rw [trace_conjTranspose, Complex.star_def, Complex.conj_re]
    rw [wilsonWeight, e, wilsonWeight]
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ) u hu
    have h := (hcC (√τ) (Real.sqrt_pos.2 hτ)).1 u hu
    rw [wilsonWeight_eq ν hτ, div_mul_eq_mul_div, le_div_iff₀ (hZ _)]
    exact h
  · -- the mean distance is small
    have hlim : Tendsto (fun τ : ℝ ↦ C * τ ^ 2 / (ω / 2) ^ 3) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun τ : ℝ ↦ C * τ ^ 2 / (ω / 2) ^ 3 := by fun_prop
      have h := this.tendsto 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div] at h
      exact h.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds (half_pos hω))]
      with τ (hτ : 0 < τ) hsmall X hX hX0
    have hcw := continuous_wilsonWeight (n := n) ν τ
    have hmean : ∫ u, wilsonWeight ν τ u * dist1 u ∂ν ≤ ω := by
      have h1 : ∀ u : specialUnitaryGroup n ℂ, wilsonWeight ν τ u * dist1 u ≤
          ω / 2 * wilsonWeight ν τ u + (wilsonWeight ν τ u * dist1 u ^ 4) / (ω / 2) ^ 3 :=
        fun u ↦ by
          have hd := dist1_nonneg u
          have h2 : dist1 u ≤ ω / 2 + dist1 u ^ 4 / (ω / 2) ^ 3 := by
            rcases le_total (dist1 u) (ω / 2) with h | h
            · have : 0 ≤ dist1 u ^ 4 / (ω / 2) ^ 3 := by positivity
              linarith
            · have h3 : dist1 u ≤ dist1 u ^ 4 / (ω / 2) ^ 3 := by
                rw [le_div_iff₀ (by positivity)]
                have := pow_le_pow_left₀ (half_pos hω).le h 3
                calc _ ≤ dist1 u * dist1 u ^ 3 := mul_le_mul_of_nonneg_left this hd
                  _ = _ := by ring
              linarith
          have := mul_le_mul_of_nonneg_left h2 (hnn τ hτ u)
          calc _ ≤ _ := this
            _ = _ := by ring
      have i1 := integrable_of_continuous_group ν hcw
      have i2 : Integrable (fun u ↦ wilsonWeight ν τ u * dist1 u ^ 4) ν :=
        integrable_of_continuous_group ν (hcw.mul (continuous_dist1.pow 4))
      have h3 := integral_mono (integrable_of_continuous_group ν (hcw.mul continuous_dist1))
        ((i1.const_mul (ω / 2)).add (i2.div_const _)) h1
      refine h3.trans ?_
      change ∫ u, (ω / 2 * wilsonWeight ν τ u +
        (wilsonWeight ν τ u * dist1 u ^ 4) / (ω / 2) ^ 3) ∂ν ≤ ω
      rw [integral_add (i1.const_mul (ω / 2)) (i2.div_const _), integral_const_mul, hone τ hτ,
        integral_div]
      have h4 : (∫ u, wilsonWeight ν τ u * dist1 u ^ 4 ∂ν) / (ω / 2) ^ 3 ≤
          C * τ ^ 2 / (ω / 2) ^ 3 := by gcongr; exact hfour τ hτ
      linarith
    -- the identity
    have hE : τ⁻¹ * ∫ u : specialUnitaryGroup n ℂ, wilsonWeight ν τ u * inn X u ^ 2 ∂ν =
        ∫ u : specialUnitaryGroup n ℂ, wilsonWeight ν τ u * inn (Xᴴ * X) u ∂ν := by
      simp only [wilsonWeight, div_mul_eq_mul_div]
      rw [integral_div, integral_div, ← mul_div_assoc, integral_exp_mul_inn_sq ν hτ hX hX0]
    have hone' : inn (Xᴴ * X) 1 = ‖X‖ ^ 2 := by
      rw [← inn_self, inn, inn, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_one]
    have hsplit : ∀ u : specialUnitaryGroup n ℂ, inn (Xᴴ * X) (u : Matrix n n ℂ) =
        ‖X‖ ^ 2 + inn (Xᴴ * X) ((u : Matrix n n ℂ) - 1) := fun u ↦ by
      rw [← hone', ← inn_add_right]; congr 1; abel
    have c2 : Continuous fun u : specialUnitaryGroup n ℂ ↦
        inn (Xᴴ * X) ((u : Matrix n n ℂ) - 1) :=
      (contDiff_inn (m := 0) contDiff_const contDiff_id).continuous.comp
        (continuous_subtypeVal.sub continuous_const)
    have i1 := integrable_of_continuous_group ν hcw
    have i3 : Integrable (fun u : specialUnitaryGroup n ℂ ↦
        wilsonWeight ν τ u * inn (Xᴴ * X) ((u : Matrix n n ℂ) - 1)) ν :=
      integrable_of_continuous_group ν (hcw.mul c2)
    have hE2 : τ⁻¹ * ∫ u : specialUnitaryGroup n ℂ, wilsonWeight ν τ u * inn X u ^ 2 ∂ν -
        ‖X‖ ^ 2 = ∫ u : specialUnitaryGroup n ℂ,
          wilsonWeight ν τ u * inn (Xᴴ * X) ((u : Matrix n n ℂ) - 1) ∂ν := by
      rw [hE]
      simp only [hsplit, mul_add]
      rw [integral_add (i1.mul_const _) i3, integral_mul_const, hone τ hτ]
      ring
    rw [hE2]
    refine (abs_integral_le_integral_abs).trans ?_
    calc _ ≤ ∫ u : specialUnitaryGroup n ℂ, ‖X‖ ^ 2 * (wilsonWeight ν τ u * dist1 u) ∂ν := by
          refine integral_mono i3.abs ((integrable_of_continuous_group ν
            (hcw.mul continuous_dist1)).const_mul _) fun u ↦ ?_
          change |wilsonWeight ν τ u * inn (Xᴴ * X) ((u : Matrix n n ℂ) - 1)| ≤
            ‖X‖ ^ 2 * (wilsonWeight ν τ u * dist1 u)
          rw [abs_mul, abs_of_nonneg (hnn τ hτ u)]
          have h1 : |inn (Xᴴ * X) ((u : Matrix n n ℂ) - 1)| ≤ ‖X‖ ^ 2 * dist1 u := by
            refine (abs_inn_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            refine (norm_mul_le _ _).trans_eq ?_
            rw [frobenius_norm_conjTranspose]; ring
          calc _ ≤ wilsonWeight ν τ u * (‖X‖ ^ 2 * dist1 u) :=
                mul_le_mul_of_nonneg_left h1 (hnn τ hτ u)
            _ = _ := by ring
      _ ≤ _ := by
          rw [integral_const_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right hmean (sq_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with τ hτ using hfour τ hτ

end LGT.TransferMatrix

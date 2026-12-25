/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.SecondOrderResonance

/-!
# Oscillation between two resonant states in first order

Let `H₀` and `H₁` be Hermitian matrices, and let `y` and `z` be vectors with `H₀ y = H₀ z = 0`,
```
H₁ y = z + H₀ u,    H₁ z = ω² y + H₀ w.
```
So the part of `H₁` that is resonant for `H₀` exchanges `y` and `z`. Under the evolution generated
by `H₀ + λ H₁` the state `y` then oscillates,
```
e^{-it(H₀ + λ H₁)} y = cos(ω λ t) y - i (sin(ω λ t) / ω) z + O(|λ| (1 + |λ t|)),
```
(`ManyBody.exists_norm_exp_sub_oscillation_le`). At the times `t = s / λ` the error is of the order
`λ`, for a fixed `s`.

The proof compares the evolution with the dressed curve that is corrected by `-λ u` and `-λ w`
(`ManyBody.norm_sub_exp_mulVec_le`).

This file mentions no gauge theory and belongs in QICLean.

## Main results

* `ManyBody.norm_sub_exp_mulVec_le`.
* `ManyBody.exists_norm_exp_sub_oscillation_le`.
* `ManyBody.exists_norm_exp_sub_half_oscillation_le`.
* `ManyBody.norm_star_dotProduct_exp_mulVec_range_le`.
* `ManyBody.abs_re_star_dotProduct_mulVec_sub_le`.
-/

open LGT LGT.PeriodicAverage Matrix NormedSpace ProductFormula WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H H₀ H₁ : Matrix ι ι ℂ}

/-- **An approximate solution of the Schrödinger equation is close to the solution.** If
`φ' = -i H φ + r` with `‖r‖ ≤ R`, then `φ t` differs from `e^{-itH} φ 0` by at most `R |t|`. -/
theorem norm_sub_exp_mulVec_le (hH : H.IsHermitian) {φ r : ℝ → ι → ℂ} {R : ℝ}
    (hφ : ∀ t, HasDerivAt φ (-(Complex.I • H *ᵥ φ t) + r t) t) (hr : ∀ t, ‖toLp 2 (r t)‖ ≤ R)
    (t : ℝ) :
    ‖toLp 2 (φ t - exp ((-t) • (Complex.I • H)) *ᵥ φ 0)‖ ≤ R * |t| := by
  -- the bilinear action of matrices on vectors
  let B : Matrix ι ι ℂ →L[ℝ] EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι :=
    LinearMap.mkContinuous₂
      (LinearMap.mk₂ ℝ (fun (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) ↦ toLp 2 (A *ᵥ ofLp v))
        (fun A A' v ↦ by rw [add_mulVec, toLp_add])
        (fun c A v ↦ by rw [smul_mulVec, toLp_smul])
        (fun A v v' ↦ by rw [ofLp_add, mulVec_add, toLp_add])
        (fun c A v ↦ by rw [ofLp_smul, mulVec_smul, toLp_smul])) 1
      fun A v ↦ by simpa using norm_toLp_mulVec_le A (ofLp v)
  have hB : ∀ A v, B A v = toLp 2 (A *ᵥ ofLp v) := fun _ _ ↦ rfl
  let U : ℝ → Matrix ι ι ℂ := fun s ↦ exp (s • (Complex.I • H))
  have hU : ∀ s, U s ∈ unitary (Matrix ι ι ℂ) := fun s ↦ exp_smul_I_smul_mem_unitary hH s
  have h1 : ∀ s, HasDerivAt (fun s ↦ toLp 2 (φ s)) (toLp 2 (-(Complex.I • H *ᵥ φ s) + r s)) s :=
    fun s ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℂ)).symm.hasFDerivAt.comp_hasDerivAt s
      (hφ s)
  have h2 : ∀ s, HasDerivAt (fun s ↦ B (U s) (toLp 2 (φ s))) (toLp 2 (U s *ᵥ r s)) s := fun s ↦ by
    refine ((B.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • H) s)).clm_apply (h1 s)).congr_deriv ?_
    change toLp 2 ((U s * (Complex.I • H)) *ᵥ φ s) +
      toLp 2 (U s *ᵥ (-(Complex.I • H *ᵥ φ s) + r s)) = _
    rw [← toLp_add]
    congr 1
    rw [mulVec_add, mulVec_neg, ← mulVec_mulVec, smul_mulVec]
    abel
  have h3 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (h2 s).hasDerivWithinAt)
    (fun s _ ↦ (norm_toLp_mulVec_of_mem_unitary (hU s) (r s)).trans_le (hr s))
    (Set.mem_univ 0) (Set.mem_univ t)
  have h4 : φ t - exp ((-t) • (Complex.I • H)) *ᵥ φ 0 =
      U (-t) *ᵥ (U t *ᵥ φ t - U 0 *ᵥ φ 0) := by
    have h5 : U (-t) * U t = 1 := by
      have h := exp_smul_mul_exp_neg_smul (Complex.I • H) (-t)
      rwa [neg_neg] at h
    have h6 : U 0 = 1 := by simp [U]
    rw [mulVec_sub, mulVec_mulVec, h5, h6, one_mulVec, one_mulVec]
  rw [h4, norm_toLp_mulVec_of_mem_unitary (hU (-t))]
  simpa [hB, toLp_sub] using h3

/-- **Oscillation between two resonant states.** Let `H₀ y = H₀ z = 0`, `H₁ y = z + H₀ u` and
`H₁ z = ω² y + H₀ w`. Then `e^{-it(H₀ + λ H₁)} y` differs from
`cos(ω λ t) y - i (sin(ω λ t) / ω) z` by at most `C |λ| (1 + |λ t|)`, for all `λ` and `t`. For
`ω = 0` it is assumed that `z = 0`. -/
theorem exists_norm_exp_sub_oscillation_le (hH₀ : H₀.IsHermitian) (hH₁ : H₁.IsHermitian)
    {y z u w : ι → ℂ} {ω : ℝ} (hy : H₀ *ᵥ y = 0) (hz : H₀ *ᵥ z = 0) (h1 : H₁ *ᵥ y = z + H₀ *ᵥ u)
    (h2 : H₁ *ᵥ z = ((ω ^ 2 : ℝ) : ℂ) • y + H₀ *ᵥ w) (hω : ω = 0 → z = 0) :
    ∃ C, 0 ≤ C ∧ ∀ lam t : ℝ,
      ‖toLp 2 (exp ((-t) • (Complex.I • (H₀ + (lam : ℂ) • H₁))) *ᵥ y -
        ((Real.cos (ω * (lam * t)) : ℂ) • y -
          (Complex.I * (Real.sin (ω * (lam * t)) / ω : ℝ)) • z))‖ ≤
        C * (|lam| * (1 + |lam * t|)) := by
  let κ : ℝ := |ω⁻¹|
  let R : ℝ := ‖toLp 2 (H₁ *ᵥ u)‖ + κ * ‖toLp 2 (H₁ *ᵥ w)‖ + ω ^ 2 * κ * ‖toLp 2 u‖ + ‖toLp 2 w‖
  let Q : ℝ := 2 * ‖toLp 2 u‖ + κ * ‖toLp 2 w‖
  have hR0 : 0 ≤ R := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨R + Q, by positivity, fun lam t ↦ ?_⟩
  set H := H₀ + (lam : ℂ) • H₁
  have hH : H.IsHermitian := hH₀.add (by
    rw [Matrix.IsHermitian, conjTranspose_smul, hH₁.eq, Complex.star_def, Complex.conj_ofReal])
  let c : ℝ → ℂ := fun s ↦ (Real.cos (ω * (lam * s)) : ℂ)
  let σ : ℝ → ℂ := fun s ↦ ((Real.sin (ω * (lam * s)) / ω : ℝ) : ℂ)
  have hc : ∀ s, ‖c s‖ ≤ 1 := fun s ↦ by
    rw [Complex.norm_real]
    exact Real.abs_cos_le_one _
  have hσ : ∀ s, ‖σ s‖ ≤ κ := fun s ↦ by
    rw [Complex.norm_real, div_eq_mul_inv, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  have hdc : ∀ s, HasDerivAt c (-(ω ^ 2 * lam : ℝ) * σ s) s := fun s ↦ by
    have h := ((((hasDerivAt_id s).const_mul lam).const_mul ω).cos).ofReal_comp
    refine h.congr_deriv ?_
    simp only [σ, id]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul]
    congr 1
    rcases eq_or_ne ω 0 with h0 | h0
    · simp [h0]
    · field_simp
  -- for `ω = 0` the vector `z` vanishes
  have hdσ : ∀ s, HasDerivAt σ ((lam : ℂ) * (if ω = 0 then 0 else 1) * c s) s := fun s ↦ by
    have h := ((((hasDerivAt_id s).const_mul lam).const_mul ω).sin.div_const ω).ofReal_comp
    refine h.congr_deriv ?_
    simp only [c, id]
    split_ifs with h0
    · simp [h0]
    · push_cast
      field_simp
  let φ : ℝ → ι → ℂ := fun s ↦ c s • y - (Complex.I * σ s) • z -
    ((lam : ℂ) * c s) • u + ((lam : ℂ) * (Complex.I * σ s)) • w
  let δ : ℂ := if ω = 0 then 0 else 1
  have hδz : δ • z = z := by
    simp only [δ]
    split_ifs with h0
    · rw [hω h0, smul_zero]
    · rw [one_smul]
  have hδ : ‖δ‖ ≤ 1 := by
    simp only [δ]
    split_ifs <;> simp
  let r : ℝ → ι → ℂ := fun s ↦ ((lam : ℂ) ^ 2) • (-(Complex.I * c s) • H₁ *ᵥ u - σ s • H₁ *ᵥ w +
    ((ω ^ 2 : ℝ) * σ s) • u + (Complex.I * δ * c s) • w)
  have hd : ∀ s, HasDerivAt φ (-(Complex.I • H *ᵥ φ s) + r s) s := fun s ↦ by
    have h := ((((hdc s).smul_const y).sub (((hdσ s).const_mul Complex.I).smul_const z)).sub
      (((hdc s).const_mul (lam : ℂ)).smul_const u)).add
        ((((hdσ s).const_mul Complex.I).const_mul (lam : ℂ)).smul_const w)
    refine h.congr_deriv ?_
    have h3 : H *ᵥ φ s = (lam * c s) • z - (lam * (Complex.I * σ s) * (ω ^ 2 : ℝ)) • y -
        ((lam : ℂ) ^ 2 * c s) • H₁ *ᵥ u + ((lam : ℂ) ^ 2 * (Complex.I * σ s)) • H₁ *ᵥ w := by
      simp only [H, φ, add_mulVec, mulVec_add, mulVec_sub, mulVec_smul, smul_mulVec, hy, hz, h1, h2]
      module
    rw [h3]
    have h4 : (Complex.I * ((lam : ℂ) * (if ω = 0 then 0 else 1) * c s)) • z =
        (Complex.I * (lam * c s)) • z := by
      conv_rhs => rw [← hδz]
      rw [smul_smul]
      congr 1
      simp only [δ]
      ring
    rw [h4]
    simp only [r, δ, smul_add, smul_sub, smul_smul, neg_add, neg_sub]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    linear_combination (-((lam : ℂ) * σ s * ω ^ 2 * y i) + (lam : ℂ) ^ 2 * σ s * (H₁ *ᵥ w) i) *
      Complex.I_mul_I
  have hsm : ∀ (a : ℂ) (v : ι → ℂ), ‖toLp 2 (a • v)‖ = ‖a‖ * ‖toLp 2 v‖ := fun a v ↦ by
    rw [toLp_smul, norm_smul]
  have hr : ∀ s, ‖toLp 2 (r s)‖ ≤ lam ^ 2 * R := fun s ↦ by
    have e1 : ‖toLp 2 (-(Complex.I * c s) • H₁ *ᵥ u)‖ ≤ ‖toLp 2 (H₁ *ᵥ u)‖ := by
      rw [hsm, norm_neg, norm_mul, Complex.norm_I, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc s)
    have e2 : ‖toLp 2 (σ s • H₁ *ᵥ w)‖ ≤ κ * ‖toLp 2 (H₁ *ᵥ w)‖ := by
      rw [hsm]
      exact mul_le_mul_of_nonneg_right (hσ s) (norm_nonneg _)
    have e3 : ‖toLp 2 (((ω ^ 2 : ℝ) * σ s) • u)‖ ≤ ω ^ 2 * κ * ‖toLp 2 u‖ := by
      rw [hsm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ω)]
      gcongr
      exact hσ s
    have e4 : ‖toLp 2 ((Complex.I * δ * c s) • w)‖ ≤ ‖toLp 2 w‖ := by
      rw [hsm, norm_mul, norm_mul, Complex.norm_I, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) 
        ((mul_le_of_le_one_left (norm_nonneg _) hδ).trans (hc s))
    simp only [r]
    rw [hsm, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [toLp_add, toLp_add, toLp_sub]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add e1 e2)) e3)) e4)
  have h3 := norm_sub_exp_mulVec_le hH hd hr t
  set V := exp ((-t) • (Complex.I • H))
  have hV : V ∈ unitary (Matrix ι ι ℂ) := exp_smul_I_smul_mem_unitary hH (-t)
  have hφ0 : φ 0 = y - (lam : ℂ) • u := by simp [φ, c, σ]
  have h4 : V *ᵥ y - (c t • y - (Complex.I * σ t) • z) =
      -(φ t - V *ᵥ φ 0) + (lam : ℂ) • (V *ᵥ u - c t • u + (Complex.I * σ t) • w) := by
    rw [hφ0, mulVec_sub, mulVec_smul]
    simp only [φ]
    module
  change ‖toLp 2 (V *ᵥ y - (c t • y - (Complex.I * σ t) • z))‖ ≤ _
  rw [h4, toLp_add, toLp_neg]
  have h5 : ‖toLp 2 (V *ᵥ u - c t • u + (Complex.I * σ t) • w)‖ ≤ Q := by
    have e1 : ‖toLp 2 (c t • u)‖ ≤ ‖toLp 2 u‖ := by
      rw [hsm]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc t)
    have e2 : ‖toLp 2 ((Complex.I * σ t) • w)‖ ≤ κ * ‖toLp 2 w‖ := by
      rw [hsm, norm_mul, Complex.norm_I, one_mul]
      exact mul_le_mul_of_nonneg_right (hσ t) (norm_nonneg _)
    rw [toLp_add, toLp_sub]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) e2).trans ?_)
    rw [norm_toLp_mulVec_of_mem_unitary hV]
    simp only [Q]
    linarith
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, hsm, Complex.norm_real, Real.norm_eq_abs]
  refine (add_le_add h3 (mul_le_mul_of_nonneg_left h5 (abs_nonneg _))).trans ?_
  have h6 : lam ^ 2 * R * |t| = |lam| * |lam * t| * R := by
    rw [abs_mul, ← sq_abs lam]
    ring
  rw [h6]
  have h7 := mul_nonneg (mul_nonneg (abs_nonneg lam) (abs_nonneg (lam * t))) hQ0
  have h8 := mul_nonneg (abs_nonneg lam) hR0
  linarith

/-- The expectations of a matrix `O` in two vectors differ by at most
`‖O‖ (‖χ‖ + ‖φ‖) ‖χ - φ‖`. -/
theorem abs_re_star_dotProduct_mulVec_sub_le (O : Matrix ι ι ℂ) (χ φ : ι → ℂ) :
    |(star χ ⬝ᵥ O *ᵥ χ).re - (star φ ⬝ᵥ O *ᵥ φ).re| ≤
      ‖O‖ * (‖toLp 2 χ‖ + ‖toLp 2 φ‖) * ‖toLp 2 (χ - φ)‖ := by
  have h1 : star χ ⬝ᵥ O *ᵥ χ - star φ ⬝ᵥ O *ᵥ φ =
      star (χ - φ) ⬝ᵥ O *ᵥ χ + star φ ⬝ᵥ O *ᵥ (χ - φ) := by
    rw [star_sub, sub_dotProduct, mulVec_sub, dotProduct_sub]
    ring
  rw [← Complex.sub_re, h1]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  have h2 := (norm_star_dotProduct_le (χ - φ) (O *ᵥ χ)).trans
    (mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le O χ) (norm_nonneg _))
  have h3 := (norm_star_dotProduct_le φ (O *ᵥ (χ - φ))).trans
    (mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le O (χ - φ)) (norm_nonneg _))
  linarith

/-- **The complement of the energy zero stays orthogonal to it in first order.** For `H₀ χ = 0` the
evolution of a vector `H₀ r` has the inner product at most `2 |λ| ‖H₁‖ ‖χ‖ ‖r‖` with `χ`, for all
times. -/
theorem norm_star_dotProduct_exp_mulVec_range_le {lam : ℝ}
    (hH : (H₀ + (lam : ℂ) • H₁).IsHermitian) {χ : ι → ℂ} (hχ : H₀ *ᵥ χ = 0) (r : ι → ℂ) (t : ℝ) :
    ‖star χ ⬝ᵥ exp ((-t) • (Complex.I • (H₀ + (lam : ℂ) • H₁))) *ᵥ (H₀ *ᵥ r)‖ ≤
      2 * |lam| * (‖H₁‖ * ‖toLp 2 χ‖ * ‖toLp 2 r‖) := by
  set H := H₀ + (lam : ℂ) • H₁
  set U := exp ((-t) • (Complex.I • H))
  have hU : U ∈ unitary (Matrix ι ι ℂ) := exp_smul_I_smul_mem_unitary hH (-t)
  have hUH : U * H = H * U :=
    ((((Commute.refl H).smul_left Complex.I).smul_left (-t)).exp_left).eq
  have h1 : H₀ *ᵥ r = H *ᵥ r - (lam : ℂ) • H₁ *ᵥ r := by
    simp only [H]
    rw [add_mulVec, smul_mulVec, add_sub_cancel_right]
  have h2 : H *ᵥ χ = (lam : ℂ) • H₁ *ᵥ χ := by
    simp only [H]
    rw [add_mulVec, hχ, zero_add, smul_mulVec]
  have h3 : star χ ⬝ᵥ U *ᵥ (H₀ *ᵥ r) =
      star ((lam : ℂ) • H₁ *ᵥ χ) ⬝ᵥ U *ᵥ r - star χ ⬝ᵥ U *ᵥ ((lam : ℂ) • H₁ *ᵥ r) := by
    rw [h1, mulVec_sub, dotProduct_sub, mulVec_mulVec, hUH, ← mulVec_mulVec,
      star_dotProduct_mulVec_of_isHermitian hH, h2]
  have hl : ∀ v : ι → ℂ, ‖toLp 2 ((lam : ℂ) • H₁ *ᵥ v)‖ ≤ |lam| * (‖H₁‖ * ‖toLp 2 v‖) := fun v ↦ by
    rw [toLp_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le _ _) (abs_nonneg _)
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  have h4 := (norm_star_dotProduct_le ((lam : ℂ) • H₁ *ᵥ χ) (U *ᵥ r)).trans
    (mul_le_mul_of_nonneg_right (hl χ) (norm_nonneg _))
  have h5 := (norm_star_dotProduct_le χ (U *ᵥ ((lam : ℂ) • H₁ *ᵥ r))).trans
    (mul_le_mul_of_nonneg_left ((norm_toLp_mulVec_of_mem_unitary hU _).trans_le (hl r))
      (norm_nonneg _))
  rw [norm_toLp_mulVec_of_mem_unitary hU] at h4
  linarith

omit [DecidableEq ι] in
/-- The expectation of a positive matrix in a sum of two vectors. -/
theorem le_re_star_add_dotProduct_mulVec {T : Matrix ι ι ℂ} (hT : T.IsHermitian)
    (hT0 : ∀ v : ι → ℂ, 0 ≤ (star v ⬝ᵥ T *ᵥ v).re) (α β : ι → ℂ) :
    (star α ⬝ᵥ T *ᵥ α).re + 2 * (star (T *ᵥ α) ⬝ᵥ β).re ≤
      (star (α + β) ⬝ᵥ T *ᵥ (α + β)).re := by
  have h1 : star α ⬝ᵥ T *ᵥ β = star (T *ᵥ α) ⬝ᵥ β := star_dotProduct_mulVec_of_isHermitian hT _ _
  have h2 : (star β ⬝ᵥ T *ᵥ α).re = (star (T *ᵥ α) ⬝ᵥ β).re := by
    have h3 : star β ⬝ᵥ T *ᵥ α = star (star (T *ᵥ α) ⬝ᵥ β) := by
      rw [star_dotProduct]
    rw [h3, Complex.star_def, Complex.conj_re]
  rw [star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, Complex.add_re,
    Complex.add_re, Complex.add_re, h2, h1]
  linarith [hT0 β]

/-- **A state that is the difference of an oscillating and a stationary vector.** Let `H₀ P = 0`,
`H₀ M = 0`, let `P` oscillate with `z` as in `exists_norm_exp_sub_oscillation_le`, and let
`H₁ M = H₀ u'`. Then `(P - M) / 2` evolves to `(cos(ω s) P - i (sin(ω s) / ω) z - M) / 2` at the
time `t = s / λ`, up to `C |λ| (1 + |s|)`. -/
theorem exists_norm_exp_sub_half_oscillation_le (hH₀ : H₀.IsHermitian) (hH₁ : H₁.IsHermitian)
    {P M z u w u' : ι → ℂ} {ω : ℝ} (hP : H₀ *ᵥ P = 0) (hM : H₀ *ᵥ M = 0) (hz : H₀ *ᵥ z = 0)
    (h1 : H₁ *ᵥ P = z + H₀ *ᵥ u) (h2 : H₁ *ᵥ z = ((ω ^ 2 : ℝ) : ℂ) • P + H₀ *ᵥ w)
    (hω : ω = 0 → z = 0) (h3 : H₁ *ᵥ M = H₀ *ᵥ u') :
    ∃ C, 0 ≤ C ∧ ∀ lam t : ℝ,
      ‖toLp 2 (exp ((-t) • (Complex.I • (H₀ + (lam : ℂ) • H₁))) *ᵥ ((1 / 2 : ℂ) • (P - M)) -
        (1 / 2 : ℂ) • ((Real.cos (ω * (lam * t)) : ℂ) • P -
          (Complex.I * (Real.sin (ω * (lam * t)) / ω : ℝ)) • z - M))‖ ≤
        C * (|lam| * (1 + |lam * t|)) := by
  obtain ⟨C, hC, b⟩ := exists_norm_exp_sub_oscillation_le hH₀ hH₁ hP hz h1 h2 hω
  obtain ⟨C', hC', b'⟩ := exists_norm_exp_sub_oscillation_le (z := 0) (w := 0) (ω := 0) hH₀ hH₁ hM
    (mulVec_zero _) (h3.trans (zero_add _).symm) (by simp) fun _ ↦ rfl
  refine ⟨C + C', by positivity, fun lam t ↦ ?_⟩
  have b := b lam t
  have b' := b' lam t
  simp only [zero_mul, Real.cos_zero, Complex.ofReal_one, one_smul, smul_zero, sub_zero] at b'
  set U := exp ((-t) • (Complex.I • (H₀ + (lam : ℂ) • H₁)))
  set v := (Real.cos (ω * (lam * t)) : ℂ) • P -
    (Complex.I * (Real.sin (ω * (lam * t)) / ω : ℝ)) • z
  have h : U *ᵥ ((1 / 2 : ℂ) • (P - M)) - (1 / 2 : ℂ) • (v - M) =
      (1 / 2 : ℂ) • ((U *ᵥ P - v) - (U *ᵥ M - M)) := by
    rw [mulVec_smul, mulVec_sub]
    module
  rw [h, toLp_smul, norm_smul, toLp_sub]
  have h4 := (norm_sub_le (toLp 2 (U *ᵥ P - v)) (toLp 2 (U *ᵥ M - M))).trans (add_le_add b b')
  have h5 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  have h6 : 0 ≤ (C + C') * (|lam| * (1 + |lam * t|)) := by positivity
  rw [h5]
  linarith

end ManyBody

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PeriodicAverage
import LGTLean.Net.SchriefferWolff.ClosedDerivation
import LGTLean.Net.SchriefferWolff.DirectRotation

/-!
# One rotation of a perturbed Hamiltonian, with the unperturbed part entering as a derivation

Let `δ = [H₀, ·]` be a closed derivation of a C*-algebra, let `S` with `S* = -S` lie in its domain,
and let `R = δ(S)`. Then `e^S` lies in the domain, and for every `W`
```
e^S (H₀ + W) = (H₀ + W') e^S,        W' = e^S W e^{-S} - ∫₀¹ e^{tS} R e^{-tS} dt
```
(`ManyBody.IsClosedDerivation.exp_mem_rotated`; the first identity is stated for `δ`, since `H₀`
need not exist in the algebra). Taylor's formula gives, with constants that do not contain the norm
of `S`,
```
‖W' - (W - R)‖ ≤ ‖[S, W]‖ + ‖[S, R]‖ / 2,
‖W' - (W - R + [S, W] - [S, R] / 2)‖ ≤ ‖[S, [S, W]]‖ / 2 + ‖[S, [S, R]]‖ / 6.
```
This is the point where a sum `S` of local terms of a large system can be used: the norm of `S`
grows with the number of terms, but the norms of the commutators are bounded by the number of terms
times a constant, see `LGTLean.Net.SchriefferWolff.LocalTerms`.

This file mentions no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, `HtransfT` (line 1828), where all orders of the expansion are kept and `H₀`
is a matrix.

## Main definitions

* `ManyBody.duhamel` — `∫₀¹ e^{tS} R e^{-tS} dt`.
* `ManyBody.rotated` — `W'`.

## Main results

* `ManyBody.IsClosedDerivation.exp_mem_rotated` — the transformation.
* `ManyBody.norm_rotated_sub_le`, `ManyBody.norm_rotated_sub_sub_le` — the two bounds.
-/

open NormedSpace MeasureTheory LGT.PeriodicAverage
open scoped Nat

namespace ManyBody

variable {A : Type*} [CStarAlgebra A]

/-! ### Taylor's formula for a conjugation -/

theorem isSelfAdjoint_neg_I_smul {S : A} (hS : star S = -S) :
    IsSelfAdjoint (-Complex.I • S) := by
  rw [IsSelfAdjoint, star_smul, hS, star_neg, Complex.star_def, Complex.conj_I, neg_neg, smul_neg,
    neg_smul]

theorem I_smul_neg_I_smul (S : A) : Complex.I • (-Complex.I • S) = S := by
  rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

theorem flow_neg_I_smul_one (S X : A) : flow (-Complex.I • S) 1 X = exp S * X * exp (-S) := by
  rw [flow, I_smul_neg_I_smul, one_smul, neg_one_smul]

variable {S : A} (hS : star S = -S)
include hS

/-- `‖e^{tS} X e^{-tS} - X‖ ≤ t ‖[S, X]‖`. -/
theorem norm_flow_sub_le_lie (X : A) {t : ℝ} (ht : 0 ≤ t) :
    ‖flow (-Complex.I • S) t X - X‖ ≤ t * ‖⁅S, X⁆‖ := by
  refine (norm_flow_sub_le X t (isSelfAdjoint_neg_I_smul hS)).trans_eq ?_
  rw [smul_lie', norm_smul, norm_neg, Complex.norm_I, one_mul, abs_of_nonneg ht]

/-- `‖e^{tS} X e^{-tS} - X - t [S, X]‖ ≤ t² ‖[S, [S, X]]‖ / 2`. -/
theorem norm_flow_sub_sub_le (X : A) {t : ℝ} (ht : 0 ≤ t) :
    ‖flow (-Complex.I • S) t X - X - t • ⁅S, X⁆‖ ≤ t ^ 2 / 2 * ‖⁅S, ⁅S, X⁆⁆‖ := by
  set C := ‖⁅S, ⁅S, X⁆⁆‖
  have hflow : ∀ s : ℝ, ⁅S, flow (-Complex.I • S) s X⁆ =
      flow (-Complex.I • S) s ⁅S, X⁆ := fun s ↦ by
    have h : Commute S (-Complex.I • S) := (Commute.refl S).smul_right _
    rw [Ring.lie_def, Ring.lie_def, ← flow_mul_left _ _ _ h, ← flow_mul_right _ _ _ h,
      sub_eq_add_neg, sub_eq_add_neg, flow_add, ← neg_one_smul ℂ (X * S), flow_smul,
      neg_one_smul]
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ flow (-Complex.I • S) s X - X - s • ⁅S, X⁆)
      (flow (-Complex.I • S) s ⁅S, X⁆ - ⁅S, X⁆) s := fun s ↦ by
    have h1 := hasDerivAt_flow (-Complex.I • S) X s
    rw [I_smul_neg_I_smul, hflow] at h1
    have h2 := (hasDerivAt_id s).smul_const ⁅S, X⁆
    rw [one_smul] at h2
    exact (h1.sub_const X).sub h2
  have hB : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 * C) (s * C) s := fun s ↦ by
    refine (((hasDerivAt_pow 2 s).div_const 2).mul_const C).congr_deriv ?_
    simp
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
    (f := fun s : ℝ ↦ flow (-Complex.I • S) s X - X - s • ⁅S, X⁆)
    (B := fun s ↦ s ^ 2 / 2 * C) (B' := fun s ↦ s * C)
    (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hd s).hasDerivWithinAt) (by simp) hB (fun s hs ↦ norm_flow_sub_le_lie hS _ hs.1)
    ⟨ht, le_rfl⟩

/-- `‖e^S X e^{-S} - X‖ ≤ ‖[S, X]‖`. -/
theorem norm_exp_conj_sub_le (X : A) : ‖exp S * X * exp (-S) - X‖ ≤ ‖⁅S, X⁆‖ := by
  rw [← flow_neg_I_smul_one]
  exact (norm_flow_sub_le_lie hS X zero_le_one).trans_eq (one_mul _)

/-- `‖e^S X e^{-S} - X - [S, X]‖ ≤ ‖[S, [S, X]]‖ / 2`. -/
theorem norm_exp_conj_sub_sub_le (X : A) :
    ‖exp S * X * exp (-S) - X - ⁅S, X⁆‖ ≤ ‖⁅S, ⁅S, X⁆⁆‖ / 2 := by
  have h := norm_flow_sub_sub_le hS X zero_le_one
  rw [flow_neg_I_smul_one, one_smul] at h
  linarith

/-- Conjugation by `e^S` does not increase norms. -/
theorem norm_exp_conj_le_of_star_eq_neg (X : A) : ‖exp S * X * exp (-S)‖ ≤ ‖X‖ := by
  rw [← flow_neg_I_smul_one]
  exact norm_flow_le X 1 (isSelfAdjoint_neg_I_smul hS)

omit hS in
/-- **The average of a conjugation**, `∫₀¹ e^{tS} R e^{-tS} dt`. -/
noncomputable def duhamel (S R : A) : A := ∫ t in (0 : ℝ)..1, flow (-Complex.I • S) t R

omit hS in
private theorem intervalIntegrable_flow (S R : A) :
    IntervalIntegrable (fun t : ℝ ↦ flow (-Complex.I • S) t R) volume 0 1 :=
  (continuous_flow _ R).intervalIntegrable _ _

omit hS in
theorem duhamel_sub (S R R' : A) : duhamel S (R - R') = duhamel S R - duhamel S R' := by
  rw [duhamel, duhamel, duhamel, ← intervalIntegral.integral_sub (intervalIntegrable_flow S R)
    (intervalIntegrable_flow S R')]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [flow, mul_sub, sub_mul]

/-- `‖∫₀¹ e^{tS} R e^{-tS} dt - R‖ ≤ ‖[S, R]‖ / 2`. -/
theorem norm_duhamel_sub_le (R : A) : ‖duhamel S R - R‖ ≤ ‖⁅S, R⁆‖ / 2 := by
  have h1 : duhamel S R - R = ∫ t in (0 : ℝ)..1, (flow (-Complex.I • S) t R - R) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_flow S R) intervalIntegrable_const]
    simp [duhamel]
  have h2 : ∫ t in (0 : ℝ)..1, t * ‖⁅S, R⁆‖ = ‖⁅S, R⁆‖ / 2 := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  rw [h1, ← h2]
  exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (.of_forall fun t ht ↦ norm_flow_sub_le_lie hS R ht.1.le)
    ((continuous_id.mul continuous_const).intervalIntegrable _ _)

/-- `‖∫₀¹ e^{tS} R e^{-tS} dt - R - [S, R] / 2‖ ≤ ‖[S, [S, R]]‖ / 6`. -/
theorem norm_duhamel_sub_sub_le (R : A) :
    ‖duhamel S R - R - (2⁻¹ : ℝ) • ⁅S, R⁆‖ ≤ ‖⁅S, ⁅S, R⁆⁆‖ / 6 := by
  have h0 : IntervalIntegrable (fun t : ℝ ↦ t • ⁅S, R⁆) volume 0 1 :=
    (continuous_id.smul continuous_const).intervalIntegrable _ _
  have h1 : duhamel S R - R - (2⁻¹ : ℝ) • ⁅S, R⁆ =
      ∫ t in (0 : ℝ)..1, (flow (-Complex.I • S) t R - R - t • ⁅S, R⁆) := by
    rw [intervalIntegral.integral_sub ((intervalIntegrable_flow S R).sub intervalIntegrable_const)
      h0, intervalIntegral.integral_sub (intervalIntegrable_flow S R) intervalIntegrable_const,
      intervalIntegral.integral_smul_const, integral_id]
    simp [duhamel]
  have h2 : ∫ t in (0 : ℝ)..1, t ^ 2 / 2 * ‖⁅S, ⁅S, R⁆⁆‖ = ‖⁅S, ⁅S, R⁆⁆‖ / 6 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_pow]
    norm_num
    ring
  rw [h1, ← h2]
  exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (.of_forall fun t ht ↦ norm_flow_sub_sub_le hS R ht.1.le)
    ((((continuous_id.pow 2).div_const 2).mul continuous_const).intervalIntegrable _ _)

omit hS in
/-- The average of a conjugation is the series `Σ_k (ad S)^k (R) / (k + 1)!`. -/
theorem duhamel_eq_tsum (S R : A) :
    duhamel S R = ∑' k, (((k + 1)! : ℂ)⁻¹) • (adMap S ^ k) R := by
  set c : ℕ → A := fun k ↦ (k ! : ℂ)⁻¹ • (adMap S ^ k) R with hc
  have hsum : ∀ t : ℝ, HasSum (fun k ↦ t ^ k • c k) (flow (-Complex.I • S) t R) := fun t ↦ by
    have h1 := (ContinuousLinearMap.apply ℂ A R).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (adMap (t • S)))
    have h2 : exp (adMap (t • S)) R = flow (-Complex.I • S) t R := by
      rw [exp_adMap_apply, flow, I_smul_neg_I_smul, neg_smul]
    have h3 : ∀ k, (adMap (t • S) ^ k) R = t ^ k • (adMap S ^ k) R := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, adMap_apply, real_smul_lie, pow_succ' (adMap S),
          mul_apply_eq_comp, adMap_apply, Ring.lie_def, Ring.lie_def, mul_smul_comm,
          smul_mul_assoc, ← smul_sub, smul_smul, pow_succ' t]
    rw [← h2]
    refine h1.congr_fun fun k ↦ ?_
    simp only [ContinuousLinearMap.apply_apply, _root_.smul_apply, h3, hc]
    rw [smul_comm]
  have hb : ∀ k (t : ℝ), t ∈ Set.uIoc 0 1 → ‖t ^ k • c k‖ ≤ ‖adMap S‖ ^ k / k ! * ‖R‖ :=
    fun k t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [hc]
      simp only
      rw [norm_smul, norm_smul, norm_inv, Complex.norm_natCast, norm_pow,
        Real.norm_of_nonneg ht.1.le]
      calc t ^ k * ((k ! : ℝ)⁻¹ * ‖(adMap S ^ k) R‖)
          ≤ 1 * ((k ! : ℝ)⁻¹ * (‖adMap S‖ ^ k * ‖R‖)) := by
            gcongr
            · exact pow_le_one₀ ht.1.le ht.2
            · exact norm_adMap_pow_apply_le_pow S k R
        _ = _ := by ring
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0)
    (b := 1) (F := fun k t ↦ t ^ k • c k) (fun k _ ↦ ‖adMap S‖ ^ k / k ! * ‖R‖)
    (fun k ↦ ((continuous_id.pow k).smul continuous_const).aestronglyMeasurable)
    (fun k ↦ .of_forall (hb k))
    (.of_forall fun _ _ ↦ (Real.summable_pow_div_factorial ‖adMap S‖).mul_right ‖R‖)
    intervalIntegrable_const (.of_forall fun t _ ↦ hsum t)
  have h1 : ∀ k, ∫ t in (0 : ℝ)..1, t ^ k • c k = ((k + 1)! : ℂ)⁻¹ • (adMap S ^ k) R := fun k ↦ by
    rw [intervalIntegral.integral_smul_const, integral_pow, hc]
    simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, sub_zero]
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    rw [mul_inv, one_div]
  simp only [h1] at h
  exact h.tsum_eq.symm

/-! ### The rotation -/

omit hS in
/-- **The transformed perturbation** `W' = e^S W e^{-S} - ∫₀¹ e^{tS} R e^{-tS} dt`, for
`R = [H₀, S]`. -/
noncomputable def rotated (S R W : A) : A := exp S * W * exp (-S) - duhamel S R

omit hS in
/-- **One rotation**: if `R = δ(S)` for a closed derivation `δ = [H₀, ·]`, then
`δ(e^S) = e^S W - W' e^S`, that is `e^S (H₀ + W) = (H₀ + W') e^S`. Source: arXiv:1105.0675,
`HtransfT`, line 1828, for matrices. -/
theorem IsClosedDerivation.exp_mem_rotated {δ : A →ₗ.[ℂ] A} (hδ : IsClosedDerivation δ) {S R : A}
    (h : (S, R) ∈ δ.graph) (W : A) :
    (exp S, exp S * W - rotated S R W * exp S) ∈ δ.graph := by
  have h1 := hδ.exp_mem_tsum h
  rw [← duhamel_eq_tsum] at h1
  convert h1 using 2
  rw [rotated, sub_mul, mul_assoc _ (exp (-S)), DirectRotation.exp_neg_mul_exp, mul_one,
    sub_sub_cancel]

/-- **The first-order bound** `‖W' - (W - R)‖ ≤ ‖[S, W]‖ + ‖[S, R]‖ / 2`. -/
theorem norm_rotated_sub_le (R W : A) :
    ‖rotated S R W - (W - R)‖ ≤ ‖⁅S, W⁆‖ + ‖⁅S, R⁆‖ / 2 := by
  have h : rotated S R W - (W - R) = (exp S * W * exp (-S) - W) - (duhamel S R - R) := by
    rw [rotated]
    abel
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add (norm_exp_conj_sub_le hS W) (norm_duhamel_sub_le hS R))

/-- **The second-order bound**
`‖W' - (W - R + [S, W] - [S, R] / 2)‖ ≤ ‖[S, [S, W]]‖ / 2 + ‖[S, [S, R]]‖ / 6`. -/
theorem norm_rotated_sub_sub_le (R W : A) :
    ‖rotated S R W - (W - R + (⁅S, W⁆ - (2⁻¹ : ℝ) • ⁅S, R⁆))‖ ≤
      ‖⁅S, ⁅S, W⁆⁆‖ / 2 + ‖⁅S, ⁅S, R⁆⁆‖ / 6 := by
  have h : rotated S R W - (W - R + (⁅S, W⁆ - (2⁻¹ : ℝ) • ⁅S, R⁆)) =
      (exp S * W * exp (-S) - W - ⁅S, W⁆) - (duhamel S R - R - (2⁻¹ : ℝ) • ⁅S, R⁆) := by
    rw [rotated]
    abel
  rw [h]
  exact (norm_sub_le _ _).trans
    (add_le_add (norm_exp_conj_sub_sub_le hS W) (norm_duhamel_sub_sub_le hS R))

/-- The transformed perturbation is self-adjoint if `W` and `R` are. -/
theorem isSelfAdjoint_rotated {R W : A} (hR : IsSelfAdjoint R) (hW : IsSelfAdjoint W) :
    IsSelfAdjoint (rotated S R W) := by
  have hN := isSelfAdjoint_neg_I_smul hS
  have h1 : IsSelfAdjoint (exp S * W * exp (-S)) := by
    rw [← flow_neg_I_smul_one, IsSelfAdjoint, star_flow _ _ hN, hW.star_eq]
  refine h1.sub ?_
  rw [IsSelfAdjoint, duhamel, star_integral]
  simp only [star_flow _ _ hN, hR.star_eq]

end ManyBody

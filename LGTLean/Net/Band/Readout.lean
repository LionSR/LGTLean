/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Norm.MatrixToEuclidean
import LGTLean.Net.GappedVacua
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

/-!
# Distinguishing two approximate eigenvectors in the algebra of the observable

If two unit vectors have residuals at most `ε` at the values `m ± d` of a
Hermitian matrix, the observable `2 d (x-m) / (d² + (x-m)²)` distinguishes
them with a loss at most `ε² / d²`. It belongs to every local algebra
containing the original observable. Neither simplicity nor a gap in its
spectrum is needed.

This elementary functional calculus estimate belongs in QICLean once
its use for compressed observables has been tested.
-/

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder InnerProductSpace ComplexOrder

noncomputable section

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A contraction with values ±1 at the two prescribed points. -/
def readout (m d x : ℝ) : ℝ := 2 * d * (x - m) / (d ^ 2 + (x - m) ^ 2)

theorem readout_continuous (m : ℝ) {d : ℝ} (hd : 0 < d) :
    Continuous (readout m d) := by
  unfold readout
  refine Continuous.div (f := fun x ↦ 2 * d * (x - m)) (g := fun x ↦ d ^ 2 + (x - m) ^ 2)
    (by fun_prop) (by fun_prop) fun _ ↦ by positivity

theorem abs_readout_le (m x : ℝ) {d : ℝ} (hd : 0 < d) : |readout m d x| ≤ 1 := by
  have hp : 0 < d ^ 2 + (x - m) ^ 2 := by positivity
  rw [readout, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul, abs_le]
  constructor <;> nlinarith [sq_nonneg (d - (x - m)), sq_nonneg (d + (x - m))]

theorem readout_pos_error (m x : ℝ) {d : ℝ} (hd : 0 < d) :
    d ^ 2 * (1 - readout m d x) ≤ (x - (m + d)) ^ 2 := by
  have hp : 0 < d ^ 2 + (x - m) ^ 2 := by positivity
  unfold readout
  field_simp
  nlinarith [mul_nonneg (sq_nonneg (x - m)) (sq_nonneg (x - (m + d)))]

theorem readout_neg_error (m x : ℝ) {d : ℝ} (hd : 0 < d) :
    d ^ 2 * (1 - -readout m d x) ≤ (x - (m - d)) ^ 2 := by
  have hp : 0 < d ^ 2 + (x - m) ^ 2 := by positivity
  unfold readout
  field_simp
  nlinarith [mul_nonneg (sq_nonneg (x - m)) (sq_nonneg (x - (m - d)))]

private theorem re_inner_le {A B : Matrix n n ℂ} (h : A ≤ B) (x : EuclideanSpace ℂ n) :
    (⟪x, toEuclideanLin A x⟫_ℂ).re ≤ (⟪x, toEuclideanLin B x⟫_ℂ).re := by
  have hp := (isPositive_toEuclideanLin_iff.mpr
    (nonneg_iff_posSemidef.mp (sub_nonneg.mpr h))).re_inner_nonneg_right x
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, RCLike.re_to_complex, Complex.sub_re] at hp
  exact sub_nonneg.mp hp

private theorem residual_bound {F : Matrix n n ℂ} (hF : F.IsHermitian) {f : ℝ → ℝ}
    (hf : Continuous f) {a d : ℝ} (h : ∀ t, d ^ 2 * (1 - f t) ≤ (t - a) ^ 2)
    {x : EuclideanSpace ℂ n} (hx : ‖x‖ = 1) :
    d ^ 2 * (1 - (⟪x, toEuclideanLin (cfc f F) x⟫_ℂ).re) ≤
      ‖toEuclideanLin F x - (a : ℂ) • x‖ ^ 2 := by
  have hle : cfc (fun t ↦ d ^ 2 * (1 - f t)) F ≤ cfc (fun t : ℝ ↦ (t - a) ^ 2) F :=
    cfc_mono (fun t _ ↦ h t) (by fun_prop) (by fun_prop)
  have hc : ContinuousOn f (spectrum ℝ F) := hf.continuousOn
  rw [cfc_const_mul (d ^ 2) (fun t ↦ 1 - f t) F (by fun_prop),
    cfc_sub (fun _ ↦ (1 : ℝ)) f F (by fun_prop) hc, cfc_const_one ℝ F hF.isSelfAdjoint,
    cfc_pow (fun t ↦ t - a) 2 F (by fun_prop) hF.isSelfAdjoint,
    cfc_sub (fun t ↦ t) (fun _ ↦ a) F, cfc_id' ℝ F hF.isSelfAdjoint,
    cfc_const a F hF.isSelfAdjoint, Algebra.algebraMap_eq_smul_one,
    ← Complex.coe_smul, ← Complex.coe_smul, sq (F - _)] at hle
  have hD : (F - (a : ℂ) • 1).IsHermitian :=
    hF.sub (isHermitian_one.smul (by simp [isSelfAdjoint_iff]))
  have hq := re_inner_le hle x
  rw [toEuclideanLin_mul_apply, LGT.inner_toEuclideanLin_comm hD,
    inner_self_eq_norm_sq_to_K] at hq
  simp only [map_smul, map_sub, LinearMap.sub_apply, LinearMap.smul_apply,
    toLpLin_one, LinearMap.id_apply, inner_smul_right, inner_sub_right,
    inner_self_eq_norm_sq_to_K, hx, Complex.ofReal_pow] at hq
  simpa [← Complex.ofReal_pow] using hq

/-- **Local amplification.** The two approximate eigenvectors need not be orthogonal.
The observable is in the given algebra and its norm is at most one. -/
theorem exists_readout (S : StarSubalgebra ℂ (Matrix n n ℂ)) {F : Matrix n n ℂ}
    (hF : F.IsHermitian) (hS : F ∈ S) {m d ε : ℝ} (hd : 0 < d)
    {x y : EuclideanSpace ℂ n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxF : ‖toEuclideanLin F x - ((m + d : ℝ) : ℂ) • x‖ ≤ ε)
    (hyF : ‖toEuclideanLin F y - ((m - d : ℝ) : ℂ) • y‖ ≤ ε) :
    ∃ B ∈ S, B.IsHermitian ∧ ‖B‖ ≤ 1 ∧
      d ^ 2 * (1 - (⟪x, toEuclideanLin B x⟫_ℂ).re) ≤ ε ^ 2 ∧
      d ^ 2 * (1 + (⟪y, toEuclideanLin B y⟫_ℂ).re) ≤ ε ^ 2 := by
  let f := readout m d
  have hf : Continuous f := readout_continuous m hd
  have : IsClosed (S : Set (Matrix n n ℂ)) :=
    S.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional
  refine ⟨cfc f F, cfc_mem (𝕜' := ℂ) f hS, isHermitian_iff_isSelfAdjoint.mpr
    (cfc_predicate f F), norm_cfc_le zero_le_one fun t _ ↦ ?_, ?_, ?_⟩
  · exact (Real.norm_eq_abs _).trans_le (abs_readout_le m t hd)
  · exact (residual_bound hF hf (fun t ↦ readout_pos_error m t hd) hx).trans
      (pow_le_pow_left₀ (norm_nonneg _) hxF 2)
  · have H := (residual_bound hF (f := fun t ↦ -f t) hf.neg
      (fun t ↦ readout_neg_error m t hd) hy).trans (pow_le_pow_left₀ (norm_nonneg _) hyF 2)
    rw [cfc_neg f F, map_neg, LinearMap.neg_apply, inner_neg_right,
      Complex.neg_re, sub_neg_eq_add] at H
    exact H

end ManyBody

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LaplaceZeroSet
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Quadratic growth away from a product of zero sets

Let `V : E → ℝ` be nonnegative and continuously differentiable on a finite-dimensional normed space,
with the zero set `K`. The structure `Laplace.Certificate V K` of `LGTLean/Net/LaplaceZeroSet.lean`
contains the data that express that `V` grows quadratically away from `K`: a number `δ > 0`, a
constant `C ≥ 0` and `C¹` fields `X x, Q x ∈ E` and `A x : E* → E`, such that where `V x ≤ δ` one
has `V x ≤ C DV(x)(X x)`, `|φ (Q x) - DV(x)(A x φ)| ≤ C ‖φ‖ V x` for all `φ ∈ E*`, and some `k ∈ K`
with `‖x - k‖² ≤ C V x` and `‖x - k - Q x‖ ≤ C V x`.

For a finite set `L`, the function `x ↦ ∑ l, V (x l)` on `L → E` has the product of the sets `K` as
its zero set, and this file builds a certificate for it with the same `δ` and `C`. The fields act on
each factor separately, and since `V ≥ 0` each `V (x l)` is at most the sum.

## Main definitions

* `Laplace.sumPotential`: the function `x ↦ ∑ l, V (x l)`.
* `Laplace.restrictFactor`: the restriction of a linear functional on `L → E` to one factor.
* `Laplace.Certificate.pi`: the certificate of the product.
-/

open Set

noncomputable section

namespace Laplace

variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype L] {V : E → ℝ} {K : Set E}

/-- The function `x ↦ ∑ l, V (x l)` on the product `L → E`. -/
def sumPotential (L : Type*) [Fintype L] (V : E → ℝ) (x : L → E) : ℝ := ∑ l, V (x l)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem sumPotential_nonneg (h0 : ∀ x, 0 ≤ V x) (x : L → E) : 0 ≤ sumPotential L V x :=
  Finset.sum_nonneg fun _ _ ↦ h0 _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem le_sumPotential (h0 : ∀ x, 0 ≤ V x) (x : L → E) (l : L) :
    V (x l) ≤ sumPotential L V x :=
  Finset.single_le_sum (f := fun l ↦ V (x l)) (fun _ _ ↦ h0 _) (Finset.mem_univ l)

omit [FiniteDimensional ℝ E] in
theorem contDiff_factor {n : WithTop ℕ∞} (l : L) : ContDiff ℝ n fun x : L → E ↦ x l :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L ↦ E) l).contDiff

omit [FiniteDimensional ℝ E] in
theorem contDiff_sumPotential {n : WithTop ℕ∞} (hV : ContDiff ℝ n V) :
    ContDiff ℝ n (sumPotential L V) :=
  ContDiff.sum fun l _ ↦ hV.comp (contDiff_factor l)

omit [FiniteDimensional ℝ E] in
/-- The derivative of `x ↦ ∑ l, V (x l)` at `x` in the direction `h` is `∑ l, DV(x l)(h l)`. -/
theorem fderiv_sumPotential (hV : ContDiff ℝ 1 V) (x h : L → E) :
    fderiv ℝ (sumPotential L V) x h = ∑ l, fderiv ℝ V (x l) (h l) := by
  have hd : HasFDerivAt (sumPotential L V)
      (∑ l, (fderiv ℝ V (x l)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L ↦ E) l))
      x :=
    HasFDerivAt.fun_sum fun l _ ↦
      ((hV.differentiable one_ne_zero (x l)).hasFDerivAt).comp x
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L ↦ E) l).hasFDerivAt
  rw [hd.fderiv]
  simp

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If `V ≥ 0` is continuous and `{V ≤ δ}` is compact, then `{x | ∑ l, V (x l) ≤ δ}` is compact. -/
theorem isCompact_sumPotential_le (hV : Continuous V) (h0 : ∀ x, 0 ≤ V x) {δ : ℝ}
    (hc : IsCompact {x | V x ≤ δ}) : IsCompact {x : L → E | sumPotential L V x ≤ δ} := by
  refine (isCompact_univ_pi fun _ : L ↦ hc).of_isClosed_subset
    (isClosed_le (continuous_finsetSum _ fun l _ ↦ hV.comp (continuous_apply l))
      continuous_const) fun x hx l _ ↦ ?_
  exact (le_sumPotential h0 x l).trans hx

variable [DecidableEq L]

/-- The restriction of a continuous linear functional on the product `L → E` to the factor `l`, as a
continuous linear map. -/
def restrictFactor (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (l : L) :
    ((L → E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E (L → E) ℝ).flip
    (ContinuousLinearMap.single ℝ (fun _ : L ↦ E) l)

omit [FiniteDimensional ℝ E] in
theorem restrictFactor_apply (l : L) (φ : (L → E) →L[ℝ] ℝ) (y : E) :
    restrictFactor E l φ y = φ (Pi.single l y) := rfl

omit [FiniteDimensional ℝ E] in
theorem norm_restrictFactor_le (l : L) (φ : (L → E) →L[ℝ] ℝ) :
    ‖restrictFactor E l φ‖ ≤ ‖φ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
  rw [restrictFactor_apply]
  exact (φ.le_opNorm _).trans (by rw [Pi.norm_single])

/-- If `V ≥ 0` is `C¹` and has a certificate with the zero set `K`, then `x ↦ ∑ l, V (x l)` has a
certificate with the zero set `∏_l K` and the same constants `δ` and `C`. -/
def Certificate.pi (c : Certificate V K) (hV : ContDiff ℝ 1 V) (h0 : ∀ x, 0 ≤ V x)
    (L : Type*) [Fintype L] [DecidableEq L] :
    Certificate (sumPotential L V) (univ.pi fun _ : L ↦ K) where
  Q x l := c.Q (x l)
  X x l := c.X (x l)
  A x := ContinuousLinearMap.pi fun l ↦ (c.A (x l)).comp (restrictFactor E l)
  δ := c.δ
  C := c.C
  δ_pos := c.δ_pos
  C_nonneg := c.C_nonneg
  contDiff_Q := contDiff_pi.2 fun l ↦ c.contDiff_Q.comp (contDiff_factor l)
  contDiff_X := contDiff_pi.2 fun l ↦ c.contDiff_X.comp (contDiff_factor l)
  contDiff_A := contDiff_clm_apply_iff.2 fun φ ↦ contDiff_pi.2 fun l ↦
    (c.contDiff_A.comp (contDiff_factor l)).clm_apply contDiff_const
  le_fderiv x hx := by
    rw [fderiv_sumPotential hV, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ ↦ c.le_fderiv _ ((le_sumPotential h0 x l).trans hx)
  near x hx := by
    choose k hk h1 h2 using fun l ↦ c.near _ ((le_sumPotential h0 x l).trans hx)
    have hC := c.C_nonneg
    have hS := sumPotential_nonneg h0 x
    have hle : ∀ l, c.C * V (x l) ≤ c.C * sumPotential L V x := fun l ↦
      mul_le_mul_of_nonneg_left (le_sumPotential h0 x l) hC
    refine ⟨k, fun l _ ↦ hk l, ?_, ?_⟩
    · rw [← Real.le_sqrt (norm_nonneg _) (by positivity), pi_norm_le_iff_of_nonneg
        (Real.sqrt_nonneg _)]
      intro l
      exact Real.le_sqrt_of_sq_le ((h1 l).trans (hle l))
    · rw [pi_norm_le_iff_of_nonneg (by positivity)]
      exact fun l ↦ (h2 l).trans (hle l)
  newton x hx φ := by
    have h : ∀ y : L → E, φ y = ∑ l, restrictFactor E l φ (y l) := by
      intro y
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      rfl
    rw [fderiv_sumPotential hV, h, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [sumPotential, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    refine (c.newton _ ((le_sumPotential h0 x l).trans hx) (restrictFactor E l φ)).trans ?_
    have := c.C_nonneg
    have := h0 (x l)
    gcongr
    exact norm_restrictFactor_le l φ

end Laplace

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The quadratic expansion of an even analytic function

Let `f` be a real function on a real normed space that is analytic at the origin and even. Then
there is a continuous bilinear form `B` with `f x = f 0 + B(x, x) + O(‖x‖⁴)` at the origin, because
the Taylor terms of odd order vanish. The form `B` is the second Taylor coefficient, and
`B(v, v) = lim_{t → 0} (f (t v) - f 0) / t²` for every direction `v`.

## Main definitions

* `LGT.HasQuadraticExpansion`: the expansion with a fourth-order remainder.

## Main results

* `LGT.exists_quadratic_expansion`: existence for even analytic functions.
* `LGT.HasQuadraticExpansion.tendsto`: the coefficient in a direction as a limit.
-/

open Filter Finset

noncomputable section

namespace LGT

open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ}

/-- The function `f` has the expansion `f x = f 0 + B(x, x) + O(‖x‖⁴)` at the origin, with the
continuous bilinear form `B`. -/
def HasQuadraticExpansion (f : V → ℝ) (B : V [×2] → L[ℝ] ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 (0 : V), |f x - f 0 - B (fun _ ↦ x)| ≤ C * ‖x‖ ^ 4

/-- For an `n`-linear form, `A(a x, …, a x) = aⁿ A(x, …, x)`. -/
theorem multilinear_smul_const {n : ℕ} (A : V [×n] → L[ℝ] ℝ) (a : ℝ) (x : V) :
    A (fun _ ↦ a • x) = a ^ n * A (fun _ ↦ x) := by
  simpa using A.map_smul_univ (fun _ ↦ a) (fun _ ↦ x)

/-- An even function that is analytic at the origin has a quadratic expansion there with a
fourth-order remainder. -/
theorem exists_quadratic_expansion (ha : AnalyticAt ℝ f 0) (he : ∀ x, f (-x) = f x) :
    ∃ B, HasQuadraticExpansion f B := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨C, hC, hc⟩ := (hp.isBigO_sub_partialSum_pow 4).exists_pos
  have h : ∀ᶠ x in 𝓝 (0 : V), |f x - p.partialSum 4 x| ≤ C * ‖x‖ ^ 4 := by
    filter_upwards [hc.bound] with x hx
    simpa only [zero_add, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)] using hx
  have hn : Tendsto (fun x : V ↦ -x) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : V))).neg
  refine ⟨p 2, C, hC, ?_⟩
  filter_upwards [h, hn.eventually h] with x h1 h2
  have h3 : p.partialSum 4 x + p.partialSum 4 (-x) =
      2 * (f 0 + p 2 (fun _ ↦ x)) := by
    have hneg (n : ℕ) : p n (fun _ ↦ -x) = (-1 : ℝ) ^ n * p n (fun _ ↦ x) := by
      simpa only [neg_one_smul] using multilinear_smul_const (p n) (-1) x
    simp only [FormalMultilinearSeries.partialSum, hneg, sum_range_succ, sum_range_zero,
      hp.coeff_zero]
    ring
  rw [he, norm_neg] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- If `f` has the quadratic expansion `B` at the origin, then `(f (t v) - f 0) / t² → B(v, v)` as
`t → 0`, `t ≠ 0`, for every `v`. -/
theorem HasQuadraticExpansion.tendsto {B : V [×2] → L[ℝ] ℝ}
    (h : HasQuadraticExpansion f B) (v : V) :
    Tendsto (fun t : ℝ ↦ (f (t • v) - f 0) / t ^ 2) (𝓝[≠] 0) (𝓝 (B (fun _ ↦ v))) := by
  obtain ⟨C, -, hC⟩ := h
  have h0 : Tendsto (fun t : ℝ ↦ t • v) (𝓝[≠] 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hi.smul_const v
  have h1 : Tendsto (fun t : ℝ ↦ C * ‖v‖ ^ 4 * t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hi.pow 2).const_mul (C * ‖v‖ ^ 4)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h1
  filter_upwards [h0.eventually hC, self_mem_nhdsWithin] with t ht ht₀
  have ht' : t ≠ 0 := ht₀
  rw [multilinear_smul_const, norm_smul, Real.norm_eq_abs, mul_pow, show |t| ^ 4 = t ^ 4 by
    rw [show 4 = 2 * 2 by rfl, pow_mul, sq_abs, pow_mul]] at ht
  rw [Real.norm_eq_abs, div_sub' (pow_ne_zero 2 ht'), abs_div, abs_of_nonneg (sq_nonneg t),
    div_le_iff₀ (sq_pos_of_ne_zero ht')]
  exact ht.trans_eq (by ring)

end LGT

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# A penalty term with a cutoff

Let `Y` be a bounded self-adjoint operator with `‖Y‖ ≤ y₀`, for example `Y = O - m` for an order
parameter `O` and one of its values `m`. The penalty `λ Y²` favors the states near the kernel of
`Y`. For an area law one needs terms that are constant on the states with large heights. Let `Q` be
the projection onto the states with small heights, and

`h = λ (Q Y² Q + y₀² (1 - Q))` (`ManyBody.cutPenalty`).

* `0 ≤ h ≤ λ y₀²`, `h` commutes with `Q`, and `h = λ y₀²` on the range of `1 - Q`.
* `ManyBody.le_inner_cutPenalty`: **`h ≥ (λ / 2) Y²` for every cutoff.** So the penalty is not less
  effective by more than a factor of two.
* `ManyBody.inner_cutPenalty_le`: `⟨v, h v⟩ ≤ 2 λ ‖Y v‖² + 3 λ y₀² ‖(1 - Q) v‖²`: the error in a low
  state with `Y v` small is the probability of the large heights.

This file mentions no gauge theory and belongs in QICLean.
-/

open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **The penalty with a cutoff**, `λ (Q Y² Q + y₀² (1 - Q))`. -/
def cutPenalty (lam y₀ : ℝ) (Y Q : E →L[ℂ] E) : E →L[ℂ] E :=
  (lam : ℂ) • (Q * (Y * Y) * Q + ((y₀ ^ 2 : ℝ) : ℂ) • (1 - Q))

variable {lam y₀ : ℝ} {Y Q : E →L[ℂ] E}

/-- The penalty is constant on the range of `1 - Q`. -/
theorem cutPenalty_mul_one_sub (hQQ : Q * Q = Q) :
    cutPenalty lam y₀ Y Q * (1 - Q) = ((lam * y₀ ^ 2 : ℝ) : ℂ) • (1 - Q) := by
  have h1 : Q * (1 - Q) = 0 := by rw [mul_sub, mul_one, hQQ, sub_self]
  have h2 : (1 - Q) * (1 - Q) = 1 - Q := by rw [sub_mul, one_mul, h1, sub_zero]
  rw [cutPenalty, smul_mul_assoc, add_mul, mul_assoc _ Q, h1, mul_zero, zero_add, smul_mul_assoc,
    h2, smul_smul, Complex.ofReal_mul]

theorem commute_cutPenalty (hQQ : Q * Q = Q) : Commute Q (cutPenalty lam y₀ Y Q) := by
  have h1 : Commute Q (Q * (Y * Y) * Q) := by
    rw [Commute, SemiconjBy, ← mul_assoc, ← mul_assoc, hQQ, mul_assoc _ Q Q, hQQ]
  exact (h1.add_right (((Commute.one_right Q).sub_right (Commute.refl Q)).smul_right _)).smul_right
    _

/-- The symmetries of `Y` and `Q` are symmetries of the penalty. -/
theorem Commute.cutPenalty {C : E →L[ℂ] E} (hY : Commute C Y) (hQ : Commute C Q) :
    Commute C (cutPenalty lam y₀ Y Q) :=
  (((hQ.mul_right (hY.mul_right hY)).mul_right hQ).add_right
    (((Commute.one_right C).sub_right hQ).smul_right _)).smul_right _

/-- The penalty lies in every algebra that contains `Y` and `Q`. -/
theorem cutPenalty_mem {𝒜 : Subalgebra ℂ (E →L[ℂ] E)} (hY : Y ∈ 𝒜) (hQ : Q ∈ 𝒜) :
    cutPenalty lam y₀ Y Q ∈ 𝒜 :=
  𝒜.smul_mem (𝒜.add_mem (𝒜.mul_mem (𝒜.mul_mem hQ (𝒜.mul_mem hY hY)) hQ)
    (𝒜.smul_mem (𝒜.sub_mem 𝒜.one_mem hQ) _)) _

variable [CompleteSpace E] (hY : IsSelfAdjoint Y) (hQ : IsSelfAdjoint Q)

include hY hQ

theorem isSelfAdjoint_cutPenalty : IsSelfAdjoint (cutPenalty lam y₀ Y Q) := by
  have h1 : IsSelfAdjoint (Q * (Y * Y) * Q) := by
    rw [IsSelfAdjoint, star_mul, star_mul, star_mul, hY.star_eq, hQ.star_eq,
      mul_assoc Q (Y * Y)]
  have h2 : ∀ r : ℝ, IsSelfAdjoint (r : ℂ) := Complex.conj_ofReal
  exact (h2 lam).smul (h1.add ((h2 _).smul ((IsSelfAdjoint.one _).sub hQ)))

variable (hQQ : Q * Q = Q)

include hQQ

/-- The mean of the penalty. -/
theorem inner_cutPenalty (x : E) :
    ⟪x, cutPenalty lam y₀ Y Q x⟫_ℂ = (lam * (‖Y (Q x)‖ ^ 2 + y₀ ^ 2 * ‖x - Q x‖ ^ 2) : ℝ) := by
  have hs : ∀ {A : E →L[ℂ] E}, IsSelfAdjoint A → ∀ a b, ⟪a, A b⟫_ℂ = ⟪A a, b⟫_ℂ := fun hA a b ↦
    ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hA) a b).symm
  have hQx : Q (Q x) = Q x := DFunLike.congr_fun hQQ x
  have h1 : ⟪x, x - Q x⟫_ℂ = ((‖x - Q x‖ ^ 2 : ℝ) : ℂ) := by
    have h2 : ⟪Q x, x - Q x⟫_ℂ = 0 := by rw [← hs hQ, map_sub, hQx, sub_self, inner_zero_right]
    have h3 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x - Q x)
    rw [inner_sub_left, h2, sub_zero] at h3
    rw [h3]
    push_cast
    rfl
  change ⟪x, (lam : ℂ) • (Q (Y (Y (Q x))) + ((y₀ ^ 2 : ℝ) : ℂ) • (x - Q x))⟫_ℂ = _
  rw [inner_smul_right, inner_add_right, inner_smul_right, h1, hs hQ, hs hY,
    inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- **The penalty is at least half of the one without a cutoff.** -/
theorem le_inner_cutPenalty (hlam : 0 ≤ lam) (hy : ‖Y‖ ≤ y₀) (x : E) :
    lam / 2 * ‖Y x‖ ^ 2 ≤ (⟪x, cutPenalty lam y₀ Y Q x⟫_ℂ).re := by
  rw [inner_cutPenalty hY hQ hQQ, Complex.ofReal_re]
  have h1 : ‖Y x‖ ≤ ‖Y (Q x)‖ + y₀ * ‖x - Q x‖ := by
    have h2 : Y x = Y (Q x) + Y (x - Q x) := by rw [← map_add, add_sub_cancel]
    rw [h2]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (Y.le_of_opNorm_le hy _))
  have h3 : ‖Y x‖ ^ 2 ≤ 2 * (‖Y (Q x)‖ ^ 2 + y₀ ^ 2 * ‖x - Q x‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    nlinarith [sq_nonneg (‖Y (Q x)‖ - y₀ * ‖x - Q x‖)]
  calc _ ≤ lam / 2 * (2 * (‖Y (Q x)‖ ^ 2 + y₀ ^ 2 * ‖x - Q x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

theorem inner_cutPenalty_nonneg (hlam : 0 ≤ lam) (hy : ‖Y‖ ≤ y₀) (x : E) :
    0 ≤ (⟪x, cutPenalty lam y₀ Y Q x⟫_ℂ).re :=
  le_trans (by positivity) (le_inner_cutPenalty hY hQ hQQ hlam hy x)

/-- **The penalty in a low state**: `⟨v, h v⟩ ≤ 2 λ ‖Y v‖² + 3 λ y₀² ‖(1 - Q) v‖²`. -/
theorem inner_cutPenalty_le (hlam : 0 ≤ lam) (hy : ‖Y‖ ≤ y₀) (x : E) :
    (⟪x, cutPenalty lam y₀ Y Q x⟫_ℂ).re ≤
      2 * lam * ‖Y x‖ ^ 2 + 3 * lam * y₀ ^ 2 * ‖x - Q x‖ ^ 2 := by
  rw [inner_cutPenalty hY hQ hQQ, Complex.ofReal_re]
  have h1 : ‖Y (Q x)‖ ≤ ‖Y x‖ + y₀ * ‖x - Q x‖ := by
    have h2 : Y (Q x) = Y x - Y (x - Q x) := by rw [← map_sub, sub_sub_cancel]
    rw [h2]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (Y.le_of_opNorm_le hy _))
  have h3 : ‖Y (Q x)‖ ^ 2 ≤ 2 * ‖Y x‖ ^ 2 + 2 * (y₀ ^ 2 * ‖x - Q x‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    nlinarith [sq_nonneg (‖Y x‖ - y₀ * ‖x - Q x‖)]
  calc _ ≤ lam * (2 * ‖Y x‖ ^ 2 + 2 * (y₀ ^ 2 * ‖x - Q x‖ ^ 2) + y₀ ^ 2 * ‖x - Q x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add h3 le_rfl) hlam
    _ = _ := by ring

/-- `‖h‖ ≤ λ y₀²`. -/
theorem norm_cutPenalty_le (hlam : 0 ≤ lam) (hy : ‖Y‖ ≤ y₀) :
    ‖cutPenalty lam y₀ Y Q‖ ≤ lam * y₀ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hs : ⟪Q x, x - Q x⟫_ℂ = 0 := by
    have h1 := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hQ) x (x - Q x)
    change ⟪Q x, x - Q x⟫_ℂ = ⟪x, Q (x - Q x)⟫_ℂ at h1
    rw [h1, map_sub, show Q (Q x) = Q x from DFunLike.congr_fun hQQ x, sub_self, inner_zero_right]
  have hs' : ⟪Q (Y (Y (Q x))), ((y₀ ^ 2 : ℝ) : ℂ) • (x - Q x)⟫_ℂ = 0 := by
    have h1 := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hQ) (Y (Y (Q x))) (x - Q x)
    change ⟪Q (Y (Y (Q x))), x - Q x⟫_ℂ = ⟪Y (Y (Q x)), Q (x - Q x)⟫_ℂ at h1
    rw [inner_smul_right, h1, map_sub, show Q (Q x) = Q x from DFunLike.congr_fun hQQ x, sub_self,
      inner_zero_right, mul_zero]
  have hy0 : 0 ≤ y₀ := (norm_nonneg Y).trans hy
  have hQ1 : ‖Q (Y (Y (Q x)))‖ ≤ y₀ ^ 2 * ‖Q x‖ := by
    have h1 : ∀ z, ‖Q z‖ ≤ ‖z‖ := fun z ↦ by
      have h2 := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hQ) z (Q z)
      change ⟪Q z, Q z⟫_ℂ = ⟪z, Q (Q z)⟫_ℂ at h2
      rw [show Q (Q z) = Q z from DFunLike.congr_fun hQQ z, inner_self_eq_norm_sq_to_K] at h2
      have h3 := norm_inner_le_norm (𝕜 := ℂ) z (Q z)
      rw [← h2, norm_pow, RCLike.norm_ofReal, abs_norm] at h3
      rcases (norm_nonneg (Q z)).eq_or_lt with h4 | h4
      · rw [← h4]
        exact norm_nonneg z
      · nlinarith
    refine (h1 _).trans ((Y.le_of_opNorm_le hy _).trans ?_)
    calc _ ≤ y₀ * (y₀ * ‖Q x‖) := mul_le_mul_of_nonneg_left (Y.le_of_opNorm_le hy _) hy0
      _ = _ := by ring
  have h1 : ‖Q (Y (Y (Q x))) + ((y₀ ^ 2 : ℝ) : ℂ) • (x - Q x)‖ ≤ y₀ ^ 2 * ‖x‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ hs'
    have h3 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ hs
    rw [add_sub_cancel] at h3
    rw [sq, h2, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, sq ‖x‖,
      h3]
    nlinarith [mul_self_le_mul_self (norm_nonneg _) hQ1]
  change ‖(lam : ℂ) • (Q (Y (Y (Q x))) + ((y₀ ^ 2 : ℝ) : ℂ) • (x - Q x))‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 hlam

end ManyBody

end

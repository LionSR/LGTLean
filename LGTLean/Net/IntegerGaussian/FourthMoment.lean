/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.CovarianceMinimum

/-!
# Fourth moments of two electric probes

For two linear measurements of a centred integer Gaussian, the
covariance of their squares is at least twice the square of their
covariance. In particular every projection has fourth moment at least
three times the square of its second moment.

We prove the estimate of Regev and Stephens-Davidowitz,
arXiv:1502.04796v3, lines 623–671. We vary the source of the second
measurement in the variance comparison for the first.

The interface for joint tilts is unsettled. Move this to QICLean
alongside `SecondVariation` once the joint and scalar moment
arguments have a common interface.
-/

open Matrix
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian

private theorem fourth_of_second {P Q R P' Q' R' : ℝ → ℝ} {a b d c : ℝ}
    (hP : ∀ t, HasDerivAt P (P' t) t) (hQ : ∀ t, HasDerivAt Q (Q' t) t)
    (hR : ∀ t, HasDerivAt R (R' t) t)
    (hP' : HasDerivAt P' a 0) (hQ' : HasDerivAt Q' b 0) (hR' : HasDerivAt R' d 0)
    (h : ∀ t, 0 ≤ R t * P t - Q t * Q t - c * (P t * P t))
    (h0 : R 0 = c * P 0) (h1 : Q 0 = 0) (h2 : P' 0 = 0) :
    c * P 0 * a + 2 * Q' 0 ^ 2 ≤ d * P 0 := by
  let f := fun t ↦ R t * P t - Q t * Q t - c * (P t * P t)
  let g := fun t ↦ R' t * P t + R t * P' t - (Q' t * Q t + Q t * Q' t) -
    c * (P' t * P t + P t * P' t)
  have he (t : ℝ) : HasDerivAt f (g t) t :=
    (((hR t).fun_mul (hP t)).fun_sub ((hQ t).fun_mul (hQ t))).fun_sub
      (((hP t).fun_mul (hP t)).const_mul c)
  have hm (t : ℝ) : f 0 ≤ f t := by
    have hz : f 0 = 0 := by unfold f; rw [h0, h1]; ring
    rw [hz]
    exact h t
  have hn := secondVariation_nonneg_of_min hm he
    ((((hR'.fun_mul (hP 0)).fun_add ((hR 0).fun_mul hP')).fun_sub
      ((hQ'.fun_mul (hQ 0)).fun_add ((hQ 0).fun_mul hQ'))).fun_sub
      (((hP'.fun_mul (hP 0)).fun_add ((hP 0).fun_mul hP')).const_mul c))
  rw [h0, h1, h2] at hn
  linarith

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (M : AddSubgroup (ι → ℤ))

/-- Vary the second source while retaining any power of the first probe. -/
private def mixedWeight (A : Matrix ι ι ℝ) (u : ι → ℝ) (p : ℕ) (k : M) : ℝ :=
  (embed k.val ⬝ᵥ u) ^ p * wt A k.val

private theorem mixed_tilt (hA : A.PosDef) (u y : ι → ℝ) (p : ℕ) (t : ℝ) (k : M) :
    mixedWeight M A u p k * Real.exp (t * (embed k.val ⬝ᵥ ((2 * π) • (A *ᵥ y)))) =
      Real.exp (π * (t ^ 2 * (y ⬝ᵥ A *ᵥ y))) *
        ((embed k.val ⬝ᵥ u) ^ p * offset A (t • y) k) := by
  rw [mixedWeight, mul_assoc]
  have h := tilt_eq_offset hA 0 y t k
  rw [offset_zero, zero_dotProduct, mul_zero, add_zero, zero_add] at h
  rw [h, mul_left_comm]

private theorem mixed_moments (hA : A.PosDef) (u v : ι → ℝ) (p : ℕ) :
    HasExponentialMoments (mixedWeight M A u p) (fun k : M ↦ embed k.val ⬝ᵥ v) := by
  obtain ⟨y, rfl⟩ := exists_gaussian_direction hA v
  intro t
  simp_rw [mixed_tilt M hA]
  exact (summable_pow_mul_offset M hA _ u p).mul_left _

private abbrev mixed (A : Matrix ι ι ℝ) (u v : ι → ℝ) (p q : ℕ) :=
  tiltedMoment (mixedWeight M A u p) (fun k : M ↦ embed k.val ⬝ᵥ v) q

private theorem mixed_zero (hA : A.PosDef) (u v : ι → ℝ) (p q : ℕ) :
    mixed M A u v p q 0 = subgroupMass M A 0 *
      offsetMean M A 0 (fun k ↦ (embed k ⬝ᵥ v) ^ q * (embed k ⬝ᵥ u) ^ p) := by
  rw [offsetMean, mul_div_cancel₀ _ (subgroupMass_pos M hA 0).ne']
  simp [mixed, tiltedMoment, mixedWeight, mul_assoc]

private theorem mixed_bound (hA : A.PosDef) (u v : ι → ℝ) (t : ℝ) :
    0 ≤ mixed M A u v 2 0 t * mixed M A u v 0 0 t -
      mixed M A u v 1 0 t * mixed M A u v 1 0 t -
      offsetMean M A 0 (fun k ↦ (embed k ⬝ᵥ u) ^ 2) *
        (mixed M A u v 0 0 t * mixed M A u v 0 0 t) := by
  obtain ⟨y, rfl⟩ := exists_gaussian_direction hA v
  let c := Real.exp (π * (t ^ 2 * (y ⬝ᵥ A *ᵥ y))) * subgroupMass M A (t • y)
  have he (p : ℕ) : mixed M A u ((2 * π) • (A *ᵥ y)) p 0 t =
      c * offsetMean M A (t • y) (fun k ↦ (embed k ⬝ᵥ u) ^ p) := by
    unfold c mixed tiltedMoment offsetMean
    rw [mul_assoc, mul_div_cancel₀ _ (subgroupMass_pos M hA _).ne']
    simp_rw [pow_zero, one_mul, mixed_tilt M hA, tsum_mul_left]
  have h0 : offsetMean M A (t • y) (fun _ ↦ 1) = 1 := by
    simp only [offsetMean, one_mul]
    exact div_self (subgroupMass_pos M hA _).ne'
  simp only [he, pow_zero, pow_one, h0, mul_one]
  have h := mul_nonneg (sq_nonneg c)
    (sub_nonneg.mpr (offsetMean_sq_le_variance M hA (t • y) u))
  exact h.trans_eq (by ring)

/-- The fourth moment of two projections, arXiv:1502.04796v3, lines 629–636.
Both directions are arbitrary. -/
theorem offsetMean_sq_mul_sq_ge (hA : A.PosDef) (u v : ι → ℝ) :
    offsetMean M A 0 (fun k ↦ (embed k ⬝ᵥ u) ^ 2) *
        offsetMean M A 0 (fun k ↦ (embed k ⬝ᵥ v) ^ 2) +
      2 * offsetMean M A 0 (fun k ↦ (embed k ⬝ᵥ v) * (embed k ⬝ᵥ u)) ^ 2 ≤
      offsetMean M A 0 (fun k ↦ (embed k ⬝ᵥ v) ^ 2 * (embed k ⬝ᵥ u) ^ 2) := by
  have hd (p q : ℕ) (t : ℝ) :
      HasDerivAt (mixed M A u v p q) (mixed M A u v p (q + 1) t) t :=
    (mixed_moments M hA u v p).derivative q t
  have hp := subgroupMass_pos M hA 0
  have h0 : mixed M A u v 0 0 0 = subgroupMass M A 0 := by
    simp [mixed, tiltedMoment, mixedWeight, subgroupMass]
  have h := fourth_of_second (hd 0 0) (hd 1 0) (hd 2 0)
    (hd 0 1 0) (hd 1 1 0) (hd 2 1 0) (mixed_bound M hA u v)
    (by rw [h0, mixed_zero M hA]; simp only [pow_zero, one_mul, mul_comm])
    (by simp only [mixed_zero M hA, pow_zero, pow_one, one_mul, offsetMean_zero_linear M hA,
        mul_zero])
    (by simp only [mixed_zero M hA, Nat.zero_add, pow_zero, pow_one, mul_one,
        offsetMean_zero_linear M hA, mul_zero])
  rw [h0] at h
  simp only [mixed_zero M hA, Nat.zero_add, Nat.one_add, pow_zero, pow_one, mul_one] at h
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  convert h using 1 <;> ring

/-- In particular, the fourth moment of a linear probe is at least three
times its squared second moment. See arXiv:1502.04796v3, lines 623–636. -/
theorem offsetMean_pow_four_ge (hA : A.PosDef) (u : ι → ℝ) :
    3 * offsetMean M A 0 (fun k ↦ (embed k ⬝ᵥ u) ^ 2) ^ 2 ≤
      offsetMean M A 0 (fun k ↦ (embed k ⬝ᵥ u) ^ 4) := by
  have h := offsetMean_sq_mul_sq_ge M hA u u
  simp only [← sq, ← pow_mul] at h
  norm_num at h
  linarith

end ManyBody.IntegerGaussian

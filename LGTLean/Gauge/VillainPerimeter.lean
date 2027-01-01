/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.VillainProjection

/-!
# An explicit finite-volume perimeter estimate

Let `r` bound the number of face incidences at a link and `s` the
number of link incidences around a face, counting multiplicity. For
the Villain action at inverse temperature `β` the Wilson expectation
is at most `exp(−L/(2βrs))`, where `L` is the number of links carrying
nonzero current. In four dimensions one may take `r = 6`, `s = 4`
for elementary squares on an ordinary cubical complex.

Compare the perimeter estimate of Garban and Sepúlveda,
arXiv:2107.04021v2, Corollary 7.2, lines 1726–1735. This elementary
finite-volume constant uses only the incidence bounds. The sharper
constant in terms of the Green function and the infinite-volume limit
are outside this estimate.
-/

open Matrix ManyBody.IntegerGaussian
open scoped Real

noncomputable section

namespace LGT.Villain

variable {E F : Type*} [Fintype E] [Fintype F] (D : Matrix E F ℤ)
    {r s : ℝ}

/-- The squared norm of the boundary of a real face field is
bounded by the product of the two incidence bounds times its
squared norm. -/
theorem boundary_sq_le (hr : 0 < r)
    (hrow : ∀ e, ∑ p, |(D e p : ℝ)| ≤ r) (hcol : ∀ p, ∑ e, |(D e p : ℝ)| ≤ s)
    (d : F → ℝ) :
    (realBoundary D *ᵥ d) ⬝ᵥ (realBoundary D *ᵥ d) ≤ r * s * (d ⬝ᵥ d) := by
  have he (e : E) : (realBoundary D *ᵥ d) e ^ 2 ≤
      r * ∑ p, |(D e p : ℝ)| * d p ^ 2 := by
    refine le_trans (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun p ↦ (D e p : ℝ) * d p) (f := fun p ↦ |(D e p : ℝ)|)
      (g := fun p ↦ |(D e p : ℝ)| * d p ^ 2) (fun _ _ ↦ abs_nonneg _)
      (fun _ _ ↦ by positivity) (fun p _ ↦ ?_)) ?_
    · rw [mul_pow, ← mul_assoc, ← sq, sq_abs]
    · exact mul_le_mul_of_nonneg_right (hrow e) (by positivity)
  calc
    _ = ∑ e, (realBoundary D *ᵥ d) e ^ 2 := by simp only [dotProduct, sq]
    _ ≤ ∑ e, r * ∑ p, |(D e p : ℝ)| * d p ^ 2 :=
      Finset.sum_le_sum fun e _ ↦ he e
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hr.le
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [← Finset.sum_mul, ← sq]
      exact mul_le_mul_of_nonneg_right (hcol p) (sq_nonneg _)

theorem card_support_le_sq (J : E → ℤ) :
    ((Finset.univ.filter fun e ↦ J e ≠ 0).card : ℝ) ≤ embed J ⬝ᵥ embed J := by
  rw [← Finset.sum_boole, dotProduct]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [← sq]
  split
  next h =>
    have he : 1 ≤ |embed J e| := by
      unfold embed
      exact_mod_cast Int.one_le_abs h
    simpa only [one_pow, sq_abs] using pow_le_pow_left₀ zero_le_one he 2
  next => exact sq_nonneg _

/-- An elementary finite-volume form of the perimeter bound in
arXiv:2107.04021v2, lines 1726–1735. Here the squared current
replaces the perimeter, so that a charge `n` contributes `n²`. -/
theorem wilson_le_sq [DecidableEq F] (hr : 0 < r) (hs : 0 < s)
    (hrow : ∀ e, ∑ p, |(D e p : ℝ)| ≤ r) (hcol : ∀ p, ∑ e, |(D e p : ℝ)| ≤ s)
    {β : ℝ} (hβ : 0 < β) (J : E → ℤ) :
    wilson D ((2 * π * β)⁻¹ • (1 : Matrix F F ℝ)) J ≤
      Real.exp (-(embed J ⬝ᵥ embed J) / (2 * β * r * s)) := by
  have ha : ((2 * π * β)⁻¹ • (1 : Matrix F F ℝ)).PosDef := PosDef.one.smul (by positivity)
  by_cases h : ∃ z, D *ᵥ z = J
  case neg => rw [wilson_eq_zero D ha h]; exact (Real.exp_pos _).le
  obtain ⟨z, rfl⟩ := h
  obtain ⟨d, hd⟩ := exists_isSpinWave_boundary D ha z
  have he := boundary_sq_le D hr hrow hcol d
  rw [hd.1] at he
  refine (hd.wilson_le ha).trans (Real.exp_le_exp.mpr ?_)
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  field_simp
  linarith

/-- The area of the chosen filling plays no role in this upper bound.
Compare arXiv:2107.04021v2, Corollary 7.2, lines 1726–1735. -/
theorem wilson_le_perimeter [DecidableEq F] (hr : 0 < r) (hs : 0 < s)
    (hrow : ∀ e, ∑ p, |(D e p : ℝ)| ≤ r) (hcol : ∀ p, ∑ e, |(D e p : ℝ)| ≤ s)
    {β : ℝ} (hβ : 0 < β) (J : E → ℤ) :
    wilson D ((2 * π * β)⁻¹ • (1 : Matrix F F ℝ)) J ≤ Real.exp
      (-((Finset.univ.filter fun e ↦ J e ≠ 0).card : ℝ) / (2 * β * r * s)) :=
  (wilson_le_sq D hr hs hrow hcol hβ J).trans (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg (card_support_le_sq J)) (by positivity)))

end LGT.Villain

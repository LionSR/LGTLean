/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CommutingPencil.Triangles
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Diagonal symmetrization from the quadratic commutator

For a real matrix with positive off-diagonal entries we compare the two
products around each triangle. Commutation gives a cancellation on every
edge. Testing with the logarithm of the ratio of the two edge weights
forces the two triangle products to agree.

This supplies a reduction for the strict total positivity problem in
`docs/conjectures/seventh_casimir.md` (arXiv:2407.19181v2, lines 883–885).
-/

open Matrix Finset

noncomputable section

namespace ManyBody.CommutingPencil

variable {ι : Type*} {T : Matrix ι ι ℝ} {x f z : ι → ℝ} {a b : ℝ}

private def imbalance (T : Matrix ι ι ℝ) (i j k : ι) : ℝ :=
  T i j * (T j k * T k i) - T j i * (T i k * T k j)

private def logRatio (T : Matrix ι ι ℝ) (i j : ι) : ℝ :=
  Real.log (T i j) - Real.log (T j i)

private theorem imbalance_pos (hp : ∀ i j, i ≠ j → 0 < T i j) (i j k : ι)
    (h : imbalance T i j k ≠ 0) :
    0 < imbalance T i j k * cycleSum (logRatio T) i j k := by
  have hij : i ≠ j := by rintro rfl; apply h; unfold imbalance; ring
  have hjk : j ≠ k := by rintro rfl; apply h; unfold imbalance; ring
  have hki : k ≠ i := by rintro rfl; apply h; unfold imbalance; ring
  have hp₁ := mul_pos (hp i j hij) (mul_pos (hp j k hjk) (hp k i hki))
  have hp₂ := mul_pos (hp j i hij.symm) (mul_pos (hp i k hki.symm) (hp k j hjk.symm))
  have he : cycleSum (logRatio T) i j k =
      Real.log (T i j * (T j k * T k i)) - Real.log (T j i * (T i k * T k j)) := by
    rw [Real.log_mul (hp i j hij).ne' (mul_pos (hp j k hjk) (hp k i hki)).ne',
      Real.log_mul (hp j i hij.symm).ne' (mul_pos (hp i k hki.symm) (hp k j hjk.symm)).ne',
      Real.log_mul (hp j k hjk).ne' (hp k i hki).ne',
      Real.log_mul (hp i k hki.symm).ne' (hp k j hjk.symm).ne']
    unfold cycleSum logRatio
    ring
  rw [he]
  unfold imbalance at h ⊢
  rcases lt_or_gt_of_ne (sub_ne_zero.mp h) with hlt | hgt
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (Real.log_lt_log hp₁ hlt))
  · exact mul_pos (sub_pos.mpr hgt) (sub_pos.mpr (Real.log_lt_log hp₂ hgt))

variable [Fintype ι]

private theorem imbalance_sum (hq : IsQuadratic T x f) (hx : Function.Injective x) (i j : ι) :
    ∑ k, imbalance T i j k = 0 := by
  by_cases h : i = j
  · simp [imbalance, h]
  apply mul_left_cancel₀ (sub_ne_zero.mpr (hx.ne h))
  simp only [imbalance, sum_sub_distrib, ← mul_sum, ← Matrix.mul_apply]
  linear_combination -T i j * hq j i - T j i * hq i j

/-- The product along any triangle equals the product in the reverse direction. -/
theorem IsQuadratic.triangle (hq : IsQuadratic T x f) (hx : Function.Injective x)
    (hp : ∀ i j, i ≠ j → 0 < T i j) (i j k : ι) :
    T i j * (T j k * T k i) = T j i * (T i k * T k j) := by
  have hc (i j k : ι) : imbalance T i j k = imbalance T j k i := by
    unfold imbalance
    ring
  have hn (i j k : ι) : 0 ≤ imbalance T i j k * cycleSum (logRatio T) i j k := by
    by_cases h : imbalance T i j k = 0
    · simp [h]
    exact (imbalance_pos hp i j k h).le
  apply sub_eq_zero.mp
  change imbalance T i j k = 0
  by_contra h
  exact (imbalance_pos hp i j k h).ne' (triangle_mul_eq_zero hc (imbalance_sum hq hx) hn i j k)

/-- Positive diagonal weights with respect to which the matrix is self-adjoint. -/
theorem IsQuadratic.balance (hq : IsQuadratic T x f) (hx : Function.Injective x)
    (hp : ∀ i j, i ≠ j → 0 < T i j) :
    ∃ π : ι → ℝ, (∀ i, 0 < π i) ∧ ∀ i j, π i * T i j = π j * T j i := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨fun _ => 1, fun _ => zero_lt_one, fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨o⟩ := h
    refine ⟨fun i => if i = o then 1 else T o i / T i o, ?_, ?_⟩
    · intro i
      dsimp only
      split_ifs with h
      · exact zero_lt_one
      exact div_pos (hp o i (Ne.symm h)) (hp i o h)
    intro i j
    dsimp only
    by_cases hi : i = o
    · subst i
      by_cases hj : j = o
      · rw [hj]
      simp only [ite_true, ite_eq_right hj, one_mul, div_mul_cancel₀ _ (hp j o hj).ne']
    by_cases hj : j = o
    · subst j
      simp only [ite_true, ite_eq_right hi, one_mul, div_mul_cancel₀ _ (hp i o hi).ne']
    rw [ite_eq_right hi, ite_eq_right hj]
    have hi' := (hp i o hi).ne'
    have hj' := (hp j o hj).ne'
    field_simp
    linear_combination hq.triangle hx hp o i j

/-- Conjugate a matrix by a diagonal matrix on the left and its inverse on the right. -/
def rescale (T : Matrix ι ι ℝ) (d : ι → ℝ) : Matrix ι ι ℝ :=
  .of fun i j => d i * T i j / d j

/-- Positive diagonal symmetrization. -/
theorem IsQuadratic.symmetrize (hq : IsQuadratic T x f) (hx : Function.Injective x)
    (hp : ∀ i j, i ≠ j → 0 < T i j) :
    ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ (rescale T d).IsSymm := by
  obtain ⟨π, hπ, hb⟩ := hq.balance hx hp
  refine ⟨fun i => √(π i), fun i => Real.sqrt_pos_of_pos (hπ i), Matrix.IsSymm.ext ?_⟩
  intro i j
  simp only [rescale, Matrix.of_apply]
  rw [div_eq_div_iff (Real.sqrt_pos_of_pos (hπ i)).ne' (Real.sqrt_pos_of_pos (hπ j)).ne',
    mul_right_comm, mul_right_comm _ (T i j), ← sq, ← sq, Real.sq_sqrt (hπ j).le,
    Real.sq_sqrt (hπ i).le, hb j i]

omit [Fintype ι] in
theorem rescale_pos (hp : ∀ i j, i ≠ j → 0 < T i j) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (i j : ι) (hij : i ≠ j) : 0 < rescale T d i j :=
  div_pos (mul_pos (hd i) (hp i j hij)) (hd j)

theorem IsQuadratic.conj_diagonal (hq : IsQuadratic T x f) {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    IsQuadratic (rescale T d) x f := by
  intro i j
  have he : (rescale T d * rescale T d) i j = d i * (T * T) i j * (d j)⁻¹ := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun k _ => ?_
    have hk := (hd k).ne'
    simp only [ManyBody.CommutingPencil.rescale, Matrix.of_apply, div_eq_mul_inv]
    field_simp
  rw [he]
  simp only [ManyBody.CommutingPencil.rescale, Matrix.of_apply, div_eq_mul_inv]
  linear_combination d i * (d j)⁻¹ * hq i j

theorem IsPositiveMode.conj_diagonal (hz : IsPositiveMode T x a b z) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) :
    IsPositiveMode (rescale T d) x a b (fun i => d i * z i) := by
  refine ⟨fun i => mul_pos (hd i) (hz.1 i), fun i => ?_⟩
  calc
    _ = d i * ∑ k, T i k * z k := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [rescale, Matrix.of_apply, ← mul_assoc, div_mul_cancel₀ _ (hd k).ne']
    _ = _ := by rw [hz.2 i, mul_left_comm]

end ManyBody.CommutingPencil

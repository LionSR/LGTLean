/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SimpleTopEigenvalue
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# Positive eigenvectors, and traces of powers

Let `M` be a symmetric real matrix on a finite set whose elements outside the diagonal are
nonnegative and connect all points.

* `LGT.PositiveEigenvector.exists_pos`: `M` has an eigenvector with positive values, by the theorem
  of Perron and Frobenius.
* `LGT.PositiveEigenvector.trace_pow_le`, `LGT.PositiveEigenvector.le_trace_pow`: if `S` has
  nonnegative elements and `Φ > 0`, then `S Φ ≤ ρ Φ` gives `tr S ^ m ≤ |X| ρ ^ m`; and for positive
  semidefinite `S`, `ρ Φ ≤ S Φ` gives `ρ ^ m ≤ |X| tr S ^ m`. So one positive function with
  `S Φ ≈ ρ Φ` gives the exponential rate of the traces.

The file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Matrix

namespace LGT.PositiveEigenvector

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **A positive eigenvector.** -/
theorem exists_pos [Nonempty X] {M : Matrix X X ℝ} (hM : M.IsHermitian)
    (hpos : ∀ x y, x ≠ y → 0 ≤ M x y)
    (hconn : ∀ Z : Set X, Z.Nonempty → (∀ x ∈ Z, ∀ y, x ≠ y → 0 < M x y → y ∈ Z) → Z = Set.univ) :
    ∃ (l : ℝ) (φ : X → ℝ), (∀ x, 0 < φ x) ∧ M *ᵥ φ = l • φ := by
  obtain ⟨i₀, h0⟩ := Finite.exists_max hM.eigenvalues
  set l := hM.eigenvalues i₀ with hl
  set v := hM.eigenfunction i₀ with hv
  set w : X → ℝ := fun x ↦ |v x| with hw
  have hw0 : ∀ x, 0 ≤ w x := fun x ↦ abs_nonneg _
  have hvM : ∀ x, ∑ y, M x y * v y = l * v x := fun x ↦ congrFun (hM.mulVec_eigenfunction i₀) x
  have h1 : ∀ x, l * w x ≤ (M *ᵥ w) x := fun x ↦ by
    have h2 : (l - M x x) * v x = ∑ y ∈ univ.erase x, M x y * v y := by
      have := add_sum_erase univ (fun y ↦ M x y * v y) (mem_univ x)
      rw [hvM] at this
      linarith
    have h3 : (l - M x x) * w x ≤ ∑ y ∈ univ.erase x, M x y * w y := by
      calc (l - M x x) * w x ≤ |(l - M x x) * v x| := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (le_abs_self _) (hw0 x)
        _ ≤ ∑ y ∈ univ.erase x, |M x y * v y| := by rw [h2]; exact abs_sum_le_sum_abs _ _
        _ = _ := sum_congr rfl fun y hy ↦ by
            rw [abs_mul, abs_of_nonneg (hpos x y (ne_of_mem_erase hy).symm)]
    have h4 := add_sum_erase univ (fun y ↦ M x y * w y) (mem_univ x)
    change _ ≤ ∑ y, M x y * w y
    linarith
  -- the energy of `w` is the largest
  have h5 : ∑ i, (l - hM.eigenvalues i) * hM.realCoefficient w i ^ 2 ≤ 0 := by
    have h6 : l * ∑ x, w x ^ 2 ≤ ∑ x, w x * (M *ᵥ w) x := by
      rw [mul_sum]
      exact sum_le_sum fun x _ ↦ by nlinarith [mul_le_mul_of_nonneg_left (h1 x) (hw0 x)]
    rw [hM.sum_sq, hM.sum_mul_mulVec, mul_sum] at h6
    simp only [sub_mul, sum_sub_distrib]
    linarith
  have h7 : ∀ i, hM.eigenvalues i * hM.realCoefficient w i = l * hM.realCoefficient w i := by
    have h8 : ∀ i ∈ univ, 0 ≤ (l - hM.eigenvalues i) * hM.realCoefficient w i ^ 2 := fun i _ ↦
      mul_nonneg (sub_nonneg.2 (h0 i)) (sq_nonneg _)
    intro i
    have h9 := (sum_eq_zero_iff_of_nonneg h8).1 (le_antisymm h5 (sum_nonneg h8)) i (mem_univ i)
    rcases mul_eq_zero.1 h9 with h | h
    · rw [sub_eq_zero.1 h]
    · rw [pow_eq_zero_iff two_ne_zero] at h
      rw [h, mul_zero, mul_zero]
  have h10 : M *ᵥ w = l • w := by
    have h2 : w = ∑ i, hM.realCoefficient w i • hM.eigenfunction i := funext fun U ↦ by
      rw [Finset.sum_apply]
      exact hM.eq_sum_realCoefficient w U
    conv_lhs => rw [h2]
    conv_rhs => rw [h2]
    rw [mulVec_sum, smul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mulVec_smul, hM.mulVec_eigenfunction, smul_smul, smul_smul, mul_comm, h7]
  refine ⟨l, w, fun x ↦ (hw0 x).lt_of_ne' fun hx ↦ ?_, h10⟩
  -- a zero spreads to all points
  have h11 : {x | w x = 0} = Set.univ := hconn _ ⟨x, hx⟩ fun x hx y hxy hM0 ↦ by
    have hx' : w x = 0 := hx
    have h2 : ∑ y, M x y * w y = 0 := (congrFun h10 x).trans (by simp [hx'])
    have h3 : ∀ y ∈ univ, 0 ≤ M x y * w y := fun y _ ↦ by
      by_cases h : x = y
      · rw [← h, hx', mul_zero]
      · exact mul_nonneg (hpos x y h) (hw0 y)
    exact (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg h3).1 h2 y (mem_univ y))).resolve_left hM0.ne'
  have h12 := hM.sum_eigenfunction_mul i₀ i₀
  rw [ite_eq_left rfl, sum_eq_zero fun x _ ↦ ?_] at h12
  · exact zero_ne_one h12
  · have h13 : w x = 0 := by
      have : x ∈ {x | w x = 0} := by rw [h11]; trivial
      exact this
    rw [← hv, abs_eq_zero.1 h13, mul_zero]

variable {S : Matrix X X ℝ} {Φ : X → ℝ} {ρ : ℝ}

theorem pow_nonneg_apply (hS : ∀ x y, 0 ≤ S x y) (m : ℕ) : ∀ x y, 0 ≤ (S ^ m) x y := by
  induction m with
  | zero => intro x y; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ m ih =>
    intro x y
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun z _ ↦ mul_nonneg (ih x z) (hS z y)

/-- The trace of a power from above. -/
theorem trace_pow_le (hS : ∀ x y, 0 ≤ S x y) (hΦ : ∀ x, 0 < Φ x) (hρ : 0 ≤ ρ)
    (h : ∀ x, (S *ᵥ Φ) x ≤ ρ * Φ x) (m : ℕ) : (S ^ m).trace ≤ Fintype.card X * ρ ^ m := by
  have h1 : ∀ m x, ((S ^ m) *ᵥ Φ) x ≤ ρ ^ m * Φ x := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      intro x
      rw [pow_succ' S, ← mulVec_mulVec]
      calc _ ≤ ∑ y, S x y * (ρ ^ m * Φ y) :=
            sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (ih y) (hS x y)
        _ = ρ ^ m * (S *ᵥ Φ) x := by
            simp only [mulVec, dotProduct, mul_sum]
            exact sum_congr rfl fun y _ ↦ by ring
        _ ≤ ρ ^ m * (ρ * Φ x) := mul_le_mul_of_nonneg_left (h x) (pow_nonneg hρ m)
        _ = _ := by ring
  have h2 : ∀ x ∈ univ, (S ^ m) x x ≤ ρ ^ m := fun x _ ↦ by
    refine le_of_mul_le_mul_right ((?_ : _ ≤ ((S ^ m) *ᵥ Φ) x).trans (h1 m x)) (hΦ x)
    exact single_le_sum (f := fun y ↦ (S ^ m) x y * Φ y)
      (fun y _ ↦ mul_nonneg (pow_nonneg_apply hS m x y) (hΦ y).le) (mem_univ x)
  refine (sum_le_sum h2).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

/-- The trace of a power from below. -/
theorem le_trace_pow [Nonempty X] (hS : ∀ x y, 0 ≤ S x y) (hSp : S.PosSemidef)
    (hΦ : ∀ x, 0 < Φ x) (hρ : 0 ≤ ρ) (h : ∀ x, ρ * Φ x ≤ (S *ᵥ Φ) x) (m : ℕ) :
    ρ ^ m ≤ Fintype.card X * (S ^ m).trace := by
  have h1 : ∀ m x, ρ ^ m * Φ x ≤ ((S ^ m) *ᵥ Φ) x := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      intro x
      rw [pow_succ' S, ← mulVec_mulVec]
      calc ρ ^ (m + 1) * Φ x = ρ ^ m * (ρ * Φ x) := by ring
        _ ≤ ρ ^ m * (S *ᵥ Φ) x := mul_le_mul_of_nonneg_left (h x) (pow_nonneg hρ m)
        _ = ∑ y, S x y * (ρ ^ m * Φ y) := by
            simp only [mulVec, dotProduct, mul_sum]
            exact sum_congr rfl fun y _ ↦ by ring
        _ ≤ _ := sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (ih y) (hS x y)
  have hp := hSp.pow m
  have hd : ∀ x, 0 ≤ (S ^ m) x x := fun x ↦ pow_nonneg_apply hS m x x
  have ht : ∀ x, (S ^ m) x x ≤ (S ^ m).trace := fun x ↦
    single_le_sum (f := fun y ↦ (S ^ m) y y) (fun y _ ↦ hd y) (mem_univ x)
  have ht0 : 0 ≤ (S ^ m).trace := sum_nonneg fun x _ ↦ hd x
  have h2 : ∀ x y, (S ^ m) x y ≤ (S ^ m).trace := fun x y ↦ by
    by_cases hxy : x = y
    · rw [← hxy]; exact ht x
    have h3 := hp.dotProduct_mulVec_nonneg (Pi.single x 1 - Pi.single y 1)
    have h4 : (S ^ m) y x = (S ^ m) x y := by
      have := hp.isHermitian.apply x y
      rwa [star_trivial] at this
    simp only [star_trivial, mulVec_sub, mulVec_single_one, sub_dotProduct, dotProduct_sub,
      single_one_dotProduct, col_apply, h4] at h3
    have h5 : (S ^ m) x x + (S ^ m) y y ≤ (S ^ m).trace := by
      rw [← sum_pair (f := fun z ↦ (S ^ m) z z) hxy]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ ↦ hd z
    linarith
  obtain ⟨x, hx⟩ := Finite.exists_max Φ
  refine le_of_mul_le_mul_right ((h1 m x).trans ?_) (hΦ x)
  calc _ ≤ ∑ _y : X, (S ^ m).trace * Φ x :=
        sum_le_sum fun y _ ↦ mul_le_mul (h2 x y) (hx y) (hΦ y).le ht0
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

end LGT.PositiveEigenvector

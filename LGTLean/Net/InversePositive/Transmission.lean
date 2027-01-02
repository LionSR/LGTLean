/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.CoupledEnergy

/-!
# The last values of a solution on an interval

Let `A`, `B` be real matrices of order `n + 1`, `w > 0` a vector and `T > 0`. Let `M` be the block
of the rescaled matrix `(A i j w j / w i)` without the last row and the first column. Suppose that
`2 (T² + M i i) + ∑ j ≠ i, |M i j + M j i| < 0` for every `i` (`NegativeEnergy M (T ^ 2)`), that the
same holds for `B`, and let `0 ≤ σ ≤ T²`. Let `x` and `y` vanish at `0` and after the site `k`, and
satisfy

  `A x + σ y = 0`,  `B y + σ x = 0`   at the sites `i < k`,

except at `i = k - 1`, where the right-hand sides are `T u a w i / w k` and `T u b w i / w k` with
`u ≥ 0`. Then

  `2 T (|x k| + |y k|) ≤ 5 u (|a| + |b|)`.

The bound is independent of `n` and `k`. For a solution on a longer interval, restricted to the
sites up to `k`, the right-hand side arises from the entries of the matrices at distance two.

## Main definitions

* `ManyBody.InversePositive.truncate`.

## Main results

* `ManyBody.InversePositive.transmission`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}

/-- The vector `x` with all values after the site `k` replaced by zero. -/
def truncate (k : Fin (n + 1)) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :=
  if i ≤ k then x i else 0

theorem truncate_at {k i : Fin (n + 1)} (h : i ≤ k) : truncate k x i = x i :=
  ite_eq_left h

theorem truncate_after {k i : Fin (n + 1)} (h : k < i) : truncate k x i = 0 :=
  ite_eq_right h.not_ge

private theorem residual_sum (hw : ∀ i, 0 < w i) (k : Fin (n + 1)) {a : ℝ}
    (hx : x 0 = 0) (ht : ∀ j, k < j → x j = 0)
    (he : ∀ i : Fin (n + 1), i < k →
      ((A *ᵥ x) i + σ * y i) * w k = if i.val + 1 = k.val then a * w i else 0) :
    (∑ i : Fin n, ((scaled A w *ᵥ (x / w)) i.castSucc + σ * (y / w) i.castSucc) *
      (x / w) i.succ) = a * x k / w k ^ 2 := by
  have h (i : Fin n) :
      ((scaled A w *ᵥ (x / w)) i.castSucc + σ * (y / w) i.castSucc) * (x / w) i.succ =
        if i.succ = k then a * x k / w k ^ 2 else 0 := by
    rw [scaled_action _ hw, Pi.div_apply, Pi.div_apply, Pi.div_apply, ← mul_div_assoc σ,
      ← add_div]
    by_cases hi : i.succ ≤ k
    · have h' : i.castSucc < k := Fin.castSucc_lt_succ.trans_le hi
      have hk := he i.castSucc h'
      have h₁ := hw i.castSucc
      have h₂ := hw k
      by_cases hl : i.succ = k
      · rw [ite_eq_left (show i.castSucc.val + 1 = k.val by rw [← hl]; rfl)] at hk
        rw [ite_eq_left hl, hl]
        field_simp
        linear_combination x k * hk
      · rw [ite_eq_right (show i.castSucc.val + 1 ≠ k.val from fun e ↦ hl (Fin.ext e))] at hk
        rw [ite_eq_right hl, (mul_eq_zero.mp hk).resolve_right h₂.ne', zero_div, zero_mul]
    · rw [ite_eq_right (show i.succ ≠ k from ne_of_not_le hi), ht _ (lt_of_not_ge hi),
        zero_div, mul_zero]
  simp_rw [h]
  cases k using Fin.cases with
  | zero => simp [hx]
  | succ i => simp

/-- The bound `2 T (|x k| + |y k|) ≤ 5 u (|a| + |b|)` for vectors `x`, `y` that vanish at `0` and
after `k` and solve two coupled equations at the sites before `k`, with right-hand sides
`T u a w i / w k` and `T u b w i / w k` at the site `i = k - 1` and zero elsewhere. The case
`σ = T²` is included. -/
theorem transmission {T u a b : ℝ} (hw : ∀ i, 0 < w i) (hT : 0 < T)
    (hA : NegativeEnergy (shifted (scaled A w)) (T ^ 2))
    (hB : NegativeEnergy (shifted (scaled B w)) (T ^ 2))
    (hs : 0 ≤ σ) (hr : σ ≤ T ^ 2) (hu : 0 ≤ u)
    (k : Fin (n + 1)) (hx : x 0 = 0) (hy : y 0 = 0)
    (ht : ∀ j, k < j → x j = 0) (ht' : ∀ j, k < j → y j = 0)
    (he : ∀ i : Fin (n + 1), i < k →
      ((A *ᵥ x) i + σ * y i) * w k =
        if i.val + 1 = k.val then T * u * a * w i else 0)
    (he' : ∀ i : Fin (n + 1), i < k →
      ((B *ᵥ y) i + σ * x i) * w k =
        if i.val + 1 = k.val then T * u * b * w i else 0) :
    2 * T * (|x k| + |y k|) ≤ 5 * u * (|a| + |b|) := by
  have hm := coupled_energy (x := x / w) (y := y / w) hA hB hs hr k (by simp [hx])
    (by simp [hy]) (fun j hj ↦ by simp [ht _ hj]) (fun j hj ↦ by simp [ht' _ hj])
  rw [residual_sum hw k hx ht he, residual_sum hw k hy ht' he', Pi.div_apply, Pi.div_apply] at hm
  apply sum_abs_of_sq hu
  have hk := hw k
  field_simp at hm
  rw [mul_zero] at hm
  linarith only [nonpos_of_mul_nonpos_right hm hT]

end ManyBody.InversePositive

end

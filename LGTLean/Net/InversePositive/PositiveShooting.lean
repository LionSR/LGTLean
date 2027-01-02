/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.Contact
import LGTLean.Net.InversePositive.Shooting

/-!
# Positive solutions of two coupled equations from inequalities on the entries

Let `A`, `B` be five-diagonal Z-matrices with positive column sums and entries above the diagonal
given by `v`, `p` and `v`, `q` (`RightBand`: `A i (i+1) = -v (i+1) p (i+1)`,
`A i (i+2) = -v (i+2) v (i+1)`, and the same for `B` with `q`), and consider the system

  `A x + σ y = 0`,  `B y + σ x = 0`   at the sites `i < k`,
  `x 0 = a`,  `y 0 = b`,  `x i = y i = 0` for `i > k`.

Let `T > 0`, and let `w > 0` be a vector such that the blocks `M` of the rescaled matrices
`(A i j w j / w i)`, `(B i j w j / w i)` without the last row and the first column satisfy
`2 (T² + M i i) + ∑ j ≠ i, |M i j + M j i| < 0` for every `i` (`NegativeEnergy M (T ^ 2)`), so that
the system is uniquely solvable for `0 ≤ σ ≤ T²`. If the coefficients exclude a first zero of `x`
and of `y`, the system has a nonnegative solution for `a, b > 0` (`positive_shoot`). The exclusion
consists of two conditions, each required also with `A`, `p`, `a` and `B`, `q`, `b` exchanged:

* `StartBound`: for the first site, `a ≤ b` or `σ² ≤ p 2 * q 1 * A 0 0`;
* `Excludes`: `B 0 0 + σ < p 2 * q 1`, and for every four consecutive sites up to `k` the linear
  inequalities `Contact` of a first zero have no solution for couplings up to `σ`.

## Main definitions

* `ManyBody.InversePositive.Excludes`, `ManyBody.InversePositive.StartBound`.

## Main results

* `ManyBody.InversePositive.positive_shoot`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}
variable {k : Fin (n + 1)}
variable {v p q : Fin (n + 1) → ℝ} {o i j l : Fin (n + 1)}

/-- Conditions on the coefficients which, together with `StartBound`, exclude a first zero of the
solution of the first equation at the sites `1, …, k - 1`, for all couplings up to `σ`. -/
structure Excludes (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (v p q : Fin (n + 1) → ℝ) (k : Fin (n + 1)) (σ : ℝ) : Prop where
  /-- The condition for the site `1`, used together with `StartBound`. -/
  start : ∀ j l : Fin (n + 1), 1 = j.val → j.val + 1 = l.val → B 0 0 + σ < p l * q j
  /-- For four consecutive sites `o, i, j, l ≤ k`, the inequalities of a first zero at `j` have no
  solution for `r ≤ σ²`. -/
  inner : ∀ o i j l : Fin (n + 1), o.val + 1 = i.val → i.val + 1 = j.val →
    j.val + 1 = l.val → l ≤ k → ∀ t ≤ σ ^ 2, ∀ a b c d e,
      ¬Contact (p l) (q j) (p i) (q i + v o) (A i i) (B i i) (A o o) (v i) (v o)
        (B o o - backwardMass B o) t a b c d e

/-- The condition on the boundary values `a` of the first and `b` of the second solution: `a ≤ b`,
or `σ² ≤ p 2 * q 1 * A 0 0`. -/
def StartBound (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (p q : Fin (n + 1) → ℝ) (σ a b : ℝ) : Prop :=
  a ≤ b ∨ ∀ j l : Fin (n + 1), 1 = j.val → j.val + 1 = l.val →
    σ ^ 2 ≤ p l * q j * A 0 0

private theorem start_positive {t a b : ℝ}
    (ha : RightBand A v p) (hb : RightBand B v q)
    (hAB : Excludes A B v p q k σ) (ht : 0 < t) (ht' : t ≤ σ)
    (h₁ : 0 < a) (h₂ : 0 < b) (hs : StartBound A p q σ a b)
    (hj : 1 = j.val) (hl : j.val + 1 = l.val) :
    t * (B 0 0 * b + t * a) < p l * q j * (A 0 0 * a + t * b) := by
  have hc := hAB.start j l hj hl
  have hp : 0 < j := Fin.pos_of_ne_zero (by intro hh; rw [hh, Fin.val_zero] at hj; omega)
  have hq := mul_pos (ha.rate l (hp.trans (by omega))) (hb.rate j hp)
  have hd := ha.remainder 0
  rw [backwardMass, show Iio (0 : Fin (n + 1)) = ∅ from Iio_bot, sum_empty, neg_zero,
    sub_zero] at hd
  rcases hs with h | h
  · linarith only [mul_lt_mul_of_pos_right hc (mul_pos ht h₂),
      mul_pos hq (mul_pos hd h₁), mul_le_mul_of_nonneg_left
        (mul_le_mul ht' h h₁.le (ht.le.trans ht')) ht.le]
  · have hg := (pow_le_pow_left₀ ht.le ht' 2).trans (h j l hj hl)
    linarith only [mul_le_mul_of_nonneg_right hg h₁.le,
      mul_lt_mul_of_pos_right hc (mul_pos ht h₂), mul_pos (ht.trans_le ht') (mul_pos ht h₂)]

private theorem next_positive {a b : ℝ} (ha : RightBand A v p) (hb : RightBand B v q)
    (hAB : Excludes A B v p q k σ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ σ)
    (h₁ : 0 < a) (h₂ : 0 < b) (hs : StartBound A p q σ a b)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : Section A k t a x y) (h' : Section B k t b y x)
    (hj : j ≤ k) (hm : ∀ r, r < j → 0 < x r ∧ 0 < y r) : 0 < x j := by
  by_cases hz : j = 0
  · rw [hz, h.initial]
    exact h₁
  rcases hj.eq_or_lt with he | he
  · rw [he]
    exact h.positive_end ha.toColumnZ h₁ ht.le hy
  have hj' : 0 < j.val := Fin.pos_of_ne_zero hz
  let i : Fin (n + 1) := ⟨j.val - 1, by omega⟩
  let l : Fin (n + 1) := ⟨j.val + 1, by omega⟩
  have hx₀ := h₁
  have hy₀ := h₂
  have h₁ : i.val + 1 = j.val := Nat.sub_add_cancel hj'
  have h₂ : j.val + 1 = l.val := rfl
  refine lt_of_le_of_ne (hx j) fun e ↦ ?_
  by_cases hi : i = 0
  · have hl := ha.first_contact hb hx hy h h' h₁ h₂ he e.symm ht hi
    rw [hi, Fin.val_zero, zero_add] at h₁
    rw [hi] at hl
    exact (start_positive ha hb hAB ht ht' hx₀ hy₀ hs h₁ h₂).not_ge hl
  let o : Fin (n + 1) := ⟨i.val - 1, by omega⟩
  have h₀ : o.val + 1 = i.val := Nat.sub_add_cancel (Fin.pos_of_ne_zero hi)
  exact hAB.inner o i j l h₀ h₁ h₂ (by omega) _
    (pow_le_pow_left₀ ht.le ht' 2) _ _ _ _ _ (ha.contact hb hx hy h h' h₀ h₁ h₂ he e.symm ht hm)

/-- Suppose that the shifted blocks of the rescaled matrices satisfy `NegativeEnergy` with the
constant `T²`. If `Excludes` and `StartBound` hold for both orders of the equations, the system on
the sites up to `k` with boundary values `a, b > 0` and coupling `0 ≤ σ ≤ T²` has a nonnegative
solution. -/
theorem positive_shoot {T a b : ℝ} (hw : ∀ i, 0 < w i) (hT : 0 < T)
    (hA : NegativeEnergy (shifted (scaled A w)) (T ^ 2))
    (hB : NegativeEnergy (shifted (scaled B w)) (T ^ 2))
    (ha : RightBand A v p) (hb : RightBand B v q)
    (hs : 0 ≤ σ) (hr : σ ≤ T ^ 2)
    (hAB : Excludes A B v p q k σ) (hBA : Excludes B A v q p k σ)
    (h₁ : 0 < a) (h₂ : 0 < b) (h₃ : StartBound A p q σ a b) (h₄ : StartBound B q p σ b a) :
    ∃ x y, Section A k σ a x y ∧ Section B k σ b y x ∧ 0 ≤ x ∧ 0 ≤ y := by
  have h (t : ℝ) (ht : 0 < t) (ht' : t ≤ σ) (x y)
      (h : Section A k t a x y) (h' : Section B k t b y x)
      (hx : 0 ≤ x) (hy : 0 ≤ y) : ∀ i ≤ k, 0 < x i ∧ 0 < y i := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro hi
      have hp (r) (hr : r < i) := ih r hr (hr.le.trans hi)
      exact ⟨next_positive ha hb hAB ht ht' h₁ h₂ h₃ hx hy h h' hi hp,
        next_positive hb ha hBA ht ht' h₂ h₁ h₄ hy hx h' h hi (fun r hr ↦ (hp r hr).symm)⟩
  obtain ⟨x, y, hx, hy, hp⟩ := shoot hw hT hA hB ha.toColumnZ hb.toColumnZ hs hr h₁ h₂ h
  refine ⟨x, y, hx, hy, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact (le_or_gt i k).elim (fun hi ↦ (hp i hi).1.le) fun hi ↦ (hx.after _ hi).ge
  · exact (le_or_gt i k).elim (fun hi ↦ (hp i hi).2.le) fun hi ↦ (hy.after _ hi).ge

end ManyBody.InversePositive

end

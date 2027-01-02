/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.RightBand

/-!
# The inequalities at a first zero, from the matrix entries

Let `A` and `B` be five-diagonal Z-matrices with positive column sums and entries above the diagonal
`-v (i+1) p (i+1)`, `-v (i+1) q (i+1)` at distance one and the common entries `-v (i+2) v (i+1)` at
distance two (`RightBand A v p`, `RightBand B v q`). Here `v 0 = 0`, and `v i`, `p i`, `q i` are
positive for `i > 0`. Let `x, y ≥ 0` vanish after the site `k` and solve

  `A x + σ y = 0`,  `B y + σ x = 0`   at the sites before `k`,  `σ > 0`

(`Section`, which also records the values `x 0 = a`, `y 0 = b`). If `x` has a zero at `j` with
`2 ≤ j < k`, while `x` and `y` are positive before `j`, the five linear inequalities of the
structure `Contact` hold for the values of `x` and `y` at `j - 2`, `j - 1`, `j`, with coefficients
read off from the matrices at the sites `j - 2, …, j + 1` and with `r = σ²` (`RightBand.contact`).
Bounds on the coefficients can then exclude such a zero. At the last site `k` a zero of `x` is
excluded by the column sums, if `x 0 > 0` (`Section.positive_end`).
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}
variable {k : Fin (n + 1)}
variable {a b : ℝ} {v p q : Fin (n + 1) → ℝ} {o i j l : Fin (n + 1)}

private theorem two_le_prefix (hx : 0 ≤ x) (h : o < i) :
    x i + x o ≤ ∑ j ∈ Iic i, x j := by
  have he : ({i, o} : Finset _) ⊆ Iic i := by
    simp only [insert_subset_iff, mem_Iic, le_refl, singleton_subset_iff, true_and]
    exact h.le
  have hm := sum_le_sum_of_subset_of_nonneg he (f := x) fun j _ _ ↦ hx j
  rwa [sum_insert (by simpa using h.ne'), sum_singleton] at hm

/-- Let `o, i, j, l` be consecutive sites with `j < k`, and let `x, y ≥ 0` solve the coupled
equations at the sites before `k`, with `σ > 0`. If `x j = 0` and `x`, `y` are positive before `j`,
the inequalities `Contact` hold for the coefficients of `A` and `B` near `j` and `r = σ²`. -/
theorem RightBand.contact (ha : RightBand A v p) (hb : RightBand B v q)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : Section A k σ a x y) (h' : Section B k σ b y x)
    (h₀ : o.val + 1 = i.val) (h₁ : i.val + 1 = j.val) (h₂ : j.val + 1 = l.val)
    (hj : j < k) (hz : x j = 0) (hσ : 0 < σ) (hm : ∀ r, r < j → 0 < x r ∧ 0 < y r) :
    Contact (p l) (q j) (p i) (q i + v o) (A i i) (B i i) (A o o) (v i) (v o)
      (B o o - backwardMass B o) (σ ^ 2) (v i * x i) (v i * (σ * y i))
      (v i * v j * (σ * y j)) (σ * y o) (x o) := by
  have ho : o < i := by omega
  have hi : i < j := by omega
  have hpi := (Fin.zero_le _).trans_lt ho
  have hv := ha.pos i hpi
  have hp := ha.rate l (hpi.trans (by omega))
  have hs := h.prefix ha.toColumnZ h₀ h₁ (by omega) hx
  have ht := h'.prefix hb.toColumnZ h₀ h₁ (by omega) hy
  rw [ha.mass h₀, hz, mul_zero, sub_zero] at hs
  rw [hb.mass h₀, hb.two o i j h₀ h₁] at ht
  refine ⟨sq_pos_of_pos hσ, mul_pos hv (hm i hi).1, mul_pos hv (mul_pos hσ (hm i hi).2),
    mul_pos hσ (hm o (ho.trans hi)).2, hx o, ?_, ?_, ?_, ?_, ?_⟩
  · have hl := ha.at_zero h h₁ h₂ hj hx hz
    rw [ha.mass h₀] at hl
    linarith only [mul_le_mul_of_nonneg_left hl hv.le, mul_le_mul_of_nonneg_left
      (two_le_prefix hy ho) (mul_pos (mul_pos hv hp) hσ).le]
  · linarith only [mul_le_mul_of_nonneg_left (hb.first_row h' (hi.trans hj) h₁ hy)
      (mul_pos hv hσ).le]
  · linarith only [ha.first_row h (ho.trans (hi.trans hj)) h₀ hx]
  · have hle := single_le_sum (f := y) (fun s _ ↦ hy s) (mem_Iic.mpr (le_refl o))
    linarith only [hs, mul_nonneg (ha.remainder o).le (hx o),
      mul_le_mul_of_nonneg_left hle hσ.le]
  · have hle := single_le_sum (f := x) (fun s _ ↦ hx s) (mem_Iic.mpr (le_refl o))
    linarith only [mul_le_mul_of_nonneg_left ht hσ.le,
      mul_le_mul_of_nonneg_left hle (sq_nonneg σ)]

/-- Let `A` be a five-diagonal Z-matrix with positive column sums. If `x` solves `A x + σ y = 0` at
the sites before `k`, with `x 0 = a > 0`, `σ ≥ 0` and `y ≥ 0`, and vanishes after `k`, then
`x k > 0`. -/
theorem Section.positive_end (h : Section A k σ a x y) (ha : ColumnZ A) (hp : 0 < a)
    (hs : 0 ≤ σ) (hy : 0 ≤ y) : 0 < x k := by
  obtain ⟨i, hi, hp⟩ := ha.positive_somewhere (x := x) ⟨0, h.initial ▸ hp⟩
  rcases lt_trichotomy i k with hl | rfl | hr
  · exact False.elim ((add_pos_of_pos_of_nonneg hp (mul_nonneg hs (hy i))).ne'
      (h.equation _ hl))
  · exact hi
  · exact False.elim (hi.ne' (h.after _ hr))

end ManyBody.InversePositive

end

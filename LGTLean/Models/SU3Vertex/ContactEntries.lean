/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.TailCut
import LGTLean.Models.SU3Vertex.WindowMargins

/-!
# The entries of the two factors near a site as polynomials in the link numbers

Let `Q : LoopChain` and the number `t` of unpaired determinants describe a sector of a trivalent
`SU(3)` vertex with `n + 2` naive kets. The nonzero eigenvalues of the seventh Casimir operator
`C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`) on it are those of `A B`, divided by
`Q.totalScale n t > 0`. Here `A = Q.mat false n t` and `B = Q.mat true n t` are real five-diagonal
matrices of order `n + 1` with nonpositive off-diagonal entries.

In column `j` let `X = Q.x + j` and `Y = Q.y + n - j` be the triples of link powers
(`Q.leftCounts n j`, `Q.rightCounts n j`), and `v_j = X₀ X₁ X₂` (`Q.volumeAt n j`). Above the
diagonal `A_{j-1,j} = -v_j p_j` and `A_{j-2,j} = -v_j v_{j-1}` with
`p_j = Q.rateAt false n t j > 0`, and `B` has the same form with `q_j = Q.rateAt true n t j`. Let
`T = Q.stepScale n t`. Every eigenvalue `σ² > 0` of `A B`, `σ > 0`, satisfies `σ ≤ T²`.

To prove that the eigenvalues of `A B` are simple one solves the first rows of `A u + σ z = 0`,
`B z + σ u = 0` from positive values at site `0`, with a coupling that grows from `0` to `σ`. A
*contact* at `i` (`ManyBody.InversePositive.Contact`) is a first zero of one of the two
components, at the site `i + 1`. It implies inequalities between the entries of `A` and `B` near
`i`.

For a first zero in the component of the factor `s` (`false` for `A`; for `true` exchange `A` and
`B`) they involve `P = p_{i+2}`, `Q' = q_{i+1}`, `K = p_i`, `R = q_i + v_{i-1}`, `d = A_{ii}`,
`D = B_{ii}`, `E = A_{i-1,i-1}` and `β = B_{i-1,i-1} - ∑ j < i - 1, |B_{j,i-1}|`. These are
polynomials in `X`, `Y` at column `i` and in `t`, called `front`, `opposite`, `edgeValue`,
`siteValue`, `prior`, `remainder` (`ContactCoefficients.lean`).

This file proves that these polynomials, evaluated at the triples `X, Y` of column `i`, are the
matrix entries at the neighbouring columns `i - 1, i + 1, i + 2`. It uses that `X` increases and
`Y` decreases by `1` from one column to the next. For `β` the formula is valid also at
`i - 1 = 0`, where the sum over `j` is empty, since `v_0 = 0`.

It also proves the inequality at the left end, `B_{00} + σ < p_2 q_1` for `σ ≤ T²`, which excludes
a first zero at site `1`.

The hypothesis `PerronFor (Fin (n + 1))` is the Perron–Frobenius theorem for nonnegative matrices
of this order, proved as `perronFor`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.front_at`, `LGT.SU3Vertex.LoopChart.LoopChain.opposite_at`,
  `LGT.SU3Vertex.LoopChart.LoopChain.prior_at`, `LGT.SU3Vertex.LoopChart.LoopChain.residual_at` —
  the formulas for `P`, `Q'`, `E`, `β`.
* `LGT.SU3Vertex.LoopChart.LoopChain.first_window` — the inequality at the left end.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open Shooting

variable {o i j l : Fin (n + 1)}

/-- Passing to the next column lowers the decreasing link numbers by one. -/
theorem right_sub (h : i.val + 1 = j.val) :
    Q.rightCounts n i - 1 = Q.rightCounts n j := by
  rw [Q.right_step n h, add_sub_cancel_right]

/-- Passing to the previous column lowers the increasing link numbers by one. -/
theorem left_sub (h : i.val + 1 = j.val) :
    Q.leftCounts n j - 1 = Q.leftCounts n i := by
  rw [Q.left_step n h, add_sub_cancel_right]

/-- The sum of the absolute entries above the diagonal in column `i` is `v_i (p_i + v_{i-1})`. At
`i = 0` both sides vanish. -/
theorem mass_at (pf : PerronFor (Fin (n + 1))) (i : Fin (n + 1)) :
    backwardMass (Q.mat s n t) i =
      Q.volumeAt n i * (Q.rateAt s n t i + volume (Q.leftCounts n i - 1)) := by
  have ha := Q.first_band s n t pf
  by_cases hi : i = 0
  · rw [hi, ha.zero, zero_mul, backwardMass]
    simp [show Finset.Iio (0 : Fin (n + 1)) = ∅ from Finset.Iio_bot]
  · let o : Fin (n + 1) := ⟨i.val - 1, by omega⟩
    have hh : o.val + 1 = i.val := Nat.sub_add_cancel (Fin.pos_of_ne_zero hi)
    rw [ha.mass hh, Q.left_sub n hh]
    rfl

/-- The diagonal entry at `i - 1` as the polynomial `prior` in the link numbers at column `i`. -/
theorem prior_at (h : o.val + 1 = i.val) :
    Q.mat s n t o o = prior s (Q.leftCounts n i) (Q.rightCounts n i) (t : ℝ) := by
  rw [site_at, prior, Q.left_sub n h, Q.right_step n h]

/-- The diagonal entry of the other factor at `i - 1`, minus the absolute entries above it, as the
polynomial `remainder` in the link numbers at column `i`. -/
theorem residual_at (pf : PerronFor (Fin (n + 1))) (h : o.val + 1 = i.val) :
    Q.mat (!s) n t o o - backwardMass (Q.mat (!s) n t) o =
      Shooting.remainder s (Q.leftCounts n i) (Q.rightCounts n i) (t : ℝ) := by
  rw [Shooting.remainder, Q.prior_at _ n t h, Q.mass_at _ n t pf,
    volumeAt, rateAt, Q.left_sub n h, Q.right_step n h]

/-- The coefficient `p_{i+2}` as the polynomial `front` in the link numbers at column `i`. -/
theorem front_at (h : i.val + 1 = j.val) (h' : j.val + 1 = l.val) :
    Q.rateAt s n t l = front s (Q.leftCounts n i) (Q.rightCounts n i) (t : ℝ) := by
  rw [rateAt, front, Q.right_sub n h, Q.right_sub n h', Q.left_step n h', Q.left_step n h]

/-- The coefficient `q_{i+1}` of the other factor as the polynomial `opposite` in the link numbers
at column `i`. -/
theorem opposite_at (h : i.val + 1 = j.val) :
    Q.rateAt (!s) n t j = opposite s (Q.leftCounts n i) (Q.rightCounts n i) (t : ℝ) := by
  rw [rateAt, opposite, Q.right_sub n h, Q.left_step n h]

/-- For `σ ≤ T²` and `n ≥ 2` one has `B_{00} + σ < p_2 q_1`, and the same with the two factors
exchanged (`s = true`). -/
theorem first_window {σ : ℝ} (hr : σ ≤ Q.stepScale n t ^ 2)
    (h : 1 = j.val) (h' : j.val + 1 = l.val) :
    Q.mat (!s) n t 0 0 + σ < Q.rateAt s n t l * Q.rateAt (!s) n t j := by
  let i : Fin (n + 1) := 0
  have hi : i.val + 1 = j.val := h
  apply lt_of_le_of_lt (add_le_add (le_refl _) hr)
  have hm := Shooting.initial_pos s (x := Q.leftCounts n i) (y := Q.rightCounts n l)
    (counts_nonneg _) (counts_nonneg _) (Nat.cast_nonneg t)
  change Q.mat (!s) n t i i + _ < _
  rw [Q.site_at, Q.scale_at n t i, rateAt, rateAt, Q.left_step n h', Q.left_step n hi,
    Q.right_step n hi, Q.right_step n h']
  exact hm

end LGT.SU3Vertex.LoopChart.LoopChain

end

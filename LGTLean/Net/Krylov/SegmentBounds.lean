/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.RatioSegment
import LGTLean.Net.LogConcavity.RelativeRatios

/-!
# Local computation of ratios with exponentially small error

Let `D : RatioData n` consist of sequences `X, Y, p, q`, positive except for `X 0 = Y (n+1) = 0`,
with `16 X (i+1) q i ≤ p (i+1) p i` and `16 Y (i+1) p (i+1) ≤ q i q (i+1)`, and consider the system

  `Y i Y (i-1) z (i-1) + Y i p i z i = X (i+1) q i z (i+1) + X (i+1) X (i+2) z (i+2)`,  `0 ≤ i ≤ n`.

Let `z` be a positive solution (`D.Fits z`). Restrict the system to the rows `l, …, l + m` and let
`D.part l m` be the kernel vector of the restricted system, indexed by the sites of the full one. If
row `i` is at distance at least `k` from each end of the interval that is not an end of the full
system (`Inside n l m k i`), then the ratios of consecutive coordinates satisfy

  `exp (-ε) ≤ (part (i+1) / part i) / (z (i+1) / z i) ≤ exp ε`,  `ε = 7^(-k-1)`.

This is `Edge (precision k) z (D.part l m) i`, and the constants do not depend on `n`. The proof
combines the exponential decay of the influence of distant coefficients on the normalized ratios
with the bound `16/15` on these ratios and their reciprocals.

## Main definitions

* `ManyBody.FourTerm.RatioData.precision`: the bound `7^(-k-1)`.
* `ManyBody.FourTerm.RatioData.part`: the kernel vector of an interval of rows.

## Main results

* `ManyBody.FourTerm.RatioData.Fits.edge`: the estimate above.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace RatioData

open ManyBody.LogConcavity

/-- The bound `7^(-k-1)` on the error of the logarithm of a ratio, for an interval with margin
`k`. -/
def precision (k : ℕ) : ℝ := (1 / 7 : ℝ) ^ (k + 1)

theorem precision_pos (k : ℕ) : 0 < precision k := by unfold precision; positivity

private theorem multiplicative {a b : ℝ} {k : ℕ}
    (hp : 0 < b) (hb : b⁻¹ ≤ 16 / 15) (h : |a - b| ≤ (31 / 240) ^ k * (2 / 15)) :
    a ≤ Real.exp (precision k) * b := by
  have he : (31 / 240 : ℝ) ^ k * (2 / 15) * (16 / 15) ≤ precision k := by
    rw [precision, pow_succ, mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      (by norm_num) (by norm_num) (by positivity)
  have hf : (a - b) * b⁻¹ ≤ precision k := by
    have hh := (le_abs_self _).trans h
    exact (mul_le_mul hh hb (inv_pos.mpr hp).le (by positivity)).trans he
  rw [← div_eq_mul_inv, div_le_iff₀ hp] at hf
  have hu := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (precision k)) hp.le
  linarith only [hf, hu]

variable {n l m k i : ℕ} {D : RatioData n} {z : ℕ → ℝ}

/-- The kernel vector of the system restricted to the rows `l, …, l + m`, at the site `i` of the
full system. It is meaningful for `l ≤ i ≤ l + m + 1`. -/
def part (D : RatioData n) (l m : ℕ) (hs : l + m ≤ n) (i : ℕ) :=
  (D.segment l m hs).vector (i - l)

/-- The kernel vector of the restricted system is positive at its sites. -/
theorem part_pos (hs : l + m ≤ n) (hi : i ≤ l + m + 1) :
    0 < D.part l m hs i :=
  (D.segment l m hs).fits.pos _ (by omega)

private theorem segment_value (hs : l + m ≤ n) (hi : Inside n l m k i) :
    (D.segment l m hs).balancedRatio (D.segment l m hs).vector (i - l) =
      D.balancedRatio (D.part l m hs) i := by
  rcases hi with ⟨_, _, _, _⟩
  simp only [balancedRatio, part, segment, Nat.succ_ne_zero, ite_false,
    show i - l ≠ m + 1 by omega, show i + 1 - l = i - l + 1 by omega,
    show l + (i - l) = i by omega, show l + (i - l + 1) = i + 1 by omega]

private theorem comparison {y : ℕ → ℝ} {c : ℝ}
    (hi : i ≤ n) (hz : 0 < z i) (hy : 0 < y i)
    (h : D.balancedRatio y i ≤ Real.exp c * D.balancedRatio z i) :
    y (i + 1) * z i ≤ Real.exp c * (z (i + 1) * y i) := by
  have hp := D.pp _ hi
  have hq := D.qp _ hi
  have hx := D.xp _ hi
  have hv := D.yp _ hi
  unfold balancedRatio at h
  field_simp at h
  linarith only [h]

/-- If row `i` is at distance at least `k` from the ends of the interval that are not ends of the
full system, the ratio of the coordinates `i + 1` and `i` of the local kernel vector agrees with
that of a positive solution `z` up to a factor between `exp (-7^(-k-1))` and `exp (7^(-k-1))`. -/
theorem Fits.edge (h : D.Fits z) (hs : l + m ≤ n) (hi : Inside n l m k i) :
    Edge (precision k) z (D.part l m hs) i := by
  have hv := hi.hi
  have hu := hi.lo
  have hj : i ≤ n := by omega
  have hj' : i - l ≤ m := by omega
  have hh := (D.segment l m hs).fits.solves
  have he := ((D.agree hs hi).stability hj hj' h.solves hh).1
  obtain ⟨hx, _, hx'⟩ := h.solves.balanced _ hj
  obtain ⟨hy, _, hy'⟩ := hh.balanced _ hj'
  have h₁ := multiplicative hy hy' he
  rw [abs_sub_comm] at he
  have h₂ := multiplicative hx hx' he
  rw [segment_value hs hi] at h₁ h₂
  have hz := h.pos i (by omega)
  have hw := part_pos (D := D) hs (i := i) (by omega)
  exact ⟨hw, part_pos hs (by omega), comparison hj hz hw h₂, comparison hj hw hz h₁⟩

end RatioData

end ManyBody.FourTerm

end

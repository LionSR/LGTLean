/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.SegmentVector
import LGTLean.Net.LogConcavity.Locate

/-!
# Locating the maximum of a positive solution by local computations

Let `D : RatioData n` consist of sequences `X, Y, p, q`, positive except for `X 0 = Y (n+1) = 0`,
with `16 X (i+1) q i ≤ p (i+1) p i` and `16 Y (i+1) p (i+1) ≤ q i q (i+1)`, and consider the system

  `Y i Y (i-1) z (i-1) + Y i p i z i = X (i+1) q i z (i+1) + X (i+1) X (i+2) z (i+2)`,  `0 ≤ i ≤ n`.

Let `z 0, …, z (n+1)` be a positive solution (`D.Fits z`), and suppose that `z` is strongly
log-concave: `z (i+1)² ≥ exp (2c) z i z (i+2)` with `c = 1 / (n + 3)`. A site `m` at which `z` is
maximal is located as follows.

The sign of `z (i+1) - z i` is replaced by the comparison of two coordinates of a local kernel
vector, computed from the rows within distance `⌈log₇ (n+1)⌉` of `i`. The error of the logarithm of
the ratio is then smaller than `2c`, so that the comparison can be wrong only at the edges next to a
maximum. Bisection with `⌈log₂ (n+1)⌉` such comparisons gives a site `D.seek` with
`|D.seek - m| ≤ 1`.

The file also chooses the margin `padding w δ = ⌈log₇ ⌈w / δ⌉⌉` for which the relative error
`exp (w * 7^(-k-1)) - 1` over a window of radius `w` is at most `δ / 2`, if `0 < δ ≤ 1`.

## Main definitions

* `ManyBody.FourTerm.RatioData.seek`: the site found by the bisection.
* `ManyBody.FourTerm.RatioData.padding`: the margin for a given accuracy.

## Main results

* `ManyBody.FourTerm.RatioData.Fits.seek`: the site is within distance one of every maximum.
* `ManyBody.FourTerm.RatioData.padding_spec`: the accuracy.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace RatioData

open ManyBody.LogConcavity

/-- If `J ≤ 7^k`, then `J * 7^(-k-1) ≤ 1/7`. -/
theorem precision_le (J : ℕ) (k : ℕ) (hk : J ≤ 7 ^ k) :
    J * precision k ≤ 1 / 7 := by
  have h : (J : ℝ) ≤ 7 ^ k := by exact_mod_cast hk
  rw [precision, pow_succ, ← mul_assoc, one_div, inv_pow]
  rw [← div_eq_mul_inv (J : ℝ)]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr h)

/-- With margin `⌈log₇ (n+1)⌉` the error `7^(-k-1)` is smaller than `2 / (n + 3)`. -/
theorem comparison_precision (n : ℕ) :
    precision (Nat.clog 7 (n + 1)) < 2 * (1 / ((n + 1 : ℕ) + 2 : ℝ)) := by
  have he := precision_le _ _ (Nat.le_pow_clog (by decide : 1 < 7) (n + 1))
  have ht := mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
    (precision_pos (Nat.clog 7 (n + 1))).le
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
  push_cast at he ⊢
  linarith only [he, ht]

/-- The site found by bisection with `⌈log₂ (n+1)⌉` comparisons of consecutive coordinates of local
kernel vectors, each computed with margin `⌈log₇ (n+1)⌉`. -/
def seek {n : ℕ} (D : RatioData n) :=
  locate (fun i ↦
    let v := D.localVector i 0 (Nat.clog 7 (n + 1))
    decide (v i ≤ v (i + 1))) (Nat.clog 2 (n + 1)) 0 (n + 1)

/-- If `z` is a positive solution with `z (i+1)² ≥ exp (2 / (n+3)) z i z (i+2)`, the site `D.seek`
differs by at most one from every site at which `z` is maximal. -/
theorem Fits.seek {n : ℕ} {D : RatioData n} {z : ℕ → ℝ} (h : D.Fits z)
    (hc : Curvature (n + 1) (1 / ((n + 1 : ℕ) + 2 : ℝ)) z)
    {m : ℕ} (hm : Mode (n + 1) z m) :
    D.seek ≤ n + 1 ∧ D.seek ≤ m + 1 ∧ m ≤ D.seek + 1 :=
  locate_near hc hm (comparison_precision n)
    (fun i ↦ D.localVector i 0 (Nat.clog 7 (n + 1)))
    (fun i hi ↦ h.local_edge i 0 _ (by omega) (by omega) (by omega))

/-- The margin `⌈log₇ ⌈w / δ⌉⌉`. -/
def padding (w : ℕ) (δ : ℝ) := Nat.clog 7 ⌈w / δ⌉₊

/-- For `0 < δ ≤ 1`, the margin `k = padding w δ` gives `exp (w * 7^(-k-1)) - 1 ≤ δ / 2`. -/
theorem padding_spec (w : ℕ) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    Real.exp (w * precision (padding w δ)) - 1 ≤ δ / 2 := by
  have hh := precision_le _ _ (Nat.le_pow_clog (by decide : 1 < 7) ⌈w / δ⌉₊)
  have hp := precision_pos (padding w δ)
  have hx : w * precision (padding w δ) ≤ δ / 7 := by
    have hm := (mul_le_mul_of_nonneg_right (Nat.le_ceil (w / δ)) hp.le).trans hh
    rw [div_mul_eq_mul_div, div_le_iff₀ hd] at hm
    linarith only [hm]
  have he := Real.add_one_le_exp (-(w * precision (padding w δ)))
  rw [Real.exp_neg] at he
  have hu : 1 ≤ (1 + δ / 2) * (Real.exp (w * precision (padding w δ)))⁻¹ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
    nlinarith only [mul_le_mul_of_nonneg_left hx
      (show 0 ≤ 1 + δ / 2 by positivity), mul_le_mul_of_nonneg_left hd' hd.le, hd.le]
  rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at hu
  linarith only [hu]

end RatioData

end ManyBody.FourTerm

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CircuitValues

/-!
# At a contact the columns to the right are small

A `LoopChain` `Q` consists of two triples `Q.x`, `Q.y` of natural numbers, each with a zero. Ket `j`
of its chain of `n + 1` naive kets has, on the edge opposite the leg `i` of a trivalent `SU(3)`
vertex, `Q.x i + j` links of one cyclic orientation and `Q.y i + n - j` of the other, and `t`
unpaired determinants, `T_A†` for `s = false` and `T_B†` for `s = true`.

Let `A = Q.mat false n t` and `B = Q.mat true n t` be the real five-diagonal matrices of `T_A T_A†`
and `T_B T_B†`, with denominators cleared, in chains of `n + 1` kets with the signs `(-1)^j`, which
have `t` unpaired determinants for `A` and `t + 1` for `B`. Their off-diagonal entries are
nonpositive. In the sector with `n + 2` kets the nonzero eigenvalues of the seventh Casimir operator
`(T_A T_B)† T_A T_B` are those of `A B`, divided by `Q.totalScale n t > 0`.

In column `j` let `X = Q.x + j` and `Y = Q.y + n - j` be the triples of link powers
(`Q.leftCounts n j`, `Q.rightCounts n j`), and `v_j = X₀ X₁ X₂` (`Q.volumeAt n j`). Above the
diagonal `A_{j-1,j} = -v_j p_j` and `A_{j-2,j} = -v_j v_{j-1}` with `p_j = Q.rateAt false n t j`,
and `B` has the same form with `q_j = Q.rateAt true n t j`. Let `T = Q.stepScale n t`. Every
eigenvalue `σ² > 0` of `A B`, `σ > 0`, satisfies `σ ≤ T²`.

To prove that the eigenvalues of `A B` are simple one solves the first rows of `A u + σ z = 0`,
`B z + σ u = 0` from positive values at site `0`, with a coupling that grows from `0` to `σ`. In a
*contact* at `i` one of the two components has its first zero, at the site `i + 1`. The entries of
`A` and `B` near `i` then satisfy the inequalities `ManyBody.InversePositive.Contact`.

After sorting both triples and, if necessary, reversing the chain, `X = (i, i + a₁, i + a₁ + a₂)`
and `Y = (j, j + a₃, j + a₃ + a₄)`, `j = n - i`, with gaps `a_k ≥ 0` and `2 a₁ + a₂ ≤ 2 a₃ + a₄`.
Three linear images of the orthant `[0, ∞)⁴`, the chambers `both`, `last`, `first` (`Chamber`),
cover this cone of gaps. With `i - 1`, `j - 2` and `t` one gets seven free nonnegative variables
`z : Fin 7 → ℝ`.

Consider a contact at column `i` with coupling `τ`, `0 < τ ≤ σ`, and put `r = τ²`. The following
bounds are known.

* `L < r`, and for `s = true` also `U ≤ r`, with `16 L = firstBound` and `16 U = secondBound`,
  from the inequalities at a contact.
* `r ≤ W`, where `W = fullBound c z` is the product of bounds for the absolute column sums of `A`
  and `B`.

Let `F = (envelope c).value z` bound the absolute column sums of both factors in all columns from
`i` on. The polynomial comparison `Checked c s`, three tests that are verified in
`ContactChecks.lean`, gives an inequality `W a + 5 F² b ≤ L a' + U b'` with nonnegative weights,
`a + b = a' + b'`, in which a value `5 F² ≥ r` would contradict `L < r`. Hence `5 F² < r ≤ σ²`, and
so `F ≤ 9 σ / 20`.

## Main results

* `LGT.SU3Vertex.LoopChart.Shooting.Checked.threshold` — `5 F² < r`.
* `LGT.SU3Vertex.LoopChart.Shooting.Checked.weak` — `F ≤ 9 σ / 20` at a contact.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

open ManyBody.InversePositive

private theorem combine {a b c d L U X Y r : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hl : L < r) (hu : U ≤ r) (hx : r ≤ X)
    (h : X * (a + b) + Y * (c + d) ≤ L * (a + c) + U * (b + d)) : Y < r := by
  by_contra! hy
  linarith only [h, mul_le_mul_of_nonneg_right hx (add_nonneg ha.le hb),
    mul_le_mul_of_nonneg_right hy (add_nonneg hc hd),
    mul_lt_mul_of_pos_right hl (add_pos_of_pos_of_nonneg ha hc),
    mul_le_mul_of_nonneg_right hu (add_nonneg hb hd)]

private theorem cancel_scale {x r : ℝ} (h : 80 * x ^ 2 < 16 * r) : 5 * x ^ 2 < r := by
  linarith only [h]

/-- Let `Checked c s` hold and `z ≥ 0`. If `L < r ≤ W`, `r ≥ 0`, and `U ≤ r` in the case `s = true`,
then the common column bound `F` satisfies `5 F² < r`. Here `16 L = firstBound`,
`16 U = secondBound`, `W = fullBound c z`. -/
theorem Checked.threshold {c : Chamber} {s : Bool} (h : Checked c s)
    {z : Fin 7 → ℝ} (hz : ∀ i, 0 ≤ z i) {r : ℝ} (hr : 0 ≤ r)
    (hl : firstBound s (left c z) (right c z) (z 6) < 16 * r)
    (hu : s = true → secondBound (left c z) (right c z) (z 6) ≤ 16 * r)
    (hx : 16 * r ≤ 16 * fullBound c z) :
    5 * (envelope c).value z ^ 2 < r := by
  have hn : 0 < spanSize z := by
    unfold spanSize
    linarith only [hz 4, hz 5]
  have hh := h.bound hz
  simp only [upper_value, lower_value, a_value, b_value, c_value, d_value] at hh
  let U := if s then secondBound (left c z) (right c z) (z 6) else 0
  have hU : U ≤ 16 * r := by
    unfold U
    split
    · exact hu ‹_›
    · positivity
  obtain ⟨ha, hb, hc, hd⟩ := weights_pos s hn (hz 6) (skew_nonneg c hz)
  have hy := combine ha hb hc hd hl hU hx (Y := 80 * (envelope c).value z ^ 2) (by
    unfold U
    rw [ite_mul, zero_mul]
    exact hh)
  exact cancel_scale (x := (envelope c).value z) (r := r) hy

private theorem weak_bound {r σ x : ℝ} (hσ : 0 < σ) (hr : r ≤ σ ^ 2) (hg : 5 * x ^ 2 < r) :
    x ≤ 9 * σ / 20 := by
  by_contra! hn
  have ht := pow_le_pow_left₀ (by positivity) hn.le 2
  linarith only [ht, hg, hr, sq_nonneg σ]

/-- Let `Checked c s` hold. Suppose that there is a contact at the column given by `z ≥ 0`, with
squared coupling `r ≤ σ²`, `σ > 0`, and `r ≤ W = fullBound c z`, and that the hypotheses of the
scalar argument (`localWindow`, `separation`, `strength`) hold there. Then the absolute column sums
from this column on are bounded by `F ≤ 9 σ / 20`. -/
theorem Checked.weak {c : Chamber} {s : Bool} (h : Checked c s)
    {z : Fin 7 → ℝ} (hz : ∀ i, 0 ≤ z i)
    {r σ a b u v l : ℝ} (hσ : 0 < σ) (hr : r ≤ σ ^ 2)
    (hx : 16 * r ≤ 16 * fullBound c z)
    (hw : localWindow s (left c z) (right c z) (z 6))
    (hs : separation s (left c z) (right c z) (z 6))
    (hk : strength s (left c z) (right c z) (z 6))
    (he : localContact s (left c z) (right c z) (z 6) r a b u v l) :
    (envelope c).value z ≤ 9 * σ / 20 := by
  exact weak_bound (x := (envelope c).value z) hσ hr (h.threshold hz (Contact.hr he).le
    (local_first hw he) (by rintro rfl; exact local_second hw he hs hk) hx)

end LGT.SU3Vertex.LoopChart.Shooting

end

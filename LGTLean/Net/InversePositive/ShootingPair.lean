/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.BoundaryLoss
import LGTLean.Net.InversePositive.PositiveShooting

/-!
# Two matrices with a common second diagonal and a common rescaling

The structure `ShootingPair A B w v p q T` collects the hypotheses on two five-diagonal Z-matrices
`A`, `B` of order `n + 1` with positive column sums for the comparison of solutions of the coupled
equations `A x + σ y = 0`, `B y + σ x = 0`:

* above the diagonal, the entries of `A` and `B` in column `j` are `-v j p j` and `-v j q j` at
  distance one, and `-v j v (j-1)` for both at distance two, where `v 0 = 0` and `v`, `p`, `q` are
  positive at the other sites (`RightBand`);
* `T > 0`, and `w > 0` is a vector with `v j w j = T w (j-1)`, so that the rescaled matrices
  `(A i j w j / w i)` and `(B i j w j / w i)` have all entries at distance two above the diagonal
  equal to `-T²`;
* the blocks `M` of the rescaled matrices without the last row and the first column satisfy
  `2 (T² + M i i) + ∑ j ≠ i, |M i j + M j i| < 0` for every `i` (`NegativeEnergy M (T ^ 2)`);
* `5 v i ≤ 2 T`.

For a solution with `x 0 = y 0 = 0` at the sites before `k`, and `0 ≤ σ ≤ T²`, the values grow: if
`a ≥ 0` and `5 a v (i+1) ≤ 2 T`, then `a (|x i| + |y i|) ≤ |x (i+1)| + |y (i+1)|` for `i ≤ k`
(`decay`). Where `15 v ≤ 2 T`, the growth factor is three. Hence, if this holds at `k` and `k + 1`
and `k ≥ 2`, the values of `|x| + |y|` at `k`, `k - 1`, `k - 2` are at most `1/3`, `1/9`, `1/9` of
its sum over the sites after `k` (`Fades k x y`).

## Main definitions

* `ManyBody.InversePositive.ShootingPair`.

## Main results

* `ManyBody.InversePositive.ShootingPair.decay`, `ManyBody.InversePositive.ShootingPair.fades`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}
variable {k : Fin (n + 1)} {a b : ℝ}
variable {v p q : Fin (n + 1) → ℝ} {o i j l : Fin (n + 1)}
variable {T : ℝ}

/-- Two five-diagonal Z-matrices with a common second diagonal and a common positive rescaling `w`
for which the energy estimates with the constant `T²` hold. -/
structure ShootingPair (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (w v p q : Fin (n + 1) → ℝ) (T : ℝ) : Prop where
  /-- The constant `T` is positive. -/
  pos : 0 < T
  /-- The rescaling vector is positive. -/
  weight : ∀ i, 0 < w i
  /-- After rescaling by `w` the entries at distance two above the diagonal equal `-T²`. -/
  step : ∀ i j : Fin (n + 1), i.val + 1 = j.val → v j * w j = T * w i
  /-- The factors of the second diagonal are at most `2 T / 5`. -/
  rate : ∀ i, 5 * v i ≤ 2 * T
  /-- The entries above the diagonal of `A`. -/
  left : RightBand A v p
  /-- The entries above the diagonal of `B`. -/
  right : RightBand B v q
  /-- The energy estimate for `A`. -/
  first : NegativeEnergy (shifted (scaled A w)) (T ^ 2)
  /-- The energy estimate for `B`. -/
  second : NegativeEnergy (shifted (scaled B w)) (T ^ 2)

/-- The difference of a solution on all sites and a solution on the sites up to `k` satisfies the
equation at the sites before `k`. -/
theorem Section.difference {u v : Fin (n + 1) → ℝ} (h : Section A k σ a u v)
    (he : ∀ i, (A *ᵥ x) i + σ * y i = 0) (hi : i < k) :
    (A *ᵥ (x - u)) i + σ * (y - v) i = 0 := by
  rw [mulVec_sub, Pi.sub_apply, Pi.sub_apply]
  linarith only [he i, h.equation i hi]

namespace ShootingPair

/-- For a solution with zero boundary values of the equations at the sites before `k`, `0 ≤ σ ≤ T²`,
and `i ≤ k`, `j = i + 1`: if `a ≥ 0` and `5 a v j ≤ 2 T`, then
`a (|x i| + |y i|) ≤ |x j| + |y j|`. -/
theorem decay (h : ShootingPair A B w v p q T) (hs : 0 ≤ σ) (hr : σ ≤ T ^ 2)
    (hx : x 0 = 0) (hy : y 0 = 0)
    (he : ∀ i, i < k → (A *ᵥ x) i + σ * y i = 0)
    (he' : ∀ i, i < k → (B *ᵥ y) i + σ * x i = 0)
    (hj : i ≤ k) (hi : i.val + 1 = j.val) {a : ℝ} (ha : 0 ≤ a)
    (hc : a * (5 * v j) ≤ 2 * T) :
    a * pairSize x y i ≤ pairSize x y j := by
  have h₁ : 0 < j := (Fin.zero_le i).trans_lt (by omega)
  have hu := section_decay h.weight h.pos h.first h.second h.left.toFiveZ h.right.toFiveZ
    hs hr (h.left.pos j h₁).le hx hy (fun i e ↦ he i (e.trans_le hj))
    (fun i e ↦ he' i (e.trans_le hj)) hi
    (fun l hl ↦ by rw [h.left.two l i j hl hi, neg_neg, mul_assoc, h.step l i hl]; ring)
    (fun l hl ↦ by rw [h.right.two l i j hl hi, neg_neg, mul_assoc, h.step l i hl]; ring)
  have hp : 0 ≤ pairSize x y j := add_nonneg (abs_nonneg _) (abs_nonneg _)
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0 : ℝ) < 2) h.pos)
  linarith only [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_right hc hp]

/-- For a solution with zero boundary values of the equations at the sites before `k ≥ 2`, with
`0 ≤ σ ≤ T²`, if `15 v ≤ 2 T` at `k` and `k + 1`, the decay condition `Fades k x y` holds. -/
theorem fades (h : ShootingPair A B w v p q T) (hs : 0 ≤ σ) (hr : σ ≤ T ^ 2)
    (hx : x 0 = 0) (hy : y 0 = 0)
    (he : ∀ i, i < k → (A *ᵥ x) i + σ * y i = 0)
    (he' : ∀ i, i < k → (B *ᵥ y) i + σ * x i = 0)
    (hk : 2 ≤ k.val) (hj : k.val + 1 = j.val)
    (hc : 15 * v k ≤ 2 * T) (hc' : 15 * v j ≤ 2 * T) :
    Fades k x y := by
  apply Fades.of_steps hj
  · exact h.decay hs hr hx hy he he' le_rfl hj (by norm_num) (by linarith only [hc'])
  · exact h.decay hs hr hx hy he he' (show earlier k 1 ≤ k from Nat.sub_le _ _)
      (show (earlier k 1).val + 1 = k.val from Nat.sub_add_cancel (by omega)) (by norm_num)
      (by linarith only [hc])
  · have hi : (earlier k 2).val + 1 = (earlier k 1).val := by simp [earlier]; omega
    simpa only [one_mul] using h.decay hs hr hx hy he he'
      (show earlier k 2 ≤ k from Nat.sub_le _ _) hi zero_le_one (by rw [one_mul]; exact h.rate _)

end ShootingPair

end ManyBody.InversePositive

end

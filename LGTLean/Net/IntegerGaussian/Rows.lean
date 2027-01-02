/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Inclusion

/-!
# Bounded susceptibility at every site of a three-dimensional box

Let `twoPoint β i j` be the mean of `x_i x_j` for the integer height field on the box with side
lengths `l, m, n` and weight `exp (-β · energy x x)`, where `energy x x` is the sum of the squared
nearest-neighbour differences with zero heights outside. The mean square of the total height is
`∑_{i,j} twoPoint β i j`, and it is at most `boundAt β · l m n`
(`ManyBody.IntegerGaussian.Box.total_height`): this is a bound for the average over `i` of the row
sums `∑_j twoPoint β i j`. We prove the same bound for each row sum, for every `β > 0`:

`∑_j twoPoint β i j ≤ boundAt β`, for all boxes and all sites `i`.

Consider the `k³` translates of the box, with the site `i` marked in each, inside the box with
sides `k + l`, `k + m`, `k + n`. The row sum at `i` increases under each of these inclusions
(`ManyBody.IntegerGaussian.Box.row_le_shift`), and the images of `i` are distinct sites. Hence
`k³` times the row sum is at most the sum of all rows of the large box, which is at most
`boundAt β · (k + l)(k + m)(k + n)`. Divide by `k³` and let `k → ∞`.

## Main results

* `ManyBody.IntegerGaussian.Box.row_le_of_average`: a bound on all averages bounds every row sum.
* `ManyBody.IntegerGaussian.Box.row_le`: the bound displayed above.
-/

open Filter Topology
open Finset Matrix
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian.Box

variable {l m n : ℕ}
variable {β : ℝ}

/-- The sum of the two-point function over all pairs of sites is the mean square of the total
height. -/
theorem sum_twoPoint (hβ : 0 < β) (l m n : ℕ) :
    (∑ i : Sites l m n, ∑ j, twoPoint β i j) =
      (∑' x : Sites l m n → ℤ, (∑ i, (x i : ℝ)) ^ 2 * weight β x) /
        (∑' x : Sites l m n → ℤ, weight β x) := by
  have hs := precision_pos (div_pos hβ Real.pi_pos) l m n
  simpa only [twoPoint, weight_eq, moment, mass, dotProduct, embed, mul_one, one_mul] using
    (moment_eq_covariance hs (fun _ ↦ 1)).symm

private def place (i : Sites l m n) {k : ℕ} (p : Sites k k k) :
    Sites (k + l) (k + m) (k + n) :=
  shift (Nat.add_le_add_right p.1.isLt.le l) (Nat.add_le_add_right p.2.1.isLt.le m)
    (Nat.add_le_add_right p.2.2.isLt.le n) i

private theorem place_injective (i : Sites l m n) (k : ℕ) :
    Function.Injective (place i (k := k)) := by
  intro p q
  simp [place, shift, Sites, Prod.ext_iff, Fin.ext_iff]

/-- If the sum of all rows is at most `C` times the volume in every box, then `k³` times the row
sum at a site of the box `l × m × n` is at most `C (k + l)(k + m)(k + n)`, for every natural
number `k`. -/
theorem translates_le (hβ : 0 < β) {C : ℝ}
    (hC : ∀ l m n : ℕ, (∑ i : Sites l m n, ∑ j, twoPoint β i j) ≤ C * (l * (m * (n : ℝ))))
    (i : Sites l m n) (k : ℕ) :
    (k : ℝ) ^ 3 * ∑ j, twoPoint β i j ≤
      C * (((k : ℝ) + l) * ((k + m) * (k + n))) := by
  calc
    _ = ∑ _p : Sites k k k, ∑ j, twoPoint β i j := by
      simp only [sum_const, nsmul_eq_mul, card_univ, Sites, Fintype.card_prod,
        Fintype.card_fin, Nat.cast_mul]
      ring
    _ ≤ ∑ p : Sites k k k, ∑ j, twoPoint β (place i p) j :=
      sum_le_sum fun p _ ↦ row_le_shift _ _ _ hβ i
    _ ≤ ∑ i' : Sites (k + l) (k + m) (k + n), ∑ j, twoPoint β i' j :=
      sum_injective_le (place_injective i k) univ
        (g := fun i' ↦ ∑ j, twoPoint β i' j) fun i' ↦ sum_nonneg fun j _ ↦ twoPoint_nonneg hβ i' j
    _ ≤ _ := by
      simpa only [Nat.cast_add] using hC (k + l) (k + m) (k + n)

private theorem side_ratio (l : ℕ) :
    Tendsto (fun k : ℕ ↦ 1 + (l : ℝ) * (1 / (k : ℝ))) atTop (𝓝 1) := by
  simpa only [mul_zero, add_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (l : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat)

/-- If in every box the sum of all rows of the two-point function is at most `C` times the volume,
then in every box each row sum `∑_j twoPoint β i j` is at most `C`. -/
theorem row_le_of_average (hβ : 0 < β) {C : ℝ}
    (hC : ∀ l m n : ℕ, (∑ i : Sites l m n, ∑ j, twoPoint β i j) ≤ C * (l * (m * (n : ℝ))))
    (i : Sites l m n) : ∑ j, twoPoint β i j ≤ C := by
  have h := (tendsto_const_nhds (x := C)).mul
    ((side_ratio l).mul ((side_ratio m).mul (side_ratio n)))
  simp only [mul_one] at h
  refine ge_of_tendsto h ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  apply le_of_mul_le_mul_left _ (pow_pos hk' 3)
  refine (translates_le hβ hC i k).trans_eq ?_
  field_simp

/-- For `β > 0` the row sum `∑_j twoPoint β i j` is at most `boundAt β`, for every box and every
site `i`, however close to the boundary. All summands are nonnegative (`twoPoint_nonneg`). -/
theorem row_le (hβ : 0 < β) (i : Sites l m n) :
    ∑ j, twoPoint β i j ≤ boundAt β := by
  refine row_le_of_average hβ (fun l m n ↦ ?_) i
  rw [sum_twoPoint hβ]
  exact total_height hβ l m n

end ManyBody.IntegerGaussian.Box

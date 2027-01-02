/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.LayerStatistics

/-!
# From neighbouring layers to layers at arbitrary distance

Let `g_j(i)` be real numbers for `j ∈ ℤ/L` and `i` in a finite set, with
`∑_i (g_j(i) − g_{j+1}(i))² ≤ Λ` for every `j`. Then `∑_i (g_x(i) − g_y(i))² ≤ L² Λ` for all `x, y`,
by Cauchy's inequality along the path of at most `L` steps from `x` to `y`.

## Main results

* `LGT.Ising.Boundary.layer_distance`: the bound above.
-/

open Finset

namespace LGT.Ising.Boundary

variable {L : ℕ} [NeZero L] {I : Type*} [Fintype I]

/-- If neighbouring rows of `g`, indexed cyclically by `ℤ/L`, have a squared distance at most
`Λ ≥ 0`, then any two rows have a squared distance at most `L² Λ`. -/
theorem layer_distance {g : ZMod L → I → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hg : ∀ j, ∑ i, (g j i - g (j + 1) i) ^ 2 ≤ Λ) (x y : ZMod L) :
    ∑ i, (g x i - g y i) ^ 2 ≤ (L : ℝ) ^ 2 * Λ := by
  let k := (x - y).val
  have he : y + k = x := by rw [show (k : ZMod L) = x - y from ZMod.natCast_zmod_val _]; abel
  let f (i) (n : ℕ) := g (y + n) i
  have hi (i) : (g x i - g y i) ^ 2 ≤ (k : ℝ) *
      ∑ n ∈ range k, (g (y + n) i - g (y + n + 1) i) ^ 2 := by
    have hc := sq_sum_le_card_mul_sum_sq (s := range k)
      (f := fun n ↦ f i (n + 1) - f i n)
    rw [sum_range_sub, card_range] at hc
    simp only [f, Nat.cast_succ, ← add_assoc, he, Nat.cast_zero, add_zero] at hc
    exact hc.trans_eq (congrArg (_ * ·) (sum_congr rfl fun _ _ ↦ by ring))
  refine (sum_le_sum fun i _ ↦ hi i).trans ?_
  rw [← mul_sum, sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun (n : ℕ) _ ↦ hg (y + n))
    (Nat.cast_nonneg k)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, ← pow_two]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr (ZMod.val_lt _).le) _) hΛ

end LGT.Ising.Boundary

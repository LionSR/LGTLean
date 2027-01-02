/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Entries
import LGTLean.Net.IntegerGaussian.Restrictions
import LGTLean.Net.IntegerGaussian.Susceptibility

/-!
# The two-point function in a box increases with the box

On the box `Sites l m n = Fin l × Fin m × Fin n` consider the integer height field with weight
`weight β x = exp (-β · energy x x)`, where `energy x x` is the sum of the squared
nearest-neighbour differences, with zero heights outside. Let `twoPoint β i j` be the mean of
`x_i x_j`. It is nonnegative. If the box is placed by a translation (`shift`) inside a larger one,
then

`twoPoint β i j ≤ twoPoint β (shift i) (shift j)`.

In fact the matrix of the energy of the small box is the principal submatrix of that of the large
box (`ManyBody.IntegerGaussian.Box.precision_shift`), its off-diagonal entries are nonpositive,
and for such matrices the covariance increases with the set of sites
(`ManyBody.IntegerGaussian.covariance_submatrix_le`).

## Main definitions

* `ManyBody.IntegerGaussian.Box.twoPoint`: the two-point function.
* `ManyBody.IntegerGaussian.Box.shift`: the translation of a box into a larger one.

## Main results

* `ManyBody.IntegerGaussian.Box.twoPoint_le_shift`: monotonicity of the two-point function.
* `ManyBody.IntegerGaussian.Box.row_le_shift`: monotonicity of its row sums.
-/

open Finset Matrix
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian.Box

variable {l m n : ℕ}
variable {u v w : ℕ} {β : ℝ}

/-- The mean of `x_i x_j` for the integer height field on the box with weight
`exp (-β · energy x x)` and zero heights outside. -/
def twoPoint (β : ℝ) (i j : Sites l m n) : ℝ :=
  covariance (precision (β / π) l m n) i j

/-- The two-point function as a quotient of two sums over the integer height configurations. -/
theorem twoPoint_eq (β : ℝ) (i j : Sites l m n) :
    twoPoint β i j =
      (∑' x, (x i : ℝ) * (x j : ℝ) * weight β x) /
        (∑' x : Sites l m n → ℤ, weight β x) := by
  rw [weight_eq]
  rfl

/-- For `β > 0` the two-point function is nonnegative. -/
theorem twoPoint_nonneg (hβ : 0 < β) (i j : Sites l m n) : 0 ≤ twoPoint β i j := by
  have ha := div_pos hβ Real.pi_pos
  exact covariance_nonneg (precision_pos ha _ _ _) (precision_off_diag ha.le) i j

/-- The translation by `(a, b, c)` of a box with sides `l, m, n` into a box with sides `u, v, w`,
where `a + l ≤ u`, `b + m ≤ v` and `c + n ≤ w`. -/
def shift {a b c : ℕ} (ha : a + l ≤ u) (hb : b + m ≤ v) (hc : c + n ≤ w)
    (i : Sites l m n) : Sites u v w :=
  (⟨a + i.1.val, by omega⟩, ⟨b + i.2.1.val, by omega⟩, ⟨c + i.2.2.val, by omega⟩)

variable {a b c : ℕ} (ha : a + l ≤ u) (hb : b + m ≤ v) (hc : c + n ≤ w)

theorem shift_injective : Function.Injective (shift ha hb hc) := by
  intro i j
  simp [shift, Sites, Prod.ext_iff, Fin.ext_iff]

/-- The matrix of the energy of a box is the principal submatrix of that of a larger box, along
any translation of the one into the other. -/
theorem precision_shift (s : ℝ) :
    (precision s u v w).submatrix (shift ha hb hc) (shift ha hb hc) =
      precision s l m n := by
  ext i j
  simp only [submatrix_apply, precision_entry, entry, shift, Fin.ext_iff, Nat.add_assoc,
    Nat.add_left_cancel_iff]

/-- For `β > 0` the two-point function of a box is at most that of any larger box at the
translated sites. -/
theorem twoPoint_le_shift (hβ : 0 < β) (i j : Sites l m n) :
    twoPoint β i j ≤ twoPoint β (shift ha hb hc i) (shift ha hb hc j) := by
  have hs := div_pos hβ Real.pi_pos
  have h := covariance_submatrix_le (precision_pos hs u v w) (precision_off_diag hs.le)
    (shift_injective ha hb hc) i j
  rw [precision_shift] at h
  exact h

theorem sum_injective_le {α γ : Type*} [Fintype γ] {f : α → γ} (hf : Function.Injective f)
    (s : Finset α) {g : γ → ℝ} (hg : ∀ i, 0 ≤ g i) :
    ∑ i ∈ s, g (f i) ≤ ∑ j, g j := by
  classical
  rw [← sum_image hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ hg i

/-- For `β > 0` the sum `∑_j twoPoint β i j` increases when the box is translated into a larger
one. -/
theorem row_le_shift (hβ : 0 < β) (i : Sites l m n) :
    ∑ j, twoPoint β i j ≤ ∑ j, twoPoint β (shift ha hb hc i) j := by
  exact (sum_le_sum (fun j _ ↦ twoPoint_le_shift ha hb hc hβ i j)).trans
    (sum_injective_le (shift_injective ha hb hc) univ (twoPoint_nonneg hβ _))

end ManyBody.IntegerGaussian.Box

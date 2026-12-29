/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Entries
import LGTLean.Net.IntegerGaussian.Restrictions
import LGTLean.Net.IntegerGaussian.Susceptibility

/-!
# Monotonicity of the two-point function in a box

With the field pinned to zero outside, moving any face outwards
increases the correlation of each pair of heights.
-/

open Finset Matrix
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian.Box

variable {l m n : ℕ}
variable {u v w : ℕ} {β : ℝ}

/-- The two-point function of the integer field in a Dirichlet box. -/
def twoPoint (β : ℝ) (i j : Sites l m n) : ℝ :=
  covariance (precision (β / π) l m n) i j

theorem twoPoint_eq (β : ℝ) (i j : Sites l m n) :
    twoPoint β i j =
      (∑' x, (x i : ℝ) * (x j : ℝ) * weight β x) /
        (∑' x : Sites l m n → ℤ, weight β x) := by
  rw [weight_eq]
  rfl

theorem twoPoint_nonneg (hβ : 0 < β) (i j : Sites l m n) : 0 ≤ twoPoint β i j := by
  have ha := div_pos hβ Real.pi_pos
  exact covariance_nonneg (precision_pos ha _ _ _) (precision_off_diag ha.le) i j

/-- Translation into a containing box with offsets `a`, `b` and `c`. -/
def shift {a b c : ℕ} (ha : a + l ≤ u) (hb : b + m ≤ v) (hc : c + n ≤ w)
    (i : Sites l m n) : Sites u v w :=
  (⟨a + i.1.val, by omega⟩, ⟨b + i.2.1.val, by omega⟩, ⟨c + i.2.2.val, by omega⟩)

variable {a b c : ℕ} (ha : a + l ≤ u) (hb : b + m ≤ v) (hc : c + n ≤ w)

theorem shift_injective : Function.Injective (shift ha hb hc) := by
  intro i j
  simp [shift, Sites, Prod.ext_iff, Fin.ext_iff]

theorem precision_shift (s : ℝ) :
    (precision s u v w).submatrix (shift ha hb hc) (shift ha hb hc) =
      precision s l m n := by
  ext i j
  simp only [submatrix_apply, precision_entry, entry, shift, Fin.ext_iff, Nat.add_assoc,
    Nat.add_left_cancel_iff]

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

theorem row_le_shift (hβ : 0 < β) (i : Sites l m n) :
    ∑ j, twoPoint β i j ≤ ∑ j, twoPoint β (shift ha hb hc i) j := by
  exact (sum_le_sum (fun j _ ↦ twoPoint_le_shift ha hb hc hβ i j)).trans
    (sum_injective_le (shift_injective ha hb hc) univ (twoPoint_nonneg hβ _))

end ManyBody.IntegerGaussian.Box

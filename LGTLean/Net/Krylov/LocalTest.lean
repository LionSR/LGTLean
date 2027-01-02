/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.SegmentVector
import LGTLean.Net.LogConcavity.Locate

/-!
# A logarithmic number of local solves locates a mode

One padded comparison uses at most twice the padding plus two
coefficients. The padding and number of rounds depend on the
length alone. All comparisons are scale-free.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace RatioData

open ManyBody.LogConcavity

theorem precision_le (J : ℕ) (k : ℕ) (hk : J ≤ 7 ^ k) :
    J * precision k ≤ 1 / 7 := by
  have h : (J : ℝ) ≤ 7 ^ k := by exact_mod_cast hk
  rw [precision, pow_succ, ← mul_assoc, one_div, inv_pow]
  rw [← div_eq_mul_inv (J : ℝ)]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr h)

theorem comparison_precision (n : ℕ) :
    precision (Nat.clog 7 (n + 1)) < 2 * (1 / ((n + 1 : ℕ) + 2 : ℝ)) := by
  have he := precision_le _ _ (Nat.le_pow_clog (by decide : 1 < 7) (n + 1))
  have ht := mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
    (precision_pos (Nat.clog 7 (n + 1))).le
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
  push_cast at he ⊢
  linarith only [he, ht]

/-- We need only the sign of the difference of two adjacent continuants. -/
def seek {n : ℕ} (D : RatioData n) :=
  locate (fun i ↦
    let v := D.localVector i 0 (Nat.clog 7 (n + 1))
    decide (v i ≤ v (i + 1))) (Nat.clog 2 (n + 1)) 0 (n + 1)

theorem Fits.seek {n : ℕ} {D : RatioData n} {z : ℕ → ℝ} (h : D.Fits z)
    (hc : Curvature (n + 1) (1 / ((n + 1 : ℕ) + 2 : ℝ)) z)
    {m : ℕ} (hm : Mode (n + 1) z m) :
    D.seek ≤ n + 1 ∧ D.seek ≤ m + 1 ∧ m ≤ D.seek + 1 :=
  locate_near hc hm (comparison_precision n)
    (fun i ↦ D.localVector i 0 (Nat.clog 7 (n + 1)))
    (fun i hi ↦ h.local_edge i 0 _ (by omega) (by omega) (by omega))

/-- Enough extra rows for relative error at most δ/2 across a window. -/
def padding (w : ℕ) (δ : ℝ) := Nat.clog 7 ⌈w / δ⌉₊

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

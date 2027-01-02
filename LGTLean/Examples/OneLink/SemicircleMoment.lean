/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# The moments of the semicircle law

The semicircle law on `[a, b]` has the density `8 / (π (b - a)²) √((b - z)(z - a))`
(`LGT.OneLink.semicircle a b`). In the variable `u = (z - (a + b) / 2) / 2`, measured from the
centre, its moments for `a < b` are

    ∫ u^{2k} = C_k ((b - a)² / 64)^k,    ∫ u^{2k+1} = 0,

with the Catalan numbers `C_k`. The proof uses the recursion `(i + 4) m_{i+2} = (i + 1) m_i` for
the integrals `m_i` of `√(1 - x²) x^i` over `[-1, 1]`.

## Main results

* `LGT.OneLink.integral_semicircle_even`, `LGT.OneLink.integral_semicircle_odd`: the moments.
* `LGT.OneLink.integral_semicircle`: the total mass is `1`.
-/

open MeasureTheory Set

namespace LGT.OneLink

/-- The odd moments of `√(1 - x²)` on `[-1, 1]` vanish. -/
theorem integral_sqrt_mul_pow_odd (k : ℕ) :
    ∫ x in (-1 : ℝ)..1, √(1 - x ^ 2) * x ^ (2 * k + 1) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    fun x ↦ √(1 - x ^ 2) * x ^ (2 * k + 1)
  have h2 : ∀ x : ℝ, √(1 - (-x) ^ 2) * (-x) ^ (2 * k + 1) = -(√(1 - x ^ 2) * x ^ (2 * k + 1)) := by
    intro x
    rw [neg_sq, Odd.neg_pow ⟨k, rfl⟩]; ring
  simp only [h2, intervalIntegral.integral_neg, neg_neg] at h
  linarith

/-- The moments `m_i = ∫_{-1}^{1} √(1 - x²) x^i dx` satisfy `(i + 4) m_{i+2} = (i + 1) m_i`. -/
theorem integral_sqrt_mul_pow_rec (i : ℕ) :
    ((i : ℝ) + 4) * ∫ x in (-1 : ℝ)..1, √(1 - x ^ 2) * x ^ (i + 2) =
      (i + 1) * ∫ x in (-1 : ℝ)..1, √(1 - x ^ 2) * x ^ i := by
  have hc : ∀ n : ℕ, Continuous fun x : ℝ ↦ √(1 - x ^ 2) * x ^ n := fun n ↦ by fun_prop
  have hd : ∀ x ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x ^ (i + 1) * ((1 - x ^ 2) * √(1 - x ^ 2)))
        ((i + 1) * (√(1 - x ^ 2) * x ^ i) - (i + 4) * (√(1 - x ^ 2) * x ^ (i + 2))) x := by
    intro x hx
    have hp : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_sub 1
    have h2 := (hasDerivAt_pow (i + 1) x).mul (h1.mul (h1.sqrt hp.ne'))
    refine h2.congr_deriv ?_
    have hs := Real.sq_sqrt hp.le
    have hs0 := (Real.sqrt_pos.2 hp).ne'
    push_cast
    simp only [Pi.mul_apply]
    field_simp
    generalize √(1 - x ^ 2) = s at hs hs0 ⊢
    have hx2 : x ^ 2 = 1 - s ^ 2 := by linarith
    have e1 : x ^ (i + 2) = x ^ i * (1 - s ^ 2) := by rw [pow_add, hx2]
    have e2 : x ^ (i + 1) = x ^ i * x := pow_succ _ _
    rw [e1, e2, hx2]
    linear_combination (-3 * x ^ i * s ^ 2 : ℝ) * hx2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    (by fun_prop) hd (((hc i).const_mul _).sub ((hc (i + 2)).const_mul _) |>.intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (((hc i).const_mul _).intervalIntegrable _ _)
    (((hc (i + 2)).const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  norm_num at h
  linarith

/-- `∫_{-1}^{1} √(1 - x²) x^{2k} dx = (π / 2) C_k / 4^k`, with the Catalan number `C_k`. -/
theorem integral_sqrt_mul_pow_even (k : ℕ) :
    ∫ x in (-1 : ℝ)..1, √(1 - x ^ 2) * x ^ (2 * k) = Real.pi / 2 * (catalan k / 4 ^ k) := by
  induction k with
  | zero => simpa using integral_sqrt_one_sub_sq
  | succ k ih =>
    have h := integral_sqrt_mul_pow_rec (2 * k)
    rw [ih] at h
    have h1 : ((k : ℝ) + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
      have e1 := succ_mul_catalan_eq_centralBinom k
      have e2 := succ_mul_catalan_eq_centralBinom (k + 1)
      have e3 := Nat.succ_mul_centralBinom_succ k
      rw [← e1, ← e2] at e3
      have e4 : ((k : ℝ) + 1) * ((k + 1 + 1) * catalan (k + 1)) =
          2 * (2 * k + 1) * ((k + 1) * catalan k) := by exact_mod_cast e3
      have : ((k : ℝ) + 1) ≠ 0 := by positivity
      apply mul_left_cancel₀ this
      linear_combination e4
    have h2 : (2 * (k : ℝ) + 4) ≠ 0 := by positivity
    apply mul_left_cancel₀ h2
    rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    push_cast at h
    rw [h, pow_succ]
    field_simp
    linear_combination (-2 : ℝ) * h1

/-- The density of the semicircle law on `[a, b]`. -/
noncomputable def semicircle (a b z : ℝ) : ℝ :=
  8 / (Real.pi * (b - a) ^ 2) * √((b - z) * (z - a))

theorem semicircle_nonneg (a b z : ℝ) : 0 ≤ semicircle a b z := by
  unfold semicircle; positivity

@[fun_prop]
theorem continuous_semicircle (a b : ℝ) : Continuous (semicircle a b) := by
  unfold semicircle; fun_prop

/-- The substitution `z = (a + b) / 2 + (b - a) x / 2` for the moments of the semicircle law of
`[a, b]`. -/
theorem integral_semicircle_mul_pow {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∫ z in a..b, semicircle a b z * ((z - (a + b) / 2) / 2) ^ n =
      2 / Real.pi * ((b - a) / 4) ^ n * ∫ x in (-1 : ℝ)..1, √(1 - x ^ 2) * x ^ n := by
  have hR : 0 < (b - a) / 2 := by linarith
  have h := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (fun z ↦ semicircle a b z * ((z - (a + b) / 2) / 2) ^ n) hR.ne' ((a + b) / 2)
  rw [show (b - a) / 2 * -1 + (a + b) / 2 = a by ring,
    show (b - a) / 2 * 1 + (a + b) / 2 = b by ring, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hR.ne'] at h
  rw [← h, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have e : (b - ((b - a) / 2 * x + (a + b) / 2)) * ((b - a) / 2 * x + (a + b) / 2 - a) =
      ((b - a) / 2) ^ 2 * (1 - x ^ 2) := by ring
  have h0 : b - a ≠ 0 := by linarith
  have := Real.pi_ne_zero
  simp only [semicircle]
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq hR.le,
    show ((b - a) / 2 * x + (a + b) / 2 - (a + b) / 2) / 2 = (b - a) / 4 * x by ring, mul_pow]
  field_simp
  ring

/-- The odd moments of the semicircle law of `[a, b]` about the centre vanish. -/
theorem integral_semicircle_odd {a b : ℝ} (hab : a < b) (k : ℕ) :
    ∫ z in a..b, semicircle a b z * ((z - (a + b) / 2) / 2) ^ (2 * k + 1) = 0 := by
  rw [integral_semicircle_mul_pow hab, integral_sqrt_mul_pow_odd, mul_zero]

/-- The moment of order `2 k` of the semicircle law of `[a, b]`, in the variable
`(z - (a + b) / 2) / 2`, is `C_k ((b - a)² / 64)^k`, with the Catalan number `C_k`. -/
theorem integral_semicircle_even {a b : ℝ} (hab : a < b) (k : ℕ) :
    ∫ z in a..b, semicircle a b z * ((z - (a + b) / 2) / 2) ^ (2 * k) =
      catalan k * ((b - a) ^ 2 / 64) ^ k := by
  rw [integral_semicircle_mul_pow hab, integral_sqrt_mul_pow_even, pow_mul,
    show ((b - a) ^ 2 / 64) = ((b - a) / 4) ^ 2 / 4 by ring, div_pow _ (4 : ℝ) k]
  have := Real.pi_ne_zero
  field_simp

/-- The semicircle law of `[a, b]`, `a < b`, has the total mass `1`. -/
theorem integral_semicircle {a b : ℝ} (hab : a < b) : ∫ z in a..b, semicircle a b z = 1 := by
  simpa using integral_semicircle_even hab 0

end LGT.OneLink

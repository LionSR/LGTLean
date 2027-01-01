/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The modified Bessel functions of integer order as series, and a bound for their quotients

`bessel k α = ∑_r α^(2 r + k) / (r! (r + k)!)` is `I_k(2 α)`. The recurrence
`k I_k = α (I_{k-1} - I_{k+1})` gives, by induction from large orders downwards,

`(2 α + k) I_{k+1} ≤ 2 α I_k`  (`two_mul_add_mul_bessel_succ_le`),

and from this `I_{k+n} (1 + n k / (2 α)) ≤ I_k` (`bessel_add_mul_le`). These bounds are used for the
sign of the one-loop splitting in arXiv:2612.00849 (`LGTLean/Models/Torelon/GridAverage.lean`). The file
mentions no gauge theory.
-/

open Finset
open scoped Nat

namespace LGT.Torelon

/-- The summand of the Bessel series. -/
noncomputable def besselTerm (k : ℕ) (α : ℝ) (r : ℕ) : ℝ := α ^ (2 * r + k) / (r ! * (r + k)!)

/-- The modified Bessel function `I_k(2 α)`, as a series. -/
noncomputable def bessel (k : ℕ) (α : ℝ) : ℝ := ∑' r, besselTerm k α r

variable {α : ℝ}

theorem besselTerm_nonneg (hα : 0 ≤ α) (k r : ℕ) : 0 ≤ besselTerm k α r := by
  unfold besselTerm; positivity

theorem summable_besselTerm (hα : 0 ≤ α) (k : ℕ) : Summable (besselTerm k α) := by
  refine Summable.of_nonneg_of_le (besselTerm_nonneg hα k) (fun r ↦ ?_)
    ((Real.summable_pow_div_factorial (α ^ 2)).mul_left (α ^ k))
  have h1 : (1 : ℝ) ≤ (r + k)! := by exact_mod_cast Nat.factorial_pos _
  have h2 : (0 : ℝ) < r ! := by positivity
  rw [besselTerm, pow_add, pow_mul, mul_comm (α ^ k), div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_left (by positivity) h2 ?_
  exact le_mul_of_one_le_right h2.le h1

theorem bessel_nonneg (hα : 0 ≤ α) (k : ℕ) : 0 ≤ bessel k α :=
  tsum_nonneg (besselTerm_nonneg hα k)

theorem bessel_pos (hα : 0 < α) (k : ℕ) : 0 < bessel k α :=
  (summable_besselTerm hα.le k).tsum_pos (besselTerm_nonneg hα.le k) 0
    (by unfold besselTerm; positivity)

/-- **The recurrence of the Bessel functions**: `(k + 1) I_{k+1} = α (I_k - I_{k+2})`. -/
theorem bessel_recurrence (hα : 0 ≤ α) (k : ℕ) :
    (k + 1) * bessel (k + 1) α + α * bessel (k + 2) α = α * bessel k α := by
  have h0 := (summable_besselTerm hα k).hasSum.mul_left α
  have h1 := (summable_besselTerm hα (k + 1)).hasSum.mul_left ((k : ℝ) + 1)
  have h2 := (summable_besselTerm hα (k + 2)).hasSum.mul_left α
  -- the third series, shifted by one
  have h2' : HasSum (fun r : ℕ ↦ (r : ℝ) * besselTerm (k + 1) α r) (α * bessel (k + 2) α) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    refine h2.congr_fun fun r ↦ ?_
    simp only [besselTerm]
    rw [show (r + 1) + (k + 1) = r + (k + 2) by ring, Nat.factorial_succ r]
    push_cast
    field_simp
    ring
  refine (h1.add h2').unique (h0.congr_fun fun r ↦ ?_)
  simp only [besselTerm]
  rw [show r + (k + 1) = (r + k) + 1 by ring, Nat.factorial_succ (r + k)]
  push_cast
  field_simp
  ring

/-- For large orders the Bessel functions decrease like `α / (k + 1)`. -/
theorem succ_mul_bessel_succ_le (hα : 0 ≤ α) (k : ℕ) :
    (k + 1) * bessel (k + 1) α ≤ α * bessel k α := by
  have := bessel_recurrence hα k
  linarith [mul_nonneg hα (bessel_nonneg hα (k + 2))]

/-- **Bounds for the quotients of consecutive Bessel functions**, by induction from large orders
downwards. -/
theorem bessel_quotient_bounds (hα : 0 < α) (k : ℕ) :
    (2 * α + k) * bessel (k + 1) α ≤ 2 * α * bessel k α ∧
      (2 * α - (k + 1)) * bessel k α ≤ 2 * α * bessel (k + 1) α := by
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * α)
  have base (k : ℕ) (hk : 2 * α ≤ k) :
      (2 * α + k) * bessel (k + 1) α ≤ 2 * α * bessel k α ∧
        (2 * α - (k + 1)) * bessel k α ≤ 2 * α * bessel (k + 1) α := by
    have h1 := succ_mul_bessel_succ_le hα.le k
    have h2 := bessel_nonneg hα.le (k + 1)
    have h3 := bessel_nonneg hα.le k
    constructor <;> nlinarith
  induction hn : K - k generalizing k with
  | zero => exact base k (hK.trans (by exact_mod_cast Nat.sub_eq_zero_iff_le.mp hn))
  | succ n ih =>
  obtain ⟨h1, h2⟩ := ih (k + 1) (by omega)
  have hrec := bessel_recurrence hα.le k
  have h3 := bessel_nonneg hα.le (k + 1)
  have h4 := bessel_nonneg hα.le (k + 2)
  have h5 := bessel_nonneg hα.le k
  push_cast at h1 h2
  constructor
  · linarith
  · rcases le_or_gt (2 * α) (k + 1) with hle | hgt
    · nlinarith
    -- `a = 2 α`, `m = k + 1`: `(a - m) (2 m (a + m) + a²) ≤ a² (a + m)`
    set a := 2 * α with ha
    set m := (k : ℝ) + 1 with hm
    have ha0 : 0 < a := by positivity
    have hm0 : 0 < m := by positivity
    have h6 : a * bessel k α = 2 * m * bessel (k + 1) α + a * bessel (k + 2) α := by linarith
    have h7 : (a + m) * (a * bessel k α) ≤ (2 * m * (a + m) + a ^ 2) * bessel (k + 1) α := by
      rw [h6]
      nlinarith [mul_le_mul_of_nonneg_left h1 ha0.le]
    have h8 : (a - m) * (2 * m * (a + m) + a ^ 2) ≤ a ^ 2 * (a + m) := by
      nlinarith [pow_pos hm0 3]
    have h9 : (a * (a + m)) * ((a - m) * bessel k α) ≤
        (a * (a + m)) * (a * bessel (k + 1) α) := by
      calc (a * (a + m)) * ((a - m) * bessel k α) = (a - m) * ((a + m) * (a * bessel k α)) := by
            ring
        _ ≤ (a - m) * ((2 * m * (a + m) + a ^ 2) * bessel (k + 1) α) :=
            mul_le_mul_of_nonneg_left h7 (by linarith)
        _ = (a - m) * (2 * m * (a + m) + a ^ 2) * bessel (k + 1) α := by ring
        _ ≤ a ^ 2 * (a + m) * bessel (k + 1) α := mul_le_mul_of_nonneg_right h8 h3
        _ = _ := by ring
    exact le_of_mul_le_mul_left h9 (by positivity)

/-- `(2 α + k) I_{k+1} ≤ 2 α I_k`. -/
theorem two_mul_add_mul_bessel_succ_le (hα : 0 < α) (k : ℕ) :
    (2 * α + k) * bessel (k + 1) α ≤ 2 * α * bessel k α := (bessel_quotient_bounds hα k).1

/-- **The decay in the order**: `(1 + n k / (2 α)) I_{k+n} ≤ I_k`. -/
theorem bessel_add_mul_le (hα : 0 < α) (k n : ℕ) :
    (1 + n * (k / (2 * α))) * bessel (k + n) α ≤ bessel k α := by
  have hstep (i : ℕ) : (1 + k / (2 * α)) ^ i * bessel (k + i) α ≤ bessel k α := by
    induction i with
    | zero => simp
    | succ i ih =>
      refine le_trans ?_ ih
      rw [pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 := two_mul_add_mul_bessel_succ_le hα (k + i)
      have h2 := bessel_nonneg hα.le (k + i + 1)
      have h3 : (2 * α + k) * bessel (k + i + 1) α ≤ 2 * α * bessel (k + i) α := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ h2) h1
        push_cast
        linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      rw [← add_assoc, one_add_div (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (bessel_nonneg hα.le _)) (hstep n)
  have h0 : 0 ≤ (k : ℝ) / (2 * α) := by positivity
  exact one_add_mul_le_pow (by linarith) n

end LGT.Torelon

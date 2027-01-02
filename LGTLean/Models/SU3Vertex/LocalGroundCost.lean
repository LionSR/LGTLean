/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.GroundLocality
import LGTLean.Net.Krylov.SearchBound
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Total local system size at prescribed fidelity

The certificate includes every comparison used to select the
interval. It counts variables in scalar recurrences, with repeats,
before the construction of the retained kets. It does not assume
that growing integers fit in fixed-size words.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.FourTerm ManyBody.FourTerm.RatioData

variable {ε : ℝ} {w : ℕ}

private theorem padding_bound (he : 0 < ε) (he' : ε ≤ 1)
    (hw : radius n (ε / 2) ≤ w) (hs : w ≤ n + 2) :
    padding (w + 1) (Real.sqrt ε) ≤ w := by
  have hs' : (w : ℝ) ≤ n + 3 := by
    exact_mod_cast (show w ≤ n + 3 by omega)
  have hl : -Real.log (ε / 2) ≤ w := by
    have h₁ := (Real.sqrt_le_left (Nat.cast_nonneg w)).mp ((Nat.ceil_le.mp hw))
    rw [← mul_le_mul_iff_right₀ (show 0 < (n : ℝ) + 3 by positivity)]
    exact h₁.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hs' (by positivity))
  have hi : (Real.sqrt ε)⁻¹ ≤ (3 : ℝ) ^ w := by
    calc
      _ ≤ (ε / 2)⁻¹ := by
        apply inv_anti₀ (by positivity)
        refine (half_le_self he.le).trans ?_
        rw [Real.le_sqrt he.le he.le, sq]
        exact mul_le_of_le_one_left he.le he'
      _ = Real.exp (-Real.log (ε / 2)) := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ ≤ Real.exp (w * 1) := Real.exp_le_exp.mpr (by simpa using hl)
      _ ≤ _ := by
        rw [Real.exp_natCast_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hk : ((w + 1 : ℕ) : ℝ) ≤ 2 ^ w := by
    exact_mod_cast (show w + 1 ≤ 2 ^ w from Nat.lt_two_pow_self)
  apply Nat.clog_le_of_le_pow
  rw [Nat.ceil_le, div_eq_mul_inv]
  exact (mul_le_mul hk hi (by positivity) (by positivity)).trans (by
    rw [← mul_pow]; push_cast; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _)

theorem work_bound (he : 0 < ε) (he' : ε ≤ 1) (hw : radius n (ε / 2) ≤ w) :
    (workBound n w (Real.sqrt ε) : ℝ) ≤ 10 * Real.sqrt (n + 1) + 4 * w + 4 := by
  have h : min (n + 2) (2 * (w + 1 + padding (w + 1) (Real.sqrt ε)) + 2) ≤ 4 * w + 4 := by
    by_cases hs : w ≤ n + 2
    · have := padding_bound n he he' hw hs
      omega
    · omega
  rw [workBound, Nat.cast_add, Nat.cast_mul, add_assoc (10 * Real.sqrt (n + 1))]
  exact add_le_add (search_bound n) (by exact_mod_cast h)

/-- Total scalar problem sizes of the algorithm in `local_ground`. -/
theorem local_cost (he : 0 < ε) (he' : ε < 1) :
    let w := radius n (ε / 2)
    let a := (Q.ratioData n t).solve w (Real.sqrt ε)
    (a.2.2 : ℝ) ≤ 10 * Real.sqrt (n + 1) + 4 * w + 4 := by
  have h := ((Q.ratioData n t).solve_spec (radius n (ε / 2)) (Real.sqrt ε)).2.2
  exact (Nat.cast_le.mpr h).trans (work_bound n he he'.le le_rfl)

end LGT.SU3Vertex.LoopChart.LoopChain

end

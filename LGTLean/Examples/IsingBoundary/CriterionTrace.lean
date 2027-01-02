/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Criterion
import LGTLean.Examples.IsingLowSpectrum

/-!
# Periodic trace estimate with an explicit time scale

We use the circle surgery of LGTLean at the particular time lengths
T = 2 n (R + 1). The exit estimate can then be iterated n times.
Keeping R in this argument will give a gap on a single torus, even
when R grows with L.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement TraceSpectrum

variable {L R T n : ℕ} [NeZero L] [NeZero R] [NeZero T]
  {a β : ℝ}

local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a (-(2 * β))

theorem CriterionAt.trace_le (h : CriterionAt L R a β) (ha : 0 ≤ a) (hβ : β < 0)
    (hn : 0 < n) (hT : 2 * n * (R + 1) ≤ T) {Λ : ℝ}
    (hΛ : ∀ i, (𝕄).eigenvalues i ≤ Λ) :
    let b := -(2 * β)
    ∑ i, Real.exp (T * (𝕄).eigenvalues i) ≤ Real.exp
      (L ^ 2 * (Real.exp (-(2 * b * T)) + 2 * a * T * (1 / 2) ^ n) + T * Λ) := by
  intro b
  have hb : 0 < b := by unfold b; linarith
  refine sum_exp_le_of_pow_le (Nat.cast_nonneg T) hΛ fun q hq ↦ ?_
  have : NeZero q := ⟨hq.ne'⟩
  rw [← twistedTrace_eq_sum, ← Nat.cast_mul, ← twistedTrace_eq_sum]
  unfold CriterionAt at h
  refine le_of_tendsto_of_tendsto_of_frequently
    ((tendsto_stepTrace (fun _ ↦ 1) a b T).pow q)
    ((tendsto_stepTrace (fun _ ↦ 1) a b (q * T)).const_mul _) (h.mono fun m hm ↦ ?_)
  obtain ⟨U, hU, x, hx, he⟩ := hm
  rw [stepPlane_eq] at he
  let k := a / (m + 1)
  have ht : 2 * (n * (R * (m + 1) + 1)) ≤ T * (m + 1) := by
    have hu := Nat.mul_le_mul_right (m + 1) hT
    linarith only [hu, Nat.zero_le (n * m)]
  have hu := circleSum_pow_le (l := L) (N := T * (m + 1)) (N' := q * T * (m + 1))
    (M := sides L (R * (m + 1))) (stepTime_pos b m).le (stepTime_lt_one hb m)
    (K := k) (by unfold k; positivity) (q := q) (by ring) hq (fun i ↦ by
      cases i with
      | none =>
        have : R ≤ T := (show R ≤ 2 * n * (R + 1) by nlinarith).trans hT
        exact Nat.mul_le_mul_right _ this
      | some _ => exact le_rfl) hU hx he n ht
      (le_trans (Nat.mul_le_mul_left 2
        (show 1 ≤ n * (R * (m + 1) + 1) from Nat.mul_pos hn (Nat.succ_pos _))) ht)
  have hw : stepTime b m ^ (T * (m + 1)) = Real.exp (-(2 * b * T)) := by
    rw [stepTime, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  have hk : ((T * (m + 1) : ℕ) : ℝ) * k = a * T := by
    unfold k
    push_cast
    field_simp
  rw [hw, mul_assoc (2 * (L : ℝ) ^ 2), hk] at hu
  simp only [stepTrace, signedCircleSum_one, mul_pow, ← pow_mul,
    show T * (m + 1) * q = q * T * (m + 1) by ring]
  refine (mul_le_mul_of_nonneg_left hu (pow_nonneg (stepFactor_pos (l := L) k).le _)).trans_eq ?_
  have hc : (L : ℝ) ^ 2 * Real.exp (-(2 * b * T)) + 2 * L ^ 2 * (a * T) * (1 / 2) ^ n =
      L ^ 2 * (Real.exp (-(2 * b * T)) + 2 * a * T * (1 / 2) ^ n) := by ring
  rw [hc, mul_left_comm]

end LGT.Ising.Boundary

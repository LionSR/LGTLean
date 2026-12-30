/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Adaptive
import LGTLean.Net.SpectralFlow.Dyadic

/-!
# Counting positions in the dyadic array

For buffers bounded by `R + S 2^n` at level `n`, the cost per symmetry is at most
`1 + d + 2R + S l` at height `l`. In particular the largest buffer is paid only once.
The loss is exponentially small in the number of array positions divided by this cost.

This belongs with the circuit preparation bounds in QICLean once their interface settles.
-/

open SpectralFilter

noncomputable section

namespace ManyBody.SpectralFlow

variable {D : ℕ → ℕ} {l d L : ℕ} {R S : ℝ} {r : ℕ → ℕ}

theorem pow_le_dyadicWidth (D : ℕ → ℕ) (l : ℕ) : 2 ^ l ≤ dyadicWidth D l := by
  induction l with
  | zero => simp [dyadicWidth]
  | succ l ih => rw [dyadicWidth, pow_succ]; omega

theorem le_dyadicWidth (D : ℕ → ℕ) {n l : ℕ} (hn : n < l) : D n ≤ dyadicWidth D l := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [dyadicWidth]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with he | h
    · rw [he]
      omega
    have := ih h
    omega

theorem dyadicWidth_le (hR : 0 ≤ R) (hr : ∀ n, (r n : ℝ) ≤ R + S * 2 ^ n) (d l : ℕ) :
    (dyadicWidth (fun n ↦ d + 2 * r n) l : ℝ) ≤ 2 ^ l * (1 + d + 2 * R + S * l) := by
  suffices (dyadicWidth (fun n ↦ d + 2 * r n) l : ℝ) + d + 2 * R ≤
      2 ^ l * (1 + d + 2 * R + S * l) from le_trans (by linarith [Nat.cast_nonneg (α := ℝ) d]) this
  induction l with
  | zero =>
    simp only [dyadicWidth, Nat.cast_one, pow_zero, Nat.cast_zero, mul_zero, add_zero,
      one_mul, le_refl]
  | succ l ih =>
    rw [dyadicWidth, pow_succ]
    push_cast
    linarith [hr l, Nat.cast_nonneg (α := ℝ) d]

private theorem maximal_height (D : ℕ → ℕ) (hL : 2 ≤ L) :
    ∃ l, 2 * dyadicWidth D l ≤ L ∧ L < 2 * dyadicWidth D (l + 1) := by
  have hex : ∃ n, L < 2 * dyadicWidth D (n + 1) := by
    refine ⟨L, ?_⟩
    have := (Nat.lt_two_pow_self (n := L + 1)).trans_le (pow_le_dyadicWidth D _)
    omega
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases h : Nat.find hex with
  | zero => simpa [dyadicWidth] using hL
  | succ n => exact le_of_not_gt (Nat.find_min hex (by omega : n < Nat.find hex))

private theorem height_le (hL : 2 * dyadicWidth D l ≤ L) :
    ((l + 1 : ℕ) : ℝ) ≤ 2 * logScale L := by
  have h1 : 2 ^ (l + 1) ≤ L := by
    have := pow_le_dyadicWidth D l
    rw [pow_succ]
    omega
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  have h3 := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ (l + 1))
    ((show (2 : ℝ) ^ (l + 1) ≤ L by exact_mod_cast h1).trans (le_add_of_nonneg_left zero_le_one))
  rw [Real.log_pow] at h3
  unfold logScale
  linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (l + 1))]

/-- Effective cost per symmetry. -/
def siteCost (L d : ℕ) (R S : ℝ) := 1 + (d : ℝ) + 2 * R + 2 * S * logScale L

theorem siteCost_pos (L d : ℕ) (hR : 0 ≤ R) (hS : 0 ≤ S) : 0 < siteCost L d R S := by
  have := logScale_pos (Nat.cast_nonneg L)
  unfold siteCost
  positivity

/-- **Packing at all scales with an explicit fidelity loss.** -/
theorem exists_dyadic_packing (hL : 2 ≤ L) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hr : ∀ n, (r n : ℝ) ≤ R + S * 2 ^ n) (d : ℕ) :
    ∃ l, 2 * dyadicWidth (fun n ↦ d + 2 * r n) l ≤ L ∧
      (∀ n < l, r n ≤ L) ∧ dyadicLoss l ≤ Real.exp (-(L / (80 * siteCost L d R S))) := by
  let D := fun n ↦ d + 2 * r n
  obtain ⟨l, h1, h2⟩ := maximal_height D hL
  refine ⟨l, h1, fun n hn ↦ ?_, ?_⟩
  · have h := le_dyadicWidth D hn
    dsimp [D] at h h1
    omega
  have h3 : (dyadicWidth D (l + 1) : ℝ) ≤ (2 : ℝ) ^ (l + 1) * siteCost L d R S := by
    refine (dyadicWidth_le hR hr d (l + 1)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold siteCost
    linarith [mul_le_mul_of_nonneg_left (height_le h1) hS]
  have h4 : (L : ℝ) < 2 * dyadicWidth D (l + 1) := by exact_mod_cast h2
  have h5 := siteCost_pos L d hR hS
  rw [pow_succ] at h3
  refine (mul_le_of_le_one_left (Real.exp_pos _).le (by norm_num : (19 : ℝ) / 20 ≤ 1)).trans ?_
  rw [Real.exp_le_exp, neg_le_neg_iff, div_le_iff₀ (by positivity)]
  linarith

end ManyBody.SpectralFlow

end

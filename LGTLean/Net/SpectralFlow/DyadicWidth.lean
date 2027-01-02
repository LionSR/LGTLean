/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Adaptive
import LGTLean.Net.SpectralFlow.Dyadic

/-!
# The size of a hierarchy of separations

The hierarchy of level `l` with the separations `D n` has the width `dyadicWidth D l`, defined by
`w(0) = 1`, `w(n + 1) = 2 w(n) + D n`, and contains `2 ^ l` elements. The associated bound on a
squared overlap is `dyadicLoss l = (19 / 20) exp (-2 ^ l / 20)`.

Let `D n = d + 2 r_n` with `r_n ≤ R + S 2 ^ n`, `R, S ≥ 0`. Then `w(l) ≤ 2 ^ l (1 + d + 2 R + S l)`.
Consequently for every `L ≥ 2` there is a level `l` with `2 w(l) ≤ L` and

    dyadicLoss l ≤ exp (-L / (80 (1 + d + 2 R + 2 S (1 + log (1 + L))))).

So the bound is exponential in `L` divided by the cost of one element, `siteCost L d R S`.

## Main definitions

* `ManyBody.SpectralFlow.siteCost`: the number `1 + d + 2 R + 2 S (1 + log (1 + L))`.

## Main results

* `ManyBody.SpectralFlow.dyadicWidth_le`: the bound on the width.
* `ManyBody.SpectralFlow.exists_dyadic_packing`: the choice of the level for a given length.
-/

open SpectralFilter

noncomputable section

namespace ManyBody.SpectralFlow

variable {D : ℕ → ℕ} {l d L : ℕ} {R S : ℝ} {r : ℕ → ℕ}

/-- The hierarchy of level `l` has width at least `2 ^ l`. -/
theorem pow_le_dyadicWidth (D : ℕ → ℕ) (l : ℕ) : 2 ^ l ≤ dyadicWidth D l := by
  induction l with
  | zero => simp [dyadicWidth]
  | succ l ih => rw [dyadicWidth, pow_succ]; omega

/-- Every separation below level `l` is at most the width of level `l`. -/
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

/-- If `r n ≤ R + S 2 ^ n` with `R ≥ 0`, the hierarchy with the separations `d + 2 r n` has width at
most `2 ^ l (1 + d + 2 R + S l)`. -/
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

/-- The length `1 + d + 2 R + 2 S (1 + log (1 + L))` used per element of the hierarchy. -/
def siteCost (L d : ℕ) (R S : ℝ) := 1 + (d : ℝ) + 2 * R + 2 * S * logScale L

theorem siteCost_pos (L d : ℕ) (hR : 0 ≤ R) (hS : 0 ≤ S) : 0 < siteCost L d R S := by
  have := logScale_pos (Nat.cast_nonneg L)
  unfold siteCost
  positivity

/-- **A hierarchy that fits into a given length.** Let `L ≥ 2`, `R, S ≥ 0` and `r n ≤ R + S 2 ^ n`.
There is a level `l` such that twice the width of the hierarchy with the separations `d + 2 r n` is
at most `L`, `r n ≤ L` for `n < l`, and `dyadicLoss l ≤ exp (-L / (80 · siteCost L d R S))`. -/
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

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.DyadicBuffer

/-!
# Dyadic amplification with logarithmic squared packing cost

A polynomial prefactor of *any fixed degree* in the filter index gives a loss
exponential in `L / (d + O(log(L)^2))` for exact correlation range `d`. The leading
quadratic logarithm is independent of the size of the constant prefactor. The finite
estimates have no size cutoff other than `2 ≤ L`.

This belongs with the circuit preparation bounds in QICLean once their interface settles.
-/

open SpectralFilter

noncomputable section

namespace ManyBody.SpectralFlow

variable {L k : ℕ} {K a A : ℝ}

/-- Additive allowance on the correlation length from the dyadic buffers. -/
def packingOffset (K a : ℝ) (k L : ℕ) : ℝ :=
  3 + 2 * joinScale a L * (joinLog K k L + logScale L / 10)

theorem packingOffset_pos (hK : 0 ≤ K) (ha : 0 < a) (k L : ℕ) :
    0 < packingOffset K a k L := by
  have := logScale_pos (Nat.cast_nonneg L)
  have := joinScale_pos ha L
  have := joinLog_nonneg hK k L
  unfold packingOffset
  positivity

/-- **Dyadic packing at the optimized scale.** The level-dependent bounds are uniform
over all regions at that separation. -/
theorem exists_dyadic_scale (hK : 0 ≤ K) (ha : 0 < a) (hL : 2 ≤ L)
    (hA : A ≤ Real.exp K * (adaptiveIndex L : ℝ) ^ k) (d : ℕ) :
    ∃ (l : ℕ) (r : ℕ → ℕ), 2 * dyadicWidth (fun n ↦ d + 2 * r n) l ≤ L ∧
      (∀ n < l, A * L ^ 2 * Real.exp (-(a / adaptiveIndex L *
        (r n : ℝ) ^ kernelExponent (adaptiveIndex L))) ≤ dyadicError n) ∧
      dyadicLoss l ≤ Real.exp (-(L / (80 * (d + packingOffset K a k L)))) := by
  let R := 1 + joinScale a L * joinLog K k L
  let S := joinScale a L / 10
  have hJ := joinScale_pos ha L
  have hv := joinLog_nonneg hK k L
  have hR : 0 ≤ R := by unfold R; positivity
  have hS : 0 ≤ S := by unfold S; positivity
  obtain ⟨l, h1, h2, h3⟩ := exists_dyadic_packing hL hR hS (joinRadius_le hK ha k L) d
  refine ⟨l, joinRadius K a k L, h1, fun n hn ↦
    joinRadius_spec hK ha (by omega) hA (h2 n hn), h3.trans_eq ?_⟩
  rw [show siteCost L d R S = d + packingOffset K a k L by
    unfold siteCost R S packingOffset; ring]

/-- Coarser coefficient if a pure quadratic in `logScale` is preferred. -/
def packingScale (K a : ℝ) (k : ℕ) : ℝ :=
  2 * (Real.exp 1 / a) * (K + Real.log 25 + (k + 2 : ℝ) + 1 / 10)

/-- The offset can be absorbed by an arbitrarily small fraction of the volume, with an
explicit intercept. -/
theorem packingOffset_le (hK : 0 ≤ K) (ha : 0 < a) {b : ℝ} (hb : 0 < b) (k L : ℕ) :
    packingOffset K a k L ≤ 3 + logCost (packingScale K a k) b 2 + b * L := by
  have h1 := one_le_logScale (Nat.cast_nonneg L)
  have h2 := logScale_pos (Nat.cast_nonneg L)
  have h3 := Real.log_pos (by norm_num : (1 : ℝ) < 25)
  have h4 : 0 ≤ packingScale K a k := by unfold packingScale; positivity
  have h5 : joinLog K k L + logScale L / 10 ≤
      (K + Real.log 25 + (k + 2 : ℝ) + 1 / 10) * logScale L := by
    unfold joinLog
    linarith [le_mul_of_one_le_right (add_nonneg hK h3.le) h1]
  rw [packingOffset, add_assoc]
  refine add_le_add le_rfl (le_trans ?_ (logScale_pow_le h4 hb 2 (Nat.cast_nonneg L)))
  refine (mul_le_mul_of_nonneg_left h5
    (mul_nonneg (by norm_num) (joinScale_pos ha L).le)).trans_eq ?_
  unfold joinScale packingScale
  ring

end ManyBody.SpectralFlow

end

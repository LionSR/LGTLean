/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.DyadicBuffer

/-!
# The bound obtained from an optimal dyadic hierarchy

Put `p = adaptiveIndex L = ⌊log (1 + L)⌋ + 1`, and suppose that correlations at distance `d + 2 r`
are at most `A L ^ 2 exp (-(a / p) r ^ (p / (p + 1)))` with `A ≤ e^K p ^ k`, `K ≥ 0`, `a > 0`. For
every `L ≥ 2` there are a level `l` and distances `r n` such that the hierarchy of `2 ^ l`
symmetries with the separations `d + 2 r n` fits twice into the length `L`, the correlation error at
every level `n < l` is at most the allowed one, `dyadicError n`, and the resulting bound satisfies

    dyadicLoss l ≤ exp (-L / (80 (d + Δ))),    Δ = packingOffset K a k L.

The number `Δ` is of order `(log L) ^ 2` for fixed `K`, `a`, `k`. It is at most `b L` plus a
constant, for every `b > 0`.

## Main definitions

* `ManyBody.SpectralFlow.packingOffset`: the number `Δ`.

## Main results

* `ManyBody.SpectralFlow.exists_dyadic_scale`: the choice of the hierarchy.
* `ManyBody.SpectralFlow.packingOffset_le`: `Δ` grows slower than any multiple of `L`.
-/

open SpectralFilter

noncomputable section

namespace ManyBody.SpectralFlow

variable {L k : ℕ} {K a A : ℝ}

/-- The number `3 + 2 ℓ (K + log 25 + (k + 2) λ + λ / 10)` with `λ = 1 + log (1 + L)` and
`ℓ = (e / a) λ`. It is added to the correlation range `d` to account for the separations in the
hierarchy. -/
def packingOffset (K a : ℝ) (k L : ℕ) : ℝ :=
  3 + 2 * joinScale a L * (joinLog K k L + logScale L / 10)

theorem packingOffset_pos (hK : 0 ≤ K) (ha : 0 < a) (k L : ℕ) :
    0 < packingOffset K a k L := by
  have := logScale_pos (Nat.cast_nonneg L)
  have := joinScale_pos ha L
  have := joinLog_nonneg hK k L
  unfold packingOffset
  positivity

/-- **The optimal hierarchy.** Let `K ≥ 0`, `a > 0`, `L ≥ 2`, `p = adaptiveIndex L` and
`A ≤ e^K p ^ k`. There are a level `l` and distances `r n` such that twice the width of the
hierarchy with the separations `d + 2 r n` is at most `L`,
`A L ^ 2 exp (-(a / p) (r n) ^ (p / (p + 1))) ≤ dyadicError n` for `n < l`, and
`dyadicLoss l ≤ exp (-L / (80 (d + packingOffset K a k L)))`. -/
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

/-- A coefficient `c` with `packingOffset K a k L ≤ 3 + c (1 + log (1 + L)) ^ 2`. -/
def packingScale (K a : ℝ) (k : ℕ) : ℝ :=
  2 * (Real.exp 1 / a) * (K + Real.log 25 + (k + 2 : ℝ) + 1 / 10)

/-- For every `b > 0`, `packingOffset K a k L ≤ 3 + logCost (packingScale K a k) b 2 + b L`. -/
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

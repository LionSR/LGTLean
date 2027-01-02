/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.MatchingBounds
import LGTLean.Net.SpectralFlow.PolynomialPrecision

/-!
# The least gate diameter for polynomially small errors

The bounds on the preparation of a low-energy band of the abelian gauge model on the `L × L` torus
hold for gates of diameter at least `encodingDiameter s M ε L`, where `ε` is the error, `s > 0` the
bandwidth of the filter and `M ≥ 0` a bound on the couplings. Put `logScale x = 1 + log (1 + x)` and
`nearLinear x = x / logScale x`. If `ε ≥ δ / (1 + L) ^ k` with `δ > 0`, then

    encodingDiameter s M ε L ≤ diameterFactor s M δ k · logScale L · logScale (logScale L),

which is of order `log L log log L`. In particular, for every `ρ > 0` and all large `L` the least
diameter is at most `ρ L`, uniformly in these `ε`.

## Main definitions

* `LGT.AbelianFields.diameterFactor`: the constant in the bound.

## Main results

* `LGT.AbelianFields.encodingDiameter_poly`, `LGT.AbelianFields.encodingDiameter_sublinear`.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {s M ε δ ρ : ℝ} {L k : ℕ}

/-- The constant in `encodingDiameter_poly`, which depends on `s`, `M`, `δ` and `k`. -/
def diameterFactor (s M δ : ℝ) (k : ℕ) : ℝ :=
  max (1 + testRadius s M : ℝ)
    (44 * bufferFactor ((1 + 2 * circuitAmplitude 3 s 8 2 M) / δ)
      (adaptiveRate (rateBase s 8 2 M)) (k + 2))

/-- **The diameter for polynomially small errors.** For `s, δ > 0`, `M ≥ 0` and
`ε ≥ δ / (1 + L) ^ k`, `encodingDiameter s M ε L` is at most
`diameterFactor s M δ k · logScale L · logScale (logScale L)`. -/
theorem encodingDiameter_poly (hs : 0 < s) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hε : δ / (1 + L : ℝ) ^ k ≤ ε) :
    (encodingDiameter s M ε L : ℝ) ≤
      diameterFactor s M δ k * logScale L * logScale (logScale L) := by
  let A := circuitAmplitude 3 s 8 2 M
  have hA : 0 ≤ A := circuitAmplitude_nonneg _ hs (by norm_num) _ hM
  have he := lt_of_lt_of_le (by positivity) hε
  have hB : (1 + A * (2 * L ^ 2 : ℕ)) / ε ≤
      ((1 + 2 * A) / δ) * (1 + L : ℝ) ^ (k + 2) := by
    push_cast
    rw [pow_add, div_mul_eq_mul_div, div_le_div_iff₀ he hδ]
    have h : 1 + A * (2 * L ^ 2) ≤ (1 + 2 * A) * (1 + L : ℝ) ^ 2 := by
      nlinarith only [hA, Nat.cast_nonneg (α := ℝ) L, sq_nonneg (L : ℝ),
        mul_nonneg hA (Nat.cast_nonneg (α := ℝ) L)]
    refine (mul_le_mul h ((div_le_iff₀ (by positivity)).1 hε) hδ.le (by positivity)).trans_eq ?_
    ring
  have h := adaptiveBuffer_poly (adaptiveRate_pos (rateBase_pos hs 8 2 hM))
    (by positivity) he (Nat.cast_nonneg L) hB
  have hl := one_le_logScale (Nat.cast_nonneg (α := ℝ) L)
  have hl' := one_le_logScale (show 0 ≤ logScale L by positivity)
  unfold encodingDiameter diameterFactor
  push_cast
  refine le_trans (min_le_right ..) (max_le ?_ ?_)
  · apply le_trans (le_max_left ..)
    exact le_trans (le_mul_of_one_le_right (by positivity) hl)
      (le_mul_of_one_le_right (by positivity) hl')
  · refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 44)).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    gcongr
    exact le_max_right ..

/-- For `s, δ, ρ > 0` and `M ≥ 0` there is an `L₀` such that `encodingDiameter s M ε L ≤ ρ L` for
all `L ≥ L₀` and all `ε ≥ δ / (1 + L) ^ k`. -/
theorem encodingDiameter_sublinear (hs : 0 < s) (hM : 0 ≤ M) (hδ : 0 < δ)
    (k : ℕ) (hρ : 0 < ρ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ ε : ℝ, δ / (1 + L : ℝ) ^ k ≤ ε →
      (encodingDiameter s M ε L : ℝ) ≤ ρ * L := by
  obtain ⟨L₀, h0⟩ := log_product_sublinear
    (show 0 ≤ diameterFactor s M δ k by unfold diameterFactor; positivity) hρ
  exact ⟨L₀, fun L hL _ he ↦ (encodingDiameter_poly hs hM hδ he).trans (h0 L hL)⟩

end LGT.AbelianFields

end

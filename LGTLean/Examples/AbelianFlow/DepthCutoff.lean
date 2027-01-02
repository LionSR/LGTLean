/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Fidelity

/-!
# The additive term in the depth bound is negligible for large systems

On the `L × L` torus, `L ≥ 2`, a state without correlations beyond distance `d` whose squared
overlap with some unit vector of a low-energy band is at least `ε > 0` satisfies `L ≤ A (d + Δ)`
with `A = 80 log (|G| ^ 2 / ε)` and `Δ = depthOffset s M L`, which is of order `(log L) ^ 2`
(`LGT.AbelianFields.HasUniformCodeBounds.correlation_length`). To obtain `d > θ L` from this, we
show: if `A θ < 1`, then for all large `L` and all `0 ≤ d ≤ θ L`

    A (d + depthOffset s M L) < L.

So for `A > 0` every slope `θ < 1 / A` is a lower bound for `d / L` when `L` is large.

## Main results

* `LGT.AbelianFields.exists_depth_cutoff`: the statement above.
-/

open ManyBody.SpectralFlow SpectralFilter

noncomputable section

namespace LGT.AbelianFields

/-- Let `s > 0`, `M ≥ 0` and `A θ < 1`. There is an `L₀` such that `A (d + depthOffset s M L) < L`
for all `L ≥ L₀` and all real `d` with `0 ≤ d ≤ θ L`. -/
theorem exists_depth_cutoff {s M A θ : ℝ} (hs : 0 < s) (hM : 0 ≤ M) (hθ : A * θ < 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ d : ℝ, 0 ≤ d → d ≤ θ * L →
      A * (d + depthOffset s M L) < L := by
  rcases le_or_gt A 0 with hA | hA
  · refine ⟨1, fun L hL d hd _ ↦ ?_⟩
    have h := depthOffset_pos hs hM L
    exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hA (by positivity))
      (by exact_mod_cast show 0 < L by omega)
  let b := (1 - A * θ) / (2 * A)
  have hb : 0 < b := div_pos (sub_pos.mpr hθ) (by positivity)
  let K := torusScale s M
  let u := rateBase s 8 2 M / 2
  let C := 3 + logCost (packingScale K u 3) b 2
  have hK : 0 ≤ K := torusScale_nonneg hs hM
  have hu : 0 < u := half_pos (rateBase_pos hs 8 2 hM)
  obtain ⟨L₀, h0⟩ := exists_nat_gt (C / b)
  refine ⟨L₀, fun L hL d _ hd ↦ ?_⟩
  have h1 : C < b * L := by
    rw [mul_comm]
    exact (div_lt_iff₀ hb).1 (h0.trans_le (Nat.cast_le.2 hL))
  have h2 : depthOffset s M L ≤ C + b * L := packingOffset_le hK hu hb 3 L
  refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left
    (add_lt_add_of_le_of_lt hd (h2.trans_lt (add_lt_add_left h1 _))) hA) ?_
  unfold b
  field_simp
  ring

end LGT.AbelianFields

end

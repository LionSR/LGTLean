/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.ChannelScale
import LGTLean.Net.SpectralFlow.PolynomialPrecision

/-!
# The width of the readout cross is of order `log L log log L`

The depth bounds for noisy preparations of states of a band
(`LGT.AbelianFields.HasUniformCodeBounds.minimum_reach`) contain the width `gridWidth s M L` of a
thick cross on which the band can be decoded with the error `1 / (4 (1 + L) ^ 2)`. Here `s > 0` is
the bandwidth of the filter, and `M ≥ 0` bounds the couplings. With `logScale x = 1 + log (1 + x)`
and `nearLinear x = x / logScale x`,

    gridWidth s M L + 1 ≤ gridFactor s M · logScale L · logScale (logScale L),

which is of order `log L log log L`. Consequently the width is smaller than any fixed multiple of
`L` for large `L`. Hence, if `2 θ < 1 - √(1 - F)`, then for all large `L` and every `n`,

    ⌊(1 - √(1 - F)) L⌋ ≤ 2 n + gridWidth s M L    implies    θ L < n.

In the applications `n` is the product of the depth and the diameter of the gates.

## Main definitions

* `LGT.AbelianFields.gridFactor`: the constant in the first bound.

## Main results

* `LGT.AbelianFields.gridWidth_le`, `LGT.AbelianFields.gridWidth_sublinear`,
  `LGT.AbelianFields.exists_reach_cutoff`.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open ManyBody.Visibility ManyBody.Visibility.Dilation QuantumCircuit

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W Y : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))}
  {g M ε s F : ℝ} {r n d t a : ℕ}
  {Γ : QuantumCircuit.Geometry (TorusLink L L)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => TorusLink L L
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝓚" => EuclideanSpace ℂ (TorusLink L L → G)

/-- The constant in the bound of `gridWidth s M L`, which depends only on `s` and `M`. -/
def gridFactor (s M : ℝ) :=
  2 * bufferFactor (4 * flowAmplitude s M) (flowRate s M) 3

theorem gridFactor_pos (hs : 0 < s) (hM : 0 ≤ M) :
    0 < gridFactor s M :=
  mul_pos (by norm_num) (bufferFactor_pos (flowRate_pos hs hM) ..)

/-- For `s > 0`, `M ≥ 0` and `L ≥ 1`,
`gridWidth s M L + 1 ≤ gridFactor s M · logScale L · logScale (logScale L)`. -/
theorem gridWidth_le (hs : 0 < s) (hM : 0 ≤ M) (L : ℕ) [NeZero L] :
    gridWidth s M L + 1 ≤ gridFactor s M * logScale L * logScale (logScale L) := by
  have hl := NeZero.pos L
  have ha := flowAmplitude_pos s M
  have he : flowAmplitude s M * L / gridError L ≤
      (4 * flowAmplitude s M) * (1 + (L : ℝ)) ^ 3 := by
    unfold gridError
    rw [one_div, div_inv_eq_mul, pow_succ]
    have hu := Nat.cast_nonneg (α := ℝ) L
    nlinarith only [mul_pos ha (sq_pos_of_pos (show 0 < 1 + (L : ℝ) by positivity))]
  have h := adaptiveBuffer_poly (flowRate_pos hs hM) (by positivity) (gridError_pos L)
    (Nat.cast_nonneg L) he
  have hr := flowBuffer_pos s M (gridError L) L
  rw [gridWidth, bufferWidth, Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel,
    Nat.cast_mul, Nat.cast_ofNat, gridFactor, mul_assoc, mul_assoc]
  simpa only [mul_assoc, flowBuffer] using mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)

/-- For `s, η > 0` and `M ≥ 0`, `gridWidth s M L + 1 ≤ η L` for all sufficiently large `L`. -/
theorem gridWidth_sublinear (hs : 0 < s) (hM : 0 ≤ M) {η : ℝ} (hη : 0 < η) :
    ∃ L₀ : ℕ, ∀ L : ℕ, ∀ [NeZero L], L₀ ≤ L → gridWidth s M L + 1 ≤ η * L := by
  obtain ⟨L₀, h⟩ := log_product_sublinear (gridFactor_pos hs hM).le hη
  exact ⟨L₀, fun L _ hL ↦ (gridWidth_le hs hM L).trans (h L hL)⟩

variable {θ : ℝ}

/-- Let `s > 0`, `M ≥ 0` and `2 θ < 1 - √(1 - F)`. There is an `L₀` such that for all `L ≥ L₀` and
all natural `n`, the inequality `required L F ≤ 2 n + gridWidth s M L` implies `θ L < n`. -/
theorem exists_reach_cutoff (hs : 0 < s) (hM : 0 ≤ M)
    (hθ : 2 * θ < 1 - Real.sqrt (1 - F)) :
    ∃ L₀ : ℕ, ∀ L : ℕ, ∀ [NeZero L], L₀ ≤ L →
      ∀ n : ℕ, required L F ≤ 2 * n + gridWidth s M L → θ * L < n := by
  obtain ⟨L₀, h⟩ := gridWidth_sublinear hs hM (sub_pos.2 hθ)
  refine ⟨L₀, fun L _ hL n hn ↦ ?_⟩
  have hl : (1 - Real.sqrt (1 - F)) * L < (required L F : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hu := Nat.cast_le (α := ℝ) |>.2 hn
  push_cast at hu
  linarith only [hu, hl, h L hL]

end LGT.AbelianFields

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.AdaptiveOrder
import LGTLean.Examples.AbelianFlow.ReadoutSize

/-!
# Detection distance and readout of a band up to logarithmic factors

`HasUniformCodeBounds W g M` says that for every filter index `p ≥ 1` operators far from some cross
(a column and a row of links) are nearly scalar on `W`, states with short-range correlations have
small overlap with `W`, and `W` has a decoder on every region that contains a cross. The errors
decay in the relevant distance `r` like `exp (-(κ / (2 p)) r ^ (p / (p + 1)))`, with `κ` depending
only on `g` and `M`. Every `W` with `HasDressedCode W a b J h g M` has this property.
`ScalarCompression W O ε` means that there is a number `z` with `|⟨x, O y⟩ - z ⟨x, y⟩| ≤ ε ‖x‖ ‖y‖`
for all `x, y ∈ W`. `HasDecoder X (G × G) W K ε` means that operators supported in `K` define an
isometry that maps every unit vector of `W` to a state of a register of dimension `|G| ^ 2` times
one fixed residual state, up to an error `ε` in norm.

Let `HasUniformCodeBounds W g M`, and let `r = flowBuffer (g / 4) M ε L`, the distance from which on
the error bound `L · flowError (g / 4) M r` is at most `ε`. It satisfies
`r ≤ 1 + 4 x (1 + log (1 + x))`, where `x` is a constant times `max 0 (log (C L / ε))`. For fixed
`ε` it is thus of order `log L log log L`.

* For `0 < ε < 1 / 2` the smallest number `d` of links supporting an operator `O`, `‖O‖ ≤ 1`, that
  violates `ScalarCompression W O ε` satisfies `c ε L < d ≤ 2 L (2 r - 1)`.
* For `ε > 0`, `W` has a decoder with the error `ε` on every thick cross of radius `r`, which has at
  most `4 L (2 r - 1)` links. Conversely every decoder with the error `ε` acts on at least
  `c (1 - 2 ε ^ 2) L` links, if `G` is nontrivial.

Here `c = 1 / codePrefactor 1 (g / 4) M`.

## Main results

* `LGT.AbelianFields.flowBuffer_le`: the bound of the radius.
* `LGT.AbelianFields.HasUniformCodeBounds.distance`: the detection distance.
* `LGT.AbelianFields.HasUniformCodeBounds.readout`: the decoders.
-/

open Matrix ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type*} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))} {g s M ε : ℝ} {r : ℕ}

/-- For `s > 0` and `M ≥ 0`, `flowBuffer s M ε L ≤ 1 + 4 x (1 + log (1 + x))` with
`x = max 0 (log (flowAmplitude s M · L / ε)) / flowRate s M`. -/
theorem flowBuffer_le (hs : 0 < s) (hM : 0 ≤ M) (ε : ℝ) (L : ℕ) :
    let x := max 0 (Real.log (flowAmplitude s M * L / ε)) / flowRate s M
    (flowBuffer s M ε L : ℝ) ≤ 1 + 4 * x * logScale x :=
  adaptiveBuffer_le _ _ (flowRate_pos hs hM)

namespace HasUniformCodeBounds

/-- On the strip of radius `r` about the column `x` there is an operator `O` with `‖O‖ ≤ 1` such
that `‖O v - w‖` is at most `L · flowError (g / 4) M r` for some orthogonal unit vectors
`v, w ∈ W`. -/
theorem strip (h : HasUniformCodeBounds W g M) (x : ZMod L) (r : ℕ) :
    ∃ O ∈ (linkNet G L).region (windingStrip x r), ‖O‖ ≤ 1 ∧
      ∃ v ∈ W, ∃ w ∈ W, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪w, v⟫_ℂ = 0 ∧
        ‖toEuclideanLin O v - w‖ ≤ L * flowError (g / 4) M r := by
  obtain ⟨O, hO, hn, v, hv, w, hw, hv1, hw1, ho, he⟩ :=
    (h.code _ (adaptiveIndex_pos r)).strip x r
  refine ⟨O, hO, hn, v, hv, w, hw, hv1, hw1, ho, he.trans ?_⟩
  rw [mul_right_comm, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (costs_le_flowError h.scale_pos h.coupling_nonneg (Nat.cast_nonneg r)).1 (Nat.cast_nonneg _)

/-- **Two-sided bound on the detection distance.** For `0 < ε < 1 / 2`, the smallest number `d` of
links supporting a contraction that is not scalar on `W` up to `ε` satisfies
`ε L / codePrefactor 1 (g / 4) M < d ≤ 2 L (2 r - 1)`, where `r = flowBuffer (g / 4) M ε L`. -/
theorem distance (h : HasUniformCodeBounds W g M) (hε : 0 < ε) (hε' : 2 * ε < 1) :
    let d := detectionDistance (fun _ : TorusLink L L ↦ G) W ε
    ε / codePrefactor 1 (g / 4) M * L < d ∧
      d ≤ (2 * flowBuffer (g / 4) M ε L - 1) * L * 2 := by
  let r := flowBuffer (g / 4) M ε L
  obtain ⟨O, hO, hn, v, hv, w, hw, hv1, hw1, ho, he⟩ := h.strip 0 r
  have h1 := flowBuffer_spec h.scale_pos h.coupling_nonneg hε (L := L) le_rfl
  have h2 : (windingStrip (0 : ZMod L) r).card ∈ failureSizes (fun _ : TorusLink L L ↦ G) W ε :=
    ⟨_, rfl, O, hO, hn, not_scalarCompression_of_transition hv hw hv1 hw1 ho (he.trans h1)
      (by linarith)⟩
  exact ⟨((h.code 1 le_rfl).distance hε hε').1,
    (Nat.sInf_le h2).trans (card_windingStrip_le ..)⟩

/-- For `r ≥ 1`, `W` has a decoder on every thick cross of radius `r` with the error
`L · flowError (g / 4) M r`. -/
theorem thin (h : HasUniformCodeBounds W g M) (z : ZMod L × ZMod L) (hr : 1 ≤ r) :
    HasDecoder (fun _ ↦ G) (G × G) W (thickCross z r) (L * flowError (g / 4) M r) := by
  have hp := adaptiveIndex_pos r
  have hd := decoderCost_nonneg h.scale_pos h.coupling_nonneg
  have ha := rate_pos hp h.scale_pos 8 2 h.coupling_nonneg
  have hα := kernelExponent_pos hp
  have hw := weightMass_pos (by norm_num : (0 : ℝ) < 8) 2 (half_pos ha) hα
  refine ((h.decoder _ hp).thin hd ha hα z hr).mono (Finset.Subset.refl _) ?_ ?_
  · unfold recoveryCost
    positivity
  rw [mul_right_comm, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (costs_le_flowError h.scale_pos h.coupling_nonneg (Nat.cast_nonneg r)).2 (Nat.cast_nonneg _)

/-- **Decoders on thick crosses, and a lower bound for all decoders.** Let `G` be nontrivial,
`ε > 0` and `r = flowBuffer (g / 4) M ε L`. On every thick cross of radius `r`, which has at most
`4 L (2 r - 1)` links, `W` has a decoder with the error `ε`. Every set `K` of links on which `W` has
a decoder with the error `ε` satisfies `(1 - 2 ε ^ 2) L ≤ codePrefactor 1 (g / 4) M · |K|`. -/
theorem readout [Nontrivial G] (h : HasUniformCodeBounds W g M) (hε : 0 < ε) :
    (∀ z : ZMod L × ZMod L, ∃ K : Finset (TorusLink L L),
      K = thickCross z (flowBuffer (g / 4) M ε L) ∧
      K.card ≤ 4 * L * (2 * flowBuffer (g / 4) M ε L - 1) ∧
      HasDecoder (fun _ ↦ G) (G × G) W K ε) ∧
    ∀ K : Finset (TorusLink L L), HasDecoder (fun _ ↦ G) (G × G) W K ε →
      (1 - 2 * ε ^ 2) * L ≤ codePrefactor 1 (g / 4) M * K.card := by
  refine ⟨fun z ↦ ⟨_, rfl, card_thickCross_le .., ?_⟩, (h.readout_size le_rfl hε).2⟩
  exact (h.thin z (flowBuffer_pos ..)).mono (Finset.Subset.refl _)
    (mul_nonneg (Nat.cast_nonneg _) (flowError_pos ..).le)
    (flowBuffer_spec h.scale_pos h.coupling_nonneg hε le_rfl)

end HasUniformCodeBounds

end LGT.AbelianFields

end

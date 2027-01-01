/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.AdaptiveOrder
import LGTLean.Examples.AbelianFlow.ReadoutSize

/-!
# Detection distance and coherent readout within a logarithmic factor of linear

The same radius `flowBuffer` suffices to exhibit a logical transition and to recover
the whole code coherently. It is bounded by `1 + 4 x (1 + log(1+x))` for a logarithmic
error budget `x`. At fixed error both upper bounds are `O(L log L log log L)`.
-/

open Matrix ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type*} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))} {g s M ε : ℝ} {r : ℕ}

/-- Finite bound on the common radius, down to volume one. -/
theorem flowBuffer_le (hs : 0 < s) (hM : 0 ≤ M) (ε : ℝ) (L : ℕ) :
    let x := max 0 (Real.log (flowAmplitude s M * L / ε)) / flowRate s M
    (flowBuffer s M ε L : ℝ) ≤ 1 + 4 * x * logScale x :=
  adaptiveBuffer_le _ _ (flowRate_pos hs hM)

namespace HasUniformCodeBounds

/-- A supported contraction interchanges two orthogonal states in one direction, up to
the stated full vector norm error. -/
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

/-- **Two-sided distance estimate**, uniform over all supports in the lower bound. -/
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

/-- Coherent readout on every sufficiently thick winding cross. -/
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

/-- **Coherent decoding within a double logarithmic correction to the strip width.**
The lower bound applies to arbitrary shapes. -/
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

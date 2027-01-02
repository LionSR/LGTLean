/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.VisibleCross
import LGTLean.Net.Visibility.Dilation.Decoding
import LGTLean.Net.Visibility.Dilation.Square

/-!
# Dimension-free nonadaptive depth bounds for the dressed band

One family of approximate coherent decoders controls arbitrary
finite registers, general noisy gates, and any target inside the band.
All costs are finite-size and uniform over the order of the group.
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

/-- Total transverse width, including the central readout line. -/
def bufferWidth (s M ε : ℝ) (L : ℕ) := 2 * flowBuffer s M ε L - 1

namespace HasUniformCodeBounds

theorem rank_gt_one (H : HasUniformCodeBounds W g M) : 1 < Module.finrank ℂ W := by
  obtain ⟨_, _, _, _, hv, _, hw, nv, nw, ho, _⟩ := H.strip 0 0
  exact rank_of_pair hw hv nw nv ho

theorem channel (H : HasUniformCodeBounds W g M)
    (hY : Y ≤ W) (hf : Achieves Γ 𝕏 Y F d) (hε : 0 < ε)
    (hc : Coverage Γ (fun z ↦ thickCross z (flowBuffer (g / 4) M ε L)) d ((L - n) ^ 2)) :
    Constraint L n (F - 4 * ε) := by
  refine hf.square H.rank_gt_one hY (by simp [sq]) hc (by positivity) fun z ↦
    Private.of_decoder (ι := G × G) ?_ hε.le
  refine (H.thin z (flowBuffer_pos ..)).mono (Subset.refl _) ?_
    (flowBuffer_spec H.scale_pos H.coupling_nonneg hε le_rfl)
  exact mul_nonneg (Nat.cast_nonneg _) (flowError_pos ..).le

/-- A fan bound even for gates connecting arbitrary distant links. -/
theorem channel_arity (H : HasUniformCodeBounds W g M)
    (hY : Y ≤ W) (hf : Achieves Γ 𝕏 Y F d) (h : Fan Γ a) (hε : 0 < ε) :
    Constraint L (a ^ d * bufferWidth (g / 4) M ε L) (F - 4 * ε) :=
  H.channel hY hf hε (fan_cover h ..)

/-- A range bound even when there is no limit on arity. -/
theorem channel_range (H : HasUniformCodeBounds W g M)
    (hY : Y ≤ W) (hf : Achieves Γ 𝕏 Y F d) (h : RangeBound Γ (linkGeometry L) t)
    (hε : 0 < ε) :
    Constraint L (2 * (t * d) + bufferWidth (g / 4) M ε L) (F - 4 * ε) :=
  H.channel hY hf hε (range_cover h ..)

end HasUniformCodeBounds

end LGT.AbelianFields

end

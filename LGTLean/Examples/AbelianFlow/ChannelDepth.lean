/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.VisibleCross
import LGTLean.Net.Visibility.Dilation.Decoding
import LGTLean.Net.Visibility.Dilation.Square

/-!
# Lower bounds on the depth of nonadaptive noisy preparations

`HasUniformCodeBounds W g M` says that for every filter index `p ≥ 1` operators far from some cross
(a column and a row of links) are nearly scalar on `W`, states with short-range correlations have
small overlap with `W`, and `W` has a decoder on every region that contains a cross. The errors
decay in the relevant distance `r` like `exp (-(κ / (2 p)) r ^ (p / (p + 1)))`, with `κ` depending
only on `g` and `M`. Every `W` with `HasDressedCode W a b J h g M` has this property.
`Achieves Γ X Y F d` means that some nonadaptive protocol of depth at most `d` with gates in `Γ`,
that is, a circuit of trace preserving local maps in which no gate depends on an earlier outcome,
maps some normalized mixture of product states to a state of weight at least `F` in `Y`. The sites
may carry additional registers of any finite dimension. `Fan Γ a` means that every gate acts on at
most `a` sites, and `RangeBound Γ g t` that every gate has diameter at most `t`; gates without cost
act on a single site, or on sites at distance zero, respectively.

Let `HasUniformCodeBounds W g M`, let `Y ⊆ W`, and suppose `Achieves Γ X Y F d`, where `X` is the
system of the links of the `L × L` torus. Let `ε > 0` and let `w = bufferWidth (g / 4) M ε L` be the
width `2 r - 1` of a thick cross on which `W` has a decoder with the error `ε`. Then

    (L - m) ^ 2 ≤ L ^ 2 (1 - (F - 4 ε)),

with `m = a ^ d w` if every gate acts on at most `a` sites, and with `m = 2 t d + w` if every gate
has diameter at most `t` (`Constraint L m (F - 4 ε)`). The difference `L - m` is cut off at zero.
The bounds do not depend on `|G|` or on the dimensions of the additional registers.

For the proof, a decoder on a thick cross shows that the local state on this cross determines the
register of the two windings. Every input site influences only some of the crosses.

## Main definitions

* `LGT.AbelianFields.bufferWidth`: the width `w`.

## Main results

* `LGT.AbelianFields.HasUniformCodeBounds.channel_arity`,
  `LGT.AbelianFields.HasUniformCodeBounds.channel_range`: the two bounds.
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

/-- The width `2 r - 1` of a thick cross of radius `r = flowBuffer s M ε L`. -/
def bufferWidth (s M ε : ℝ) (L : ℕ) := 2 * flowBuffer s M ε L - 1

namespace HasUniformCodeBounds

/-- The subspace `W` has dimension at least two. -/
theorem rank_gt_one (H : HasUniformCodeBounds W g M) : 1 < Module.finrank ℂ W := by
  obtain ⟨_, _, _, _, hv, _, hw, nv, nw, ho, _⟩ := H.strip 0 0
  exact rank_of_pair hw hv nw nv ho

/-- Let `Y ⊆ W`, `Achieves Γ X Y F d` and `ε > 0`. If, for every circuit of depth at most `d` and
every input site, at least `(L - n) ^ 2` of the thick crosses of radius `flowBuffer (g / 4) M ε L`
are disjoint from its light cone, then `(L - n) ^ 2 ≤ L ^ 2 (1 - (F - 4 ε))`. -/
theorem channel (H : HasUniformCodeBounds W g M)
    (hY : Y ≤ W) (hf : Achieves Γ 𝕏 Y F d) (hε : 0 < ε)
    (hc : Coverage Γ (fun z ↦ thickCross z (flowBuffer (g / 4) M ε L)) d ((L - n) ^ 2)) :
    Constraint L n (F - 4 * ε) := by
  refine hf.square H.rank_gt_one hY (by simp [sq]) hc (by positivity) fun z ↦
    Private.of_decoder (ι := G × G) ?_ hε.le
  refine (H.thin z (flowBuffer_pos ..)).mono (Subset.refl _) ?_
    (flowBuffer_spec H.scale_pos H.coupling_nonneg hε le_rfl)
  exact mul_nonneg (Nat.cast_nonneg _) (flowError_pos ..).le

/-- **Gates on at most `a` sites.** Let `Y ⊆ W`, `Achieves Γ X Y F d`, `Fan Γ a` and `ε > 0`. Then
`(L - m) ^ 2 ≤ L ^ 2 (1 - (F - 4 ε))` with `m = a ^ d · bufferWidth (g / 4) M ε L`. The gates may
connect distant links. -/
theorem channel_arity (H : HasUniformCodeBounds W g M)
    (hY : Y ≤ W) (hf : Achieves Γ 𝕏 Y F d) (h : Fan Γ a) (hε : 0 < ε) :
    Constraint L (a ^ d * bufferWidth (g / 4) M ε L) (F - 4 * ε) :=
  H.channel hY hf hε (fan_cover h ..)

/-- **Gates of diameter at most `t`.** Let `Y ⊆ W`, `Achieves Γ X Y F d`,
`RangeBound Γ (linkGeometry L) t` and `ε > 0`. Then `(L - m) ^ 2 ≤ L ^ 2 (1 - (F - 4 ε))` with
`m = 2 t d + bufferWidth (g / 4) M ε L`. The gates may act on any number of links. -/
theorem channel_range (H : HasUniformCodeBounds W g M)
    (hY : Y ≤ W) (hf : Achieves Γ 𝕏 Y F d) (h : RangeBound Γ (linkGeometry L) t)
    (hε : 0 < ε) :
    Constraint L (2 * (t * d) + bufferWidth (g / 4) M ε L) (F - 4 * ε) :=
  H.channel hY hf hε (range_cover h ..)

end HasUniformCodeBounds

end LGT.AbelianFields

end

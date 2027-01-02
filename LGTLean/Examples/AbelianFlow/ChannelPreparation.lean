/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.BufferScale
import LGTLean.Examples.AbelianFlow.ChannelCost

/-!
# The least depth of a preparation is proportional to `L / t`

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. `HasDressedCode W a b J h g M` means that `W` is the span of `|G| ^ 2` orthonormal
low-energy states of `twoFieldMatrix G L a b J h`, that along the whole ray `(t a, b, J, t h)`,
`0 < t ≤ 1`, the Hamiltonian has `|G| ^ 2` levels in some interval `[e, e + g / 4]` and all others
at least `e + g` (`HasRayGap` with `s = g / 4`), and that `|a| + |b| + |J| + |h| ≤ M`.
`HasUniformCodeBounds W g M` says that for every filter index `p ≥ 1` operators far from some cross
(a column and a row of links) are nearly scalar on `W`, states with short-range correlations have
small overlap with `W`, and `W` has a decoder on every region that contains a cross. The errors
decay in the relevant distance `r` like `exp (-(κ / (2 p)) r ^ (p / (p + 1)))`, with `κ` depending
only on `g` and `M`. Every `W` with `HasDressedCode W a b J h g M` has this property.

`Achieves Γ X Y F d` means that some nonadaptive protocol of depth at most `d` with gates in `Γ`,
that is, a circuit of trace preserving local maps in which no gate depends on an earlier outcome,
maps some normalized mixture of product states to a state of weight at least `F` in `Y`. The sites
may carry additional registers of any finite dimension. `Attains Γ X Y F d` is the same property
with a unitary circuit on the original sites.

Fix `g > 0`, `M ≥ 0`, a weight `f` and a number `θ` with `2 θ < 1 - √(1 - f)`. There is an `L₀` such
that for every `L ≥ L₀` the following holds for all finite groups `G` and all subspaces `Y ⊆ W`.

* If `HasUniformCodeBounds W g M`, and a nonadaptive protocol of depth `d` with gates of diameter at
  most `t` reaches a weight `F ≥ f` in `Y`, then `θ L < d t`.
* Let `HasDressedCode W a b J h g M`, `Y ≠ 0`, `f ≤ F < 1`, and let `t ≤ L` be at least
  `min L (44 · dressingRadius (g / 4) M (√(1 - F)) L)`. Then the least depths `d` of a nonadaptive
  protocol and `u` of a unitary circuit that reach the weight `F` in `Y` satisfy `θ L < d t`,
  `d ≤ u` and `u t ≤ 34 L`.

The number `L₀` depends only on `g`, `M`, `f` and `θ`. As `f → 1` the slope `θ` may approach
`1 / 2`.

## Main results

* `LGT.AbelianFields.exists_channel_cutoff`, `LGT.AbelianFields.exists_matching_channels`: the two
  statements.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open ManyBody.Visibility ManyBody.Visibility.Dilation QuantumCircuit

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {s g M θ f F : ℝ} {L t d : ℕ}

/-- **A lower bound for nonadaptive protocols.** Let `g > 0`, `M ≥ 0` and `2 θ < 1 - √(1 - f)`.
There is an `L₀` such that for all `L ≥ L₀`, every finite set `G` of values on the links, every `W`
with `HasUniformCodeBounds W g M` and every `Y ⊆ W`: if a nonadaptive protocol of depth at most `d`,
whose gates have diameter at most `t`, reaches a weight `F ≥ f` in `Y`, then `θ L < d t`. The number
of links on which a gate acts is not restricted. -/
theorem exists_channel_cutoff (hg : 0 < g) (hM : 0 ≤ M)
    (hθ : 2 * θ < 1 - Real.sqrt (1 - f)) :
    ∃ L₀ : ℕ, ∀ L : ℕ, ∀ [NeZero L], L₀ ≤ L →
      ∀ {G : Type} [Fintype G] [DecidableEq G]
        {W Y : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))}
        {Γ : QuantumCircuit.Geometry (TorusLink L L)} {F : ℝ} {t d : ℕ},
        HasUniformCodeBounds W g M → Y ≤ W → f ≤ F →
        Achieves Γ (fun _ ↦ G) Y F d → RangeBound Γ (linkGeometry L) t →
        θ * L < d * (t : ℝ) := by
  obtain ⟨L₀, h⟩ := exists_reach_cutoff (by positivity : 0 < g / 4) hM hθ
  refine ⟨L₀, fun L _ hL ↦ ?_⟩
  intro G _ _ W Y Γ F t d H hY hf ha hr
  rw [mul_comm (d : ℝ), ← Nat.cast_mul]
  exact h L hL _ ((required_mono hf).trans (H.minimum_reach hY ha hr))

/-- **Two-sided bounds for the least depths.** Let `g > 0`, `M ≥ 0` and `2 θ < 1 - √(1 - f)`. There
is an `L₀` such that for all `L ≥ L₀`, every finite abelian group `G`, every `W` with
`HasDressedCode W a b J h g M`, every subspace `0 ≠ Y ⊆ W`, every `f ≤ F < 1`, and every `t ≤ L`
with `t ≥ min L (44 · dressingRadius (g / 4) M (√(1 - F)) L)`: the least depth `d` of a nonadaptive
protocol and the least depth `u` of a unitary circuit, with gates of diameter at most `t`, that
reach the weight `F` in `Y` exist and satisfy `θ L < d t`, `d ≤ u` and `u t ≤ 34 L`. -/
theorem exists_matching_channels (hg : 0 < g) (hM : 0 ≤ M)
    (hθ : 2 * θ < 1 - Real.sqrt (1 - f)) :
    ∃ L₀ : ℕ, ∀ L : ℕ, ∀ [NeZero L], L₀ ≤ L →
      ∀ {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
        {W Y : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))}
        {a b J h F : ℝ} {t : ℕ}, HasDressedCode W a b J h g M → Y ≤ W → Y ≠ ⊥ →
        f ≤ F → F < 1 → min L (44 * dressingRadius (g / 4) M (Real.sqrt (1 - F)) L) ≤ t →
        t ≤ L →
        ∃ d u, IsLeast {k | Achieves (linkBlocks L t) (fun _ ↦ G) Y F k} d ∧
          IsLeast {k | Attains (linkBlocks L t) (fun _ ↦ G) Y F k} u ∧
          θ * L < d * (t : ℝ) ∧ d ≤ u ∧ u * t ≤ 34 * L := by
  obtain ⟨L₀, h⟩ := exists_channel_cutoff hg hM hθ
  refine ⟨L₀, fun L _ hL ↦ ?_⟩
  intro G _ _ _ W Y a b J j F t H hY hne hf hF ht ht'
  obtain ⟨d, u, hd, hu, _, he, hc⟩ := H.channel_depth hY hne hF ht ht'
  exact ⟨_, _, hd, hu, h L hL H.toHasUniformCodeBounds hY hf hd.1 (range_linkBlocks ..), he, hc⟩

end LGT.AbelianFields

end

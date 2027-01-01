/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.BufferScale
import LGTLean.Examples.AbelianFlow.ChannelCost

/-!
# Uniform channel-depth scaling throughout a gapped regime

The lower slope depends only on the requested weight. A common
volume cutoff works even if the finite abelian group varies with
volume, provided the band and coupling bounds are uniform.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open ManyBody.Visibility ManyBody.Visibility.Dilation QuantumCircuit

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {s g M θ f F : ℝ} {L t d : ℕ}

/-- **Asymptotic nonadaptive lower bound**, with no restriction
on gate arity. The upper endpoint for the slope tends to one half
as the requested weight tends to one. -/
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

/-- **Two-sided depth scaling for every nonempty target subspace.**
Use any diameter at least the stated simulation width, capped at
the full system diameter. The two optima separately allow noisy
channels and physical unitary gates. -/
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

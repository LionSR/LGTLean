/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PathVertices
import LGTLean.Gauge.WilsonLine

/-!
# Families of plaquettes listed in both orientations

The magnetic energy `Σ_□ (λ_□ Tr U_□ + h.c.)` of a lattice gauge theory can be written as a sum
`Σ_p β_p W(p)` over a list of closed paths that contains every plaquette in both orientations, with
complex conjugate couplings. This file defines this property of a list `plaq` of closed paths with
the couplings `β` in a gauge system `S` (`LGT.GaugeSystem`, `LGTLean/Gauge/System.lean`): an
involution `ρ` of the labels exchanges the two orientations.

## Main definitions

* `LGT.GaugeSystem.IsOrientationReversal`.
-/

namespace LGT

namespace GaugeSystem

/-- **The plaquettes are listed in both orientations**: `ρ` exchanges the orientations, with
conjugate couplings, the same vertices, and the Wilson loop of the reversed path. For links that are
not invertible the last condition concerns the Wilson loops of the given theory; a condition on the
holonomies of a group would not see `U U†` along a link that is passed back and forth. -/
structure IsOrientationReversal {𝕜 : Type*} [CommRing 𝕜] [Star 𝕜] {G : Type*} [Group G]
    {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*} [DecidableEq V] {Λ : Lattice V E}
    {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*} [∀ e, Ring (AL e)]
    [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra 𝕜 (AM v)] {𝒜 : Type*} [Ring 𝒜]
    [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜) {P : Type*} (plaq : P → Σ x : V, Λ.Path x x)
    (β : P → 𝕜) (ρ : P → P) : Prop where
  /-- Reversing the orientation twice changes nothing. -/
  involutive : Function.Involutive ρ
  /-- The two orientations have conjugate couplings. -/
  coupling : ∀ p, β (ρ p) = star (β p)
  /-- The two orientations have the same vertices. -/
  vertices : ∀ p, (plaq (ρ p)).2.vertices = (plaq p).2.vertices
  /-- The Wilson loop of the reversed plaquette is that of the reversed path. -/
  wilsonLoop : ∀ p, S.wilsonLoop (plaq (ρ p)).2 = S.wilsonLoop (plaq p).2.reverse

end GaugeSystem

end LGT

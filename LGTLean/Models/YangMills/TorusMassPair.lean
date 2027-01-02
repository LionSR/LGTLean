/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballProjections
import LGTLean.Reduction.BandComparison

/-!
# Vacuum and lightest state on a torus

On the torus `(ℤ/L)^D` let `H = a ∑_e E_e² + ∑_p (β tr U_p + h.c.)` act on the square-summable
functions of the labels of the links, for an eigenbasis of `E²` on one link (`IsLinkBasis`). The
gauge-invariant states form the subspace `invariantLinks b (hypercubicTorus L D)`.

`LGT.YangMills.IsLinkBasis.IsTorusMassPair L D a β r e Ω φ` says that `Ω` and `φ` are orthonormal
gauge-invariant eigenvectors of `H` with the energies `e` and `e + r`, and that `r` is the least
value of `⟨w, H w⟩ - e` over the normalized gauge-invariant vectors `w` in the domain of `H`
orthogonal to `Ω`. The two states are part of the statement, so that their behaviour under
symmetries can be discussed. The mass alone is `IsTorusMass` (`GlueballTorusMass.lean`).
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} {hD : Continuous D₀}
  {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  [IsProbabilityMeasure μ] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra D₀} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c)

/-- `Ω` and `φ` are normalized, orthogonal, gauge-invariant eigenvectors of `H` with the energies
`e` and `e + r`, and `r` is the least energy difference `⟨w, H w⟩ - e` of a normalized
gauge-invariant vector `w ⟂ Ω` in the domain of `H`. The condition `r > 0` is not included. -/
def IsLinkBasis.IsTorusMassPair (L D : ℕ) [NeZero L] (a : ℝ) (β : ℂ) (r e : ℝ)
    (Ω φ : ConfigL2 ((Fin D → ZMod L) × Fin D) κ) : Prop :=
  let V := ∑ p : PlaquetteIndex L D, hb.magneticOperator β (hypercubicSquares L D p).2.steps
  let d := fun y : (Fin D → ZMod L) × Fin D → κ ↦ ∑ e, a * ev (y e)
  let F := invariantLinks b (hypercubicTorus L D)
  Ω ∈ F ∧ φ ∈ F ∧ ‖Ω‖ = 1 ∧ ‖φ‖ = 1 ∧ ⟪Ω, φ⟫_ℂ = 0 ∧
    (∀ y, (d y : ℂ) * Ω y + V Ω y = e * Ω y) ∧
    (∀ y, (d y : ℂ) * φ y + V φ y = ((e + r : ℝ) : ℂ) * φ y) ∧
    IsLeast (PatternGap.IsIsolatedBand.excitationEnergies F d V Ω e) r

end LGT.YangMills

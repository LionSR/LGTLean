/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.TorusMassPair
import LGTLean.Reduction.BandSeparation

/-!
# Variational bounds above the physical mass

We use the original Hilbert space of the links. The energy bounds
`b₁`, `b₂` and `u` are measured from the excitation level `e`, which
includes the vacuum energy. The opposite symmetry sector is intersected
with the orthogonal complement of the vacuum.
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

variable (hb : IsLinkBasis μ hD hU T b ev o c)

/-- Bounds for a distinguished state `φ` in the orthogonal complement of
the vacuum, and a physical eigenstate testing the first of the bounds.
All variational quantifiers range over the operator domain. -/
def IsLinkBasis.HasTorusExcitationBounds (L D : ℕ) [NeZero L] (a : ℝ) (β : ℂ)
    (e : ℝ) (Ω φ : ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
    (U : ConfigL2 ((Fin D → ZMod L) × Fin D) κ →L[ℂ]
      ConfigL2 ((Fin D → ZMod L) × Fin D) κ) (s b₁ b₂ u : ℝ) : Prop :=
  let V := ∑ p : PlaquetteIndex L D, hb.magneticOperator β (hypercubicSquares L D p).2.steps
  let d := fun y : (Fin D → ZMod L) × Fin D → κ ↦ ∑ i, a * ev (y i)
  let F := invariantLinks b (hypercubicTorus L D)
  HasExcitationSeparation F d V U Ω φ s (e + b₁) (e + b₂) ∧
  (∀ w ∈ F, ⟪Ω, w⟫_ℂ = 0 → ∀ y : ConfigL2 ((Fin D → ZMod L) × Fin D) κ,
    (∀ x, y x = (d x : ℂ) * w x + V w x) → (⟪w, y⟫_ℂ).re ≤ e * ‖w‖ ^ 2 →
      w = ⟪φ, w⟫_ℂ • φ) ∧
  ∃ (e' : ℝ) (w : ConfigL2 ((Fin D → ZMod L) × Fin D) κ),
    e + b₁ ≤ e' ∧ e' ≤ e + u ∧ w ∈ F ∧ ‖w‖ = 1 ∧
      ⟪Ω, w⟫_ℂ = 0 ∧ ⟪φ, w⟫_ℂ = 0 ∧ ∀ x, (d x : ℂ) * w x + V w x = e' * w x

end LGT.YangMills

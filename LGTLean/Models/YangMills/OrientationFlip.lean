/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FieldConjugation
import LGTLean.Models.YangMills.GlueballDispersion
import LGTLean.Models.YangMills.OrientedGeometry

/-!
# Charge conjugation on the hopping matrix

For real plaquette coefficients the phase of the ground state cancels
in each matrix element. Thus simultaneous reversal is a symmetry of
the matrix even before identifying the vacuum phase.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {L D : ℕ}

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D₀ : G →* Matrix n n ℂ} [NeZero L]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D₀} {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D₀} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ hD hU T b ev o c}

variable {a θ K g : ℝ} {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 (TorusEdge L D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : OrientedIndex L D → ConfigL2 (TorusEdge L D) κ}
  {t : Matrix (OrientedIndex L D) (OrientedIndex L D) ℂ} {lam : (Fin D → ZMod L) → ℂ}

/-- The dual homomorphism exchanges the two orientations. -/
theorem IsLinkBasis.IsCovariantBand.flip {β : Directions D → ℂ}
    (h : hb.IsCovariantBand Prod.fst Prod.snd β a θ K g Ψ E Φ t lam)
    (hT : IsColourBasis T) (hinj : Function.Injective D₀)
    {σ : G →* G} (hc : Continuous σ) (hs : Function.Surjective σ)
    (hd : IsDualHom D₀ σ) (hβ : ∀ q, star (β q) = β q)
    (i j : OrientedIndex L D) :
    t (reverseOrientation L D i) (reverseOrientation L D j) = t i j := by
  have := isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ)
  obtain ⟨C, hC⟩ := hb.exists_isFieldConjugation hinj (hypercubicTorus L D) hc hs
  obtain ⟨-, -, -, -, ht⟩ := h.symmetry C (reverseOrientation L D)
    (hC.isEnergySymmetry hc hs hd hT a (fun p ↦ hβ p.2))
    (fun i w ↦ hC.loopOperator hc hs hd (i.1, i.2.1) i.2.2 w)
  exact ht i j

end LGT.YangMills

end

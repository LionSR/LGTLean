/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.TorusMassPair
import LGTLean.Reduction.ParityMatrix

/-!
# The bottoms of the two charge sectors on the torus

Measure both energies relative to the same vacuum. Excluding that vacuum
in both variational problems also covers the case in which it is even
and the odd excitation is the lighter one.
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

/-- The energy minima `r s` are attained on normalized physical
eigenvectors `φ s` with the prescribed parity. The lower minimum gives
the unrestricted mass, and both do in case of equality. -/
def IsLinkBasis.HasTorusChargeMinima (L D : ℕ) [NeZero L] (a : ℝ) (β : ℂ)
    (e : ℝ) (Ω : ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
    (U : ConfigL2 ((Fin D → ZMod L) × Fin D) κ →L[ℂ]
      ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
    (r : Bool → ℝ) (φ : Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ) : Prop :=
  let V := ∑ p : PlaquetteIndex L D, hb.magneticOperator β (hypercubicSquares L D p).2.steps
  let d := fun y : (Fin D → ZMod L) × Fin D → κ ↦ ∑ i, a * ev (y i)
  let F := invariantLinks b (hypercubicTorus L D)
  ∀ s, 0 < r s ∧ φ s ∈ F ∧ ‖φ s‖ = 1 ∧ ⟪Ω, φ s⟫_ℂ = 0 ∧
    U (φ s) = (bandSign s : ℂ) • φ s ∧
    (∀ y, (d y : ℂ) * φ s y + V (φ s) y = ((e + r s : ℝ) : ℂ) * φ s y) ∧
    IsLeast (IsIsolatedBand.excitationEnergies
      (F ⊓ Module.End.eigenspace U.toLinearMap (bandSign s : ℂ)) d V Ω e) (r s) ∧
    (r s ≤ r (!s) → hb.IsTorusMassPair L D a β (r s) e Ω (φ s))

/-- A physical mass state with known charge determines that sector's
threshold even if several states attain the mass. -/
theorem IsLinkBasis.HasTorusChargeMinima.eq_of_isTorusMassPair
    {hb : IsLinkBasis μ hD hU T b ev o c} {L D : ℕ} [NeZero L] {a : ℝ} {β : ℂ} {e m : ℝ}
    {Ω w : ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {U : ConfigL2 ((Fin D → ZMod L) × Fin D) κ →L[ℂ]
      ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {r : Bool → ℝ} {φ : Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    (h : hb.HasTorusChargeMinima L D a β e Ω U r φ)
    (hp : hb.IsTorusMassPair L D a β m e Ω w) {s : Bool} (hw : U w = (bandSign s : ℂ) • w) :
    r s = m := by
  obtain ⟨-, -, -, -, -, -, hmin, -⟩ := h s
  obtain ⟨-, hm, -, hn, ho, -, he, hmass⟩ := hp
  apply le_antisymm
  · apply hmin.2
    refine ⟨w, ⟨hm, Module.End.mem_eigenspace_iff.2 hw⟩, hn, ho,
      ((e + m : ℝ) : ℂ) • w, fun y ↦ (he y).symm, ?_⟩
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
    simp
  · obtain ⟨v, hv, h⟩ := hmin.1
    exact hmass.2 ⟨v, hv.1, h⟩

end LGT.YangMills

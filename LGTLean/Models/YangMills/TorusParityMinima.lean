/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.TorusMassPair
import LGTLean.Reduction.ParityMatrix

/-!
# The least energies of the two parities on a torus

On the torus let `H = a ∑_e E_e² + ∑_p (β tr U_p + h.c.)` act on the gauge-invariant functions of
the labels of the links (`IsLinkBasis`, `TorusMassPair.lean`), let `Ω` be its vacuum, of energy `e`,
and let `U` be a bounded operator, in the applications charge conjugation.
`HasTorusChargeMinima` says that in each of the sectors `U = 1` and `U = -1` the least energy above
`e` of the normalized vectors orthogonal to `Ω` is a number `r s > 0`, attained at an eigenvector
`φ s`, and that the smaller of the two is the mass on the torus. Here `s = false` is the even and
`s = true` the odd sector. The vacuum is excluded in both sectors, so that no assumption on its
parity is needed.

## Main definitions

* `LGT.YangMills.IsLinkBasis.HasTorusChargeMinima`: the minima of the two sectors.

## Main results

* `LGT.YangMills.IsLinkBasis.HasTorusChargeMinima.eq_of_isTorusMassPair`: a mass state of parity `s`
  shows that the minimum of this sector is the mass.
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

/-- For each sign `s` the vector `φ s` is a normalized gauge-invariant eigenvector of `H` with the
energy `e + r s`, orthogonal to `Ω`, with `U (φ s) = ± φ s`, and `r s > 0` is the least energy above
`e` in this sector orthogonally to `Ω`. If `r s` is the smaller of the two numbers, or if they are
equal, then it is the mass on the torus, attained at `φ s`. -/
def IsLinkBasis.HasTorusChargeMinima (L D : ℕ) [NeZero L] (a : ℝ) (β : ℂ)
    (e : ℝ) (Ω : ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
    (U : ConfigL2 ((Fin D → ZMod L) × Fin D) κ →L[ℂ]
      ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
    (r : Bool → ℝ) (φ : Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ) : Prop :=
  let V := ∑ p : PlaquetteIndex L D, hb.magneticOperator β (hypercubicSquares L D p).2.steps
  let d := fun y : (Fin D → ZMod L) × Fin D → κ ↦ ∑ i, a * ev (y i)
  let F := invariantLinks b (hypercubicTorus L D)
  ∀ s, 0 < r s ∧ φ s ∈ F ∧ ‖φ s‖ = 1 ∧ ⟪Ω, φ s⟫_ℂ = 0 ∧
    U (φ s) = (oddSign s : ℂ) • φ s ∧
    (∀ y, (d y : ℂ) * φ s y + V (φ s) y = ((e + r s : ℝ) : ℂ) * φ s y) ∧
    IsLeast (IsIsolatedBand.excitationEnergies
      (F ⊓ Module.End.eigenspace U.toLinearMap (oddSign s : ℂ)) d V Ω e) (r s) ∧
    (r s ≤ r (!s) → hb.IsTorusMassPair L D a β (r s) e Ω (φ s))

/-- If a state `w` attaining the mass `m` is an eigenvector of `U` of the sign `s`, then the minimum
`r s` of this sector is `m`, even if several states attain the mass. -/
theorem IsLinkBasis.HasTorusChargeMinima.eq_of_isTorusMassPair
    {hb : IsLinkBasis μ hD hU T b ev o c} {L D : ℕ} [NeZero L] {a : ℝ} {β : ℂ} {e m : ℝ}
    {Ω w : ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {U : ConfigL2 ((Fin D → ZMod L) × Fin D) κ →L[ℂ]
      ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {r : Bool → ℝ} {φ : Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    (h : hb.HasTorusChargeMinima L D a β e Ω U r φ)
    (hp : hb.IsTorusMassPair L D a β m e Ω w) {s : Bool} (hw : U w = (oddSign s : ℂ) • w) :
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

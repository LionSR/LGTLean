/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.TorusMassPair
import LGTLean.Reduction.BandSeparation

/-!
# A predicate for the two lowest excitations of a gauge theory on a torus

Setting: a pure gauge theory with a compact gauge group on the torus `(ℤ/L)^D` with the
Hamiltonian `H = a ∑_e E_e² + ∑_p (β tr U_p + β̄ tr U_p†)`. A state is a square-summable function
of the labels of the links in a basis of eigenfunctions of the electric energy (`IsLinkBasis`,
`ConfigL2`); there the electric part of `H` is multiplication by `d(y) = ∑_e a ev(y_e)`, and the
magnetic part is the bounded operator `V = ∑_p hb.magneticOperator β p`. So `H w = d w + V w` for
the functions `w` for which the right side is square-summable, the domain of `H`. The
gauge-invariant functions are `invariantLinks b (hypercubicTorus L D)`.

The file defines one predicate, `LGT.YangMills.IsLinkBasis.HasTorusExcitationBounds`. It says that
the excitation `φ` of energy about `e` is the only gauge-invariant one at or below `e`, that the
next ones lie at least `b₁` above `e`, that one of them lies at most `u` above `e`, and that the
states with the opposite sign under a symmetry `U` lie at least `b₂` above `e`. Nothing is proved
here. The number `e` is an energy of `H` and includes that of the vacuum `Ω`.

## Main definitions

* `LGT.YangMills.IsLinkBasis.HasTorusExcitationBounds`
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

/-- **Bounds on the energies above a lowest excitation `φ`** of the Hamiltonian `H = a ∑ E_e² + V`
of the torus, with vacuum `Ω`, symmetry `U`, sign `s`, and reference energy `e`. For
gauge-invariant `w` in the domain of `H`:

* if `w ⟂ Ω` and `w ⟂ φ`, then `⟨w, H w⟩ ≥ (e + b₁) ‖w‖²`, and if `w ⟂ Ω` and `U w = -s w`, then
  `⟨w, H w⟩ ≥ (e + b₂) ‖w‖²` (`HasExcitationSeparation`);
* if `w ⟂ Ω` and `⟨w, H w⟩ ≤ e ‖w‖²`, then `w` is a multiple of `φ`;
* there is a unit eigenvector `w ⟂ Ω, φ` of `H` with eigenvalue in `[e + b₁, e + u]`. -/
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

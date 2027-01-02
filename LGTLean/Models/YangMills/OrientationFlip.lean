/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FieldConjugation
import LGTLean.Models.YangMills.GlueballDispersion
import LGTLean.Models.YangMills.OrientedGeometry

/-!
# Charge conjugation symmetry of the matrix of the one-glueball band

Setting: lattice gauge theory on the torus `(ℤ/L)^D` with a compact gauge group `G`, a unitary
matrix representation `D₀` of it and the Hamiltonian

`H = a ∑_e E_e² + ∑_p (β_p tr U_p + β̄_p tr U_p†)`.

An oriented plaquette is a triple `(x, q, s)` of a corner `x`, a pair `q` of directions and an
orientation `s` (`LGT.YangMills.OrientedIndex`). The structure `IsLinkBasis.IsCovariantBand`
(`LGTLean/Models/YangMills/GlueballDispersion.lean`) describes the states of one glueball at
strong coupling: the ground state `Ψ_0`, the excited states `Ψ_1, …, Ψ_m`, an orthonormal basis
`Φ_i` of their span, indexed by the oriented plaquettes and covariant under translations, and the
matrix `t` of `H` in this basis.

Suppose that `G` has an endomorphism `σ`, continuous and surjective, with `D₀(σ g) = (D₀(g)⁻¹)ᵀ`
(`IsDualHom`); for `SU(N)` this is complex conjugation. The substitution `U ↦ σ U` of the links
exchanges `tr U_p` and `tr U_p†`. If all `β_p` are real it commutes with `H`, and if `D₀` is
injective, the matrix `t` does not change when the orientations of both plaquettes are reversed.

*Idea of the proof.* The substitution multiplies the ground state by a phase. Both vectors of a
matrix element carry this phase, so it cancels and need not be computed.

## Main results

* `LGT.YangMills.IsLinkBasis.IsCovariantBand.flip`: `t(rev i, rev j) = t(i, j)`.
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

/-- **Charge conjugation.** Let `σ` be a continuous surjective endomorphism of `G` with
`D₀(σ g) = (D₀(g)⁻¹)ᵀ`, let `D₀` be injective, and let the plaquette coefficients `β_q` be real.
Then the matrix `t` of the Hamiltonian on the one-glueball band is invariant under the
simultaneous reversal of both orientations: `t(rev i, rev j) = t(i, j)`. -/
theorem IsLinkBasis.IsCovariantBand.flip {β : Plane D → ℂ}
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

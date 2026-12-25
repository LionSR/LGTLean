/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupFermionAreaLaw
import LGTLean.Examples.CompactGroupMatterPhysicalGap
import LGTLean.Examples.FermionLatticePlanar

/-!
# The area law for fermions coupled to a compact gauge group, from a gap on the physical states

Let `H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)` be the
Hamiltonian of a compact matrix group with **fermions** on the square lattice, on the untruncated
link spaces, as in `LGTLean/Examples/CompactGroupFermionAreaLaw.lean`: canonical fermions with
finitely many modes at a vertex, and a central element `z` of the group with `z² = 1` and
`D(z) = -1` that acts on them as their parity, up to a constant sign at every vertex
(`LGT.YangMills.MatterSites.IsFermionic`). Such an element exists for `U(N)` and `SU(2N)` in the
defining representation, and **not for `SU(3)`**. The mass is diagonal and gauge invariant.
**There is no condition on the size of the couplings or of the mass**: only `0 < a₀ ≤ a_e ≤ a₁`, and
bounds `B` and `M₁` of the others. In particular the fermions may be light, and the mass may be
zero or staggered.

**The theorem** (`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_physical_gap`). Let `Ψ` be a
gauge-invariant ground state with a gap `Δ > 0` **on the gauge-invariant states**, and let the
electric energy of every link be larger than `ε` with probability at most `1/4`. Then the entropy of
the fermions at the vertices of a set `A` and of the links that begin there
(`LGT.YangMills.MatterSites.fermionEntropy`) is at most `C |∂A|`, with `C` a function of the bounds,
of `Δ` and of `ε`, not of the size of the lattice, `Ψ`, `A` or the order of the vertices.

**There are two hypotheses on the ground state**, as for commuting matter
(`LGTLean/Examples/CompactGroupMatterPhysicalGap.lean`). Neither is proved here: the gap on the
gauge-invariant states, and the bound of the electric energy of the links, which is not a part of
the gap.

*Proof.* This is the case of the square of
`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_placed`
(`LGTLean/Examples/FermionLatticePlanar.lean`). On the gauge-invariant states a sign `W` of the
links maps the Hamiltonian to one with commuting matter and gauge-invariant close terms. `W`
commutes with the gauge transformations, so that it preserves the physical states and the gap on
them, and it does not change the probabilities of the states of the links. So the area law for
gauge-invariant close terms applies to `W Ψ`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions CompactQED GaugeSystem MatterLattice

/-- **The area law for fermions coupled to a compact gauge group, from a gap on the gauge-invariant
states.** Let `b` be an orthonormal basis of eigenvectors of the electric energy of a link and of
the translation by `z`. For all bounds `0 < a₀ ≤ a₁`, `B`, `M₁`, every gap `Δ > 0` and every `ε`
there is `C ≥ 0` with the following property. Let `L` be any size, let the couplings and the matter
satisfy the bounds (`LGT.YangMills.MatterLattice.IsBoundedLatticeMatter`), let the matter be
canonical fermions with the parity element `z` (`LGT.YangMills.MatterSites.IsFermionic`), whose
parity is diagonal in the basis `bm` with the eigenvalues `q`, and let `r` be any order of the
vertices. Let `Ψ` be a normalized eigenvector, in the space of the physical states, of the
Hamiltonian with the strings of the order `r`, with

* a gap `Δ` **on the physical states**;
* `P(ev(k_e) > ε) ≤ 1/4` for every link `e`.

Then the entropy of the fermions at the vertices in `A` and of the links that begin there is at
most `C |∂A|`, for every set `A` of vertices.

The couplings and the mass are arbitrary within the bounds. **Both properties of `Ψ` are
hypotheses**, and the second is not a part of the first. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_physical_gap {G : Type*}
    [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*}
    {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) {z : G} {s : κ → ℂ}
    (hs : ∀ k, leftHom D z (b k) = s k • b k)
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ}
      {β : Corner L → ℂ} {t : Link L → ℂ} {M : Vertex L → m → ℝ} {τ : Vertex L → Module.End ℂ Mm}
      {cτ : Vertex L → ℂ} {q : Vertex L → m → ℂ} {Ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × m)}
      {E₀ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionic bm matter τ z cτ →
      (∀ v ν, τ v (bm ν) = q v ν • bm ν) → ∀ r : Vertex L ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm (squareLinks L) matter o μ₀)
        (latticeEnergy ev a M)
        (∑ p, couplingTerm (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p)
        Ψ E₀ Δ →
      (∀ e : Link L, ‖cut {k : Link L ⊕ Vertex L → κ × m | ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
      ∀ A : Finset ↥(rectangularDomain (L + 1) (L + 1)),
        fermionEntropy (squareLinks L) q r Ψ (vertexSet A) ≤ ENNReal.ofReal
          (C * (edgeBoundary (planeDomainGraph (rectangularDomain (L + 1) (L + 1))) A).card) := by
  obtain ⟨C, hC, H⟩ := hb.exists_fermionEntropy_le_of_placed hT hTh bm μ₀ hs 3 4 (M₁ := M₁) ha₀ ha₁
    hB hΔ ε
  exact ⟨C, hC, fun {L _ _ _ _ _ _ _ _ _ _} h hF hq r hΨ hε A ↦
    H (preconnected_rectangularDomain (L + 1)) isPlacedLattice_squareLinks h hF hq r hΨ hε A⟩

end MatterSites

end YangMills

end LGT

end

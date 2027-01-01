/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MatterLatticePlanar

/-!
# The area law for a compact gauge group with matter from a gap on the gauge-invariant states

Let `H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + β̄_p tr U_p†) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`
be the Hamiltonian of a compact matrix group with matter on the square lattice, on the untruncated
link spaces. The matter has finitely many states at a vertex, operators at different vertices
commute, and the mass `M_v` is diagonal and gauge invariant. **There is no condition on the size of
the couplings or of the mass**: only `0 < a₀ ≤ a_e ≤ a₁`, and bounds `B` and `M₁` of the others.

**The theorem** (`LGT.YangMills.IsLinkBasis.exists_configEntropy_le_matter_of_physical_gap`). Let
`Ω` be a gauge-invariant ground state with a gap `Δ > 0` **on the gauge-invariant states**, and let
the electric energy of every link be larger than `ε` with probability at most `1/4`. Then the
entropy of `Ω` on the links and the matter at the vertices of a set `A` is at most `C |∂A|`, with
`C` a function of the bounds, of `Δ` and of `ε`, not of the size of the lattice, `Ω` or `A`.

**There are two hypotheses on the ground state.** Neither is proved here.

* The gap on the gauge-invariant states. Nothing is assumed about the energy of states with static
  charges.
* The bound of the electric energy of the links. That it follows from the gap is not proved here,
  and not claimed; for the theory without matter and for a gap on all states it does, see
  `docs/conjectures/physical_gap.md`.

*The space.* As in `LGTLean/Examples/CompactGroupMatter.lean`, every site has the states `κ × m`, of
which one factor is idle. The physical states vanish unless all idle factors are in the idle state
(`LGT.YangMills.MatterSites.physicalSubspace`), so they are the gauge-invariant states of the links
and the matter, and the entropies are those without the idle factors
(`LGT.YangMills.MatterSites.configEntropy_eq_active`). The state `μ₀` is only the idle state of the
matter factor of a link: nothing is assumed about its charge or its mass at a vertex.

*Proof.* The square is a lattice that is placed in the plane, with at most three links and vertices
at a position (`LGT.YangMills.MatterSites.isPlacedLattice_squareLinks`), and the theorem is the case
of `LGT.YangMills.IsLinkBasis.exists_configEntropy_le_of_placed`
(`LGTLean/Examples/MatterLatticePlanar.lean`). There the gauge transformations at the vertices are a
local symmetry of a planar Hamiltonian, and the mass, which need not have a lowest state common to
all vertices, is a bounded term. The same statement holds on the torus
(`LGTLean/Examples/TorusMatterAreaLaw.lean`).

**Not covered**: fermions, see `LGTLean/Examples/CompactGroupFermionAreaLaw.lean`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
open scoped InnerProductSpace lp TensorProduct ComplexConjugate

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions CompactQED MatterLattice

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]

/-- **The square as a lattice that is placed in the plane**, with at most three links and vertices
at a position. -/
theorem isPlacedLattice_squareLinks {L : ℕ} :
    IsPlacedLattice (squareLinks L) (plaquettes L) sitePos 3 4 where
  toIsSquareLattice := isSquareLattice_squareLinks
  card_pos_le := card_sitePos_le
  pos_link _ := rfl
  edist_dst_le e := by
    rw [SimpleGraph.edist_comm]
    exact (SimpleGraph.edist_eq_one_iff_adj.2 (adj_src_dst e)).le
  card_loop_le e := (card_filter_mem_links_plaquette_le e).trans (by norm_num)
  card_link_le x := by
    classical
    rw [Finset.filter_or]
    exact (Finset.card_union_le _ _).trans (linkDegree_squareLinks_le x)
  exists_edist_le p := by
    obtain ⟨w, hw⟩ := exists_edist_le_one (.inl p)
    exact ⟨w, fun e he ↦ hw _ (Finset.mem_map_of_mem _ he)⟩

/-- **The area law for a compact gauge group with matter, from a gap on the gauge-invariant
states.** Let `b` be an eigenbasis of the electric energy of a link of a compact matrix group. For
all bounds `0 < a₀ ≤ a₁`, `B`, `M₁`, every gap `Δ > 0` and every `ε` there is `C ≥ 0` with the
following property. Let `L` be any size, let the couplings and the matter satisfy the bounds
(`LGT.YangMills.MatterLattice.IsBoundedLatticeMatter`), and let `Ω` be a normalized eigenvector of
the Hamiltonian in the space of the physical states, with

* a gap `Δ` **on the physical states**;
* `P(ev(k_e) > ε) ≤ 1/4` for every link `e`: its electric energy is at most `ε` with probability at
  least `3/4`. A mean energy of at most `ε / 4` is sufficient
  (`LGT.LocalCutoff.norm_cut_sq_le_of_mean_energy`).

Then for every set `A` of vertices the entropy of `Ω` on the matter at the vertices in `A` and the
links that begin there is at most `C |∂A|`.

The couplings are arbitrary within the bounds. **Both properties of `Ω` are hypotheses**, and the
second is not a part of the first. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_configEntropy_le_matter_of_physical_gap [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m)
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ}
      {β : Corner L → ℂ} {t : Link L → ℂ} {M : Vertex L → m → ℝ}
      {Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)} {E₀ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ →
      IsGappedGroundStateOn (physicalSubspace b bm (squareLinks L) matter o μ₀)
        (latticeEnergy ev a M) (∑ p, matterTerm b bm matter β t p) Ω E₀ Δ →
      (∀ e : Link L, ‖cut {k : Link L ⊕ Vertex L → κ × m | ε < ev (k (.inl e)).1} Ω‖ ^ 2 ≤ 1 / 4) →
      ∀ A : Finset ↥(rectangularDomain (L + 1) (L + 1)), configEntropy Ω (sitesOver sitePos A) ≤
        ENNReal.ofReal
          (C * (edgeBoundary (planeDomainGraph (rectangularDomain (L + 1) (L + 1))) A).card) := by
  obtain ⟨C, hC, H⟩ := hb.exists_configEntropy_le_of_placed hT hTh bm μ₀ 3 4 (M₁ := M₁) ha₀ ha₁ hB
    hΔ ε
  exact ⟨C, hC, fun {L _ _ _ _ _ _ _} h hΩ hε A ↦ H (preconnected_rectangularDomain (L + 1))
    isPlacedLattice_squareLinks h hΩ hε A⟩

end MatterSites

end YangMills

end LGT

end

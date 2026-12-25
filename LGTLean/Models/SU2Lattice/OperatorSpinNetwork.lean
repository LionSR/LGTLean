/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.Untruncated
import LGTLean.Realization.RepresentationBasisMatterOperators
import LGTLean.Realization.RepresentationBasisOperatorSpinNetwork

/-!
# Gauge-invariant operators of the untruncated pure `SU(2)` gauge theory

The pure gauge theory of `SU(2)` on an arbitrary finite lattice, with no matter and on every link
the untruncated representation basis `⊕_{k ∈ ℕ} V_{k/2} ⊗ V_{k/2}^*` over all spins `k/2`, on
finitely supported wave functions, the link variable being the normalized Clebsch–Gordan coupling
(`LGT.SU2Irreps.normCoupling`). It is `LGT.RepBasis.pureSystem` for the representations
`LGT.SU2Irreps.irrep D` of spin `k/2`, so the results of
`LGTLean/Realization/RepresentationBasisOperatorSpinNetwork.lean` apply. For a pair of labellings
`j, j' : E → ℕ` of the links by doubled spins, an operator has a block `⟨j, a| O |j', a'⟩`, and:

* an operator commutes with every gauge transformation exactly when every block intertwines the
  sector actions, `S_j(k) M_{j j'} = M_{j j'} S_{j'}(k)`
  (`LGT.SU2Lattice.commute_gauge_iff_mem_blockIntertwiners`), equivalently when every block,
  regrouped by vertices, is invariant under `vertexRep(j) ⊗ vertexRep(j')^∨` at every vertex
  (`LGT.SU2Lattice.commute_gauge_iff_vertexRep`);
* the gauge-invariant operators with finitely many nonzero blocks are spanned by the operator spin
  networks `Σ_{a, a'} (Π_v T_v) |j, a⟩⟨j', a'|` with `SU(2)` intertwiners `T_v`
  (`LGT.SU2Lattice.invariantOperators_eq_span_operatorSpinNetwork`), and every gauge-invariant
  operator is block by block a combination of them
  (`LGT.SU2Lattice.commute_gauge_iff_sectorOp_mem_span`);
* the intertwining blocks of `(j, j')` have dimension `Π_v dim Inv_v(j, j')`
  (`LGT.SU2Lattice.finrank_blockIntertwiners`);
* with two-colour fermions on the vertices, the gauge-invariant operators with finitely many
  nonzero blocks are spanned by the operator spin networks with an intertwiner of the fermions and
  the link ends at every vertex
  (`LGT.SU2Lattice.commute_fermionGauge_iff_mem_span_sectorSpinNetwork`).

The gauge group is any group `G` mapped into `SL(2, ℂ)` by `D`, in particular `SU(2)` itself. The
blocks are written in the monomial bases of `LGT.SU2Irreps`; the orthonormal bases differ from
them by a diagonal rescaling of every index (`LGT.SU2Irreps.linkBasis`), which changes neither the
spans nor the dimensions.

## Sources

Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 807–812 (the
gauge-invariant operators) and 661–670 (nonabelian groups); Haegeman et al., arXiv:1407.1025v2,
line 171 (spin networks, citing Baez, arXiv:gr-qc/9411007); Zohar and Burrello, arXiv:1409.3085v2,
the representation basis `Fourier` (lines 93–101) and `gaugetr` (lines 356–370).

The statements hold on the untruncated link space with all spins, for `SU(2)` itself.
**Scope restriction (operators with finitely many nonzero blocks):** the spanning statement
`LGT.SU2Lattice.invariantOperators_eq_span_operatorSpinNetwork` is stated for the operators with
finitely many nonzero blocks; the block characterizations hold for every linear operator.
Recorded in `docs/paper-gaps/zcr16_gauge_invariant_operators.tex`.
-/

noncomputable section

namespace LGT

namespace SU2Lattice

open LGT.RepBasis ManyBody

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)

/-- **An operator of the untruncated pure `SU(2)` theory commutes with every gauge transformation
exactly when every block intertwines the sector actions** of its labellings by spins. -/
theorem commute_gauge_iff_mem_blockIntertwiners
    (O : Module.End ℂ (PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) :
    (∀ k : V → G, Commute ((pureSystem (SU2Irreps.normCoupling D hD) Λ).gauge k :
        Module.End ℂ (PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) O) ↔
      ∀ j j' : E → ℕ, sectorBlock (labelBasis _ V E) j j' O ∈
        blockIntertwiners Λ (SU2Irreps.irrep D) j j' :=
  RepBasis.commute_gauge_iff_mem_blockIntertwiners _ Λ O

/-- **Gauge invariance of an operator of the untruncated pure `SU(2)` theory, vertex by vertex**:
every block, regrouped by vertices, is invariant under `vertexRep(j) ⊗ vertexRep(j')^∨` at every
vertex. -/
theorem commute_gauge_iff_vertexRep
    (O : Module.End ℂ (PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) :
    (∀ k : V → G, Commute ((pureSystem (SU2Irreps.normCoupling D hD) Λ).gauge k :
        Module.End ℂ (PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) O) ↔
      ∀ j j' : E → ℕ,
        (fun c ↦ ketBraVec _ j j' (sectorBlock (labelBasis _ V E) j j' O)
            ((vertexEquiv (Λ.sum Λ.reverse) (Sum.elim j j')).symm c)) ∈
          (Matrix.mulVecRepresentation (Matrix.piKroneckerHom fun v ↦
            vertexRep (Λ.sum Λ.reverse) (SU2Irreps.irrep D) (Sum.elim j j') v)).invariants :=
  RepBasis.commute_gauge_iff_vertexRep _ Λ O

/-- **Operator spin networks span the gauge-invariant operators of the untruncated pure `SU(2)`
theory with finitely many nonzero blocks.** -/
theorem invariantOperators_eq_span_operatorSpinNetwork :
    invariantOperators (SU2Irreps.normCoupling D hD) Λ =
      Submodule.span ℂ {O | ∃ (j j' : E → ℕ)
        (T : ∀ v, VertexIdx (Λ.sum Λ.reverse) (fun k ↦ Fin (k + 1)) (Sum.elim j j') v → ℂ),
        (∀ v, T v ∈ intertwiners (Λ.sum Λ.reverse) (SU2Irreps.irrep D) (Sum.elim j j') v) ∧
          O = operatorSpinNetwork _ Λ j j' T} :=
  RepBasis.invariantOperators_eq_span_operatorSpinNetwork _ Λ

/-- **Every gauge-invariant operator of the untruncated pure `SU(2)` theory is block by block a
combination of operator spin networks.** -/
theorem commute_gauge_iff_sectorOp_mem_span
    (O : Module.End ℂ (PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) :
    (∀ k : V → G, Commute ((pureSystem (SU2Irreps.normCoupling D hD) Λ).gauge k :
        Module.End ℂ (PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) O) ↔
      ∀ j j' : E → ℕ, sectorOp (labelBasis _ V E) j j' (sectorBlock (labelBasis _ V E) j j' O) ∈
        Submodule.span ℂ {O' | ∃ T : ∀ v, VertexIdx (Λ.sum Λ.reverse) (fun k ↦ Fin (k + 1))
            (Sum.elim j j') v → ℂ,
          (∀ v, T v ∈ intertwiners (Λ.sum Λ.reverse) (SU2Irreps.irrep D) (Sum.elim j j') v) ∧
            O' = operatorSpinNetwork _ Λ j j' T} :=
  RepBasis.commute_gauge_iff_sectorOp_mem_span _ Λ O

/-- **The dimension of the intertwining blocks between spins `j'` and `j`** is
`Π_v dim Inv_v(j, j')`, the product over the vertices of the numbers of independent `SU(2)`
intertwiners of `vertexRep(j) ⊗ vertexRep(j')^∨`. -/
theorem finrank_blockIntertwiners (j j' : E → ℕ) :
    Module.finrank ℂ (blockIntertwiners Λ (SU2Irreps.irrep D) j j') =
      ∏ v, Module.finrank ℂ
        (intertwiners (Λ.sum Λ.reverse) (SU2Irreps.irrep D) (Sum.elim j j') v) :=
  LGT.finrank_blockIntertwiners Λ (SU2Irreps.irrep D) j j'

/-- **The gauge-invariant operators of the untruncated `SU(2)` theory with fermions**, with two
colours at every vertex and all spins on every link: the operators with finitely many nonzero
blocks that commute with every gauge transformation are the finite combinations of the operator
spin networks with an `SU(2)` intertwiner of the fermions and the link ends at every vertex. The
matter at a vertex is written in any finite basis `bκ` of its Fock space. -/
theorem commute_fermionGauge_iff_mem_span_sectorSpinNetwork {κ : Type*} [Fintype κ]
    [DecidableEq κ] (bκ : Module.Basis κ ℂ SU2Fermion.Site)
    (O : Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) :
    (O ∈ finiteBlockOperators (matterBasis _ Λ (oneMultiplet fun _ : V ↦ bκ)) ∧
        ∀ k : V → G, Commute ((RepBasis.system D (SU2Irreps.normCoupling D hD) Λ).gauge k :
          Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) O) ↔
      O ∈ Submodule.span ℂ {O' | ∃ (s s' : (V → Unit) × (E → ℕ)) (T : ∀ v,
            Matrix (MatterVertexIdx (fun k ↦ Fin (k + 1)) (fun (_ : V) _ ↦ κ) Λ s v)
              (MatterVertexIdx (fun k ↦ Fin (k + 1)) (fun (_ : V) _ ↦ κ) Λ s' v) ℂ),
          (∀ v, T v ∈ Matrix.intertwiningMatrices
            (matterVertexRep (SU2Irreps.irrep D) Λ
              (fun v _ ↦ chargeMatrix (fun _ : V ↦ bκ) (fun _ ↦ SU2Fermion.matter D) v) s v)
            (matterVertexRep (SU2Irreps.irrep D) Λ
              (fun v _ ↦ chargeMatrix (fun _ : V ↦ bκ) (fun _ ↦ SU2Fermion.matter D) v) s' v)) ∧
              O' = sectorSpinNetwork (matterBasis _ Λ (oneMultiplet fun _ : V ↦ bκ)) s s' T} :=
  commute_finiteMatterGauge_iff_mem_span_sectorSpinNetwork Λ _ _ O

end SU2Lattice

end LGT

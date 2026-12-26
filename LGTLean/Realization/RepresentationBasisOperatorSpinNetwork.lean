/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentationBasisSpinNetwork

/-!
# Gauge-invariant operators in the representation basis

Let every link of a finite lattice carry the link space `⊕_J V_J ⊗ V_J^*` in the representation
basis, one block for every member `D_J` of a family of matrix representations of a group `G`,
with no matter (`LGT.RepBasis.pureSystem`). For `SU(2)` with all spins this is the untruncated
pure gauge theory on finitely supported wave functions
(`LGTLean/Models/SU2Lattice/OperatorSpinNetwork.lean`). The states `|j, a⟩` form a basis
(`LGT.RepBasis.labelBasis`), sorted into the sectors of the labellings `j : E → ι`, and a gauge
transformation keeps every sector and acts on it by `S_j(k) = LGT.sectorGauge D Λ j k`
(`LGT.RepBasis.gauge_labelBasis`). The results are those of `LGTLean/Rep/SectorBasis.lean` on
operators preserving the sectors of a graded basis, applied to this basis.

**Blocks.** A linear operator `O` of the state space has a block
`M_{j j'} = (⟨j, a| O |j', a'⟩)` for every pair of labellings (`LGT.SectorBasis.block`), its matrix
from the sector of `j'` to the sector of `j`, and is determined by its blocks. Every linear
operator `O`, finite in its blocks or not, commutes with every gauge transformation exactly when
every block intertwines the sector actions, `S_j(k) M_{j j'} = M_{j j'} S_{j'}(k)`
(`LGT.RepBasis.commute_gauge_iff_mem_repIntertwiners`), equivalently when every block, with its
indices regrouped by vertices, is invariant under the product over the vertices of
`vertexRep(j) ⊗ vertexRep(j')^∨` (`LGT.RepBasis.commute_gauge_iff_vertexRep`).

**Operators with finitely many nonzero blocks.** In the finitely supported representation basis
a linear operator maps every basis state into finitely many sectors, but may have infinitely many
nonzero blocks, as the identity does. The finite linear combinations of the operators
`|j, a⟩⟨j', a'|` are the operators with finitely many nonzero blocks
(`LGT.SectorBasis.finiteBlockOperators`, `LGT.SectorBasis.eq_sum_sectorOp`), and this is the class
in which a spanning statement can hold. For them:

* the **operator spin network** of a pair of labellings `(j, j')` and intertwiners `T_v` of
  `vertexRep(j) ⊗ vertexRep(j')^∨` at the vertices (`LGT.ketBraIntertwiners`) is
  `Σ_{a, a'} (Π_v T_v) |j, a⟩⟨j', a'|` (`LGT.RepBasis.operatorSpinNetwork`); it has one nonzero
  block and commutes with every gauge transformation
  (`LGT.RepBasis.operatorSpinNetwork_mem_invariantOperators`);
* the operators with finitely many nonzero blocks that commute with every gauge transformation
  (`LGT.RepBasis.invariantOperators`) are spanned by the operator spin networks
  (`LGT.RepBasis.invariantOperators_eq_span_operatorSpinNetwork`);
* for every linear operator, an operator commutes with every gauge transformation exactly when
  the operator of each of its blocks is a combination of operator spin networks of that pair of
  labellings (`LGT.RepBasis.commute_gauge_iff_sectorOp_mem_span`), so that every gauge-invariant
  operator is a formal sum of operator spin networks.

The intertwining blocks of `(j, j')` have dimension `Π_v dim Inv_v(j, j')`
(`LGT.finrank_repIntertwiners_sectorGauge`). The statements hold for every group and every family
of representations; no averaging over the group is used
(`LGTLean/Rep/VertexRepresentation.lean`).

## Sources

Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 807–812: the
gauge-invariant operators are said to be the traces of products of group elements along closed
loops and along open loops bounded by matter; for nonabelian groups lines 661–670. Haegeman et
al., arXiv:1407.1025v2, line 171, relate the projector onto the gauge-invariant subspace to spin
networks (citing Baez, arXiv:gr-qc/9411007). The representation basis and the gauge
transformation are those of Zohar and Burrello, arXiv:1409.3085v2, `Fourier` (lines 93–101) and
`gaugetr` (lines 356–370). The operator form of spin networks is not stated in the local sources.

**Scope restriction (operators with finitely many nonzero blocks):** the sources do not specify
the class of operators; the spanning statement is proved for the operators with finitely many
nonzero blocks between labelling sectors, the finite combinations of `|j, a⟩⟨j', a'|`, which
include every operator on a truncated link space but not the Kogut–Susskind Hamiltonian, whose
electric term is diagonal with infinitely many blocks. The block characterization of gauge
invariance holds for every linear operator. Recorded in
`docs/paper-gaps/zcr16_gauge_invariant_operators.tex`.

## Main definitions

* `LGT.RepBasis.invariantOperators` — the operators with finitely many nonzero blocks commuting
  with every gauge transformation.
* `LGT.RepBasis.operatorSpinNetwork` — the operator spin network of a pair of labellings and
  tensors at the vertices.
-/

open Matrix

noncomputable section

namespace LGT

namespace RepBasis

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι] {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {D : ∀ J, G →* Matrix (d J) (d J) ℂ}
  {n : Type*} [Fintype n] [DecidableEq n] {Dj : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  (C : Coupling D Dj) (Λ : Lattice V E)

/-! ### Blocks of an operator -/

/-- **An operator commutes with every gauge transformation exactly when every block intertwines
the sector actions**: `S_j(k) M_{j j'} = M_{j j'} S_{j'}(k)` for the blocks
`M_{j j'} = ⟨j, a| O |j', a'⟩` and every `k`, with `S = LGT.sectorGauge`. This holds for every
linear operator. -/
theorem commute_gauge_iff_mem_repIntertwiners (O : Module.End ℂ (PureSpace d V E)) :
    (∀ k : V → G, Commute ((pureSystem C Λ).gauge k : Module.End ℂ (PureSpace d V E)) O) ↔
      ∀ j j' : E → ι, SectorBasis.block (labelBasis d V E) j j' O ∈
        repIntertwiners (sectorGauge D Λ j) (sectorGauge D Λ j') :=
  SectorBasis.commute_iff_mem_repIntertwiners (gauge_labelBasis C Λ) O

/-- **Gauge invariance of an operator, vertex by vertex**: `O` commutes with every gauge
transformation exactly when, for every pair of labellings `(j, j')`, its block
`⟨j, a| O |j', a'⟩`, with the indices of the ket and the bra regrouped by vertices, is invariant
under the product over the vertices of the representations `vertexRep_v(j) ⊗ vertexRep_v(j')^∨`,
at `v` the representation `⊗_{e out} D^∨_{j_e} ⊗ ⊗_{e in} D_{j_e}` of the ket times the
contragredient `⊗_{e out} D_{j'_e} ⊗ ⊗_{e in} D^∨_{j'_e}` for the bra. -/
theorem commute_gauge_iff_vertexRep (O : Module.End ℂ (PureSpace d V E)) :
    (∀ k : V → G, Commute ((pureSystem C Λ).gauge k : Module.End ℂ (PureSpace d V E)) O) ↔
      ∀ j j' : E → ι,
        (fun c ↦ SectorBasis.block (labelBasis d V E) j j' O
            ((vertexEquiv Λ j).symm fun v ↦ (c v).1) ((vertexEquiv Λ j').symm fun v ↦ (c v).2)) ∈
          (mulVecRepresentation (piKroneckerHom fun v ↦
            kroneckerHom (vertexRep Λ D j v) (dualHom (vertexRep Λ D j' v)))).invariants := by
  rw [commute_gauge_iff_mem_repIntertwiners]
  exact forall₂_congr fun j j' ↦ mem_repIntertwiners_iff_of_eq_submatrix _ _
    (sectorGauge_eq_submatrix Λ D j) (sectorGauge_eq_submatrix Λ D j') _

/-! ### Operator spin networks -/

/-- **The gauge-invariant operators with finitely many nonzero blocks** between labelling
sectors. -/
def invariantOperators : Submodule ℂ (Module.End ℂ (PureSpace d V E)) :=
  SectorBasis.invariantOperators (labelBasis d V E)
    fun k : V → G ↦ ((pureSystem C Λ).gauge k : Module.End ℂ (PureSpace d V E))

variable (d) in
/-- **The operator spin network** of a pair of labellings `(j, j')` and a family `T` of tensors at
the vertices, each a function of the indices at `v` of the ket and of the bra:
`Σ_{a, a'} (Π_v T_v(a|_v, a'|_v)) |j, a⟩⟨j', a'|`, the operator of the block spin network
`LGT.blockSpinNetwork` (`LGT.SectorBasis.sectorOp_apply`). -/
def operatorSpinNetwork (j j' : E → ι) (T : ∀ v, VertexIdx Λ d j v × VertexIdx Λ d j' v → ℂ) :
    Module.End ℂ (PureSpace d V E) :=
  SectorBasis.sectorOp (labelBasis d V E) j j' (blockSpinNetwork d Λ j j' T)

/-- **Operator spin networks span the gauge-invariant operators with finitely many nonzero
blocks**: every operator with finitely many nonzero blocks commuting with every gauge
transformation is a finite combination of operator spin networks of pairs of labellings `(j, j')`
with intertwiners of `vertexRep(j) ⊗ vertexRep(j')^∨` at every vertex, for any group and any
family of representations. -/
theorem invariantOperators_eq_span_operatorSpinNetwork :
    invariantOperators C Λ =
      Submodule.span ℂ {O | ∃ (j j' : E → ι)
        (T : ∀ v, VertexIdx Λ d j v × VertexIdx Λ d j' v → ℂ),
        (∀ v, T v ∈ ketBraIntertwiners Λ D j j' v) ∧ O = operatorSpinNetwork d Λ j j' T} :=
  SectorBasis.invariantOperators_eq_span (gauge_labelBasis C Λ)
    (repIntertwiners_sectorGauge_eq_span Λ D)

/-- **Operator spin networks commute with every gauge transformation**, for intertwiners of
`vertexRep(j) ⊗ vertexRep(j')^∨` at every vertex, and have one nonzero block. -/
theorem operatorSpinNetwork_mem_invariantOperators (j j' : E → ι)
    {T : ∀ v, VertexIdx Λ d j v × VertexIdx Λ d j' v → ℂ}
    (hT : ∀ v, T v ∈ ketBraIntertwiners Λ D j j' v) :
    operatorSpinNetwork d Λ j j' T ∈ invariantOperators C Λ := by
  rw [invariantOperators_eq_span_operatorSpinNetwork]
  exact Submodule.subset_span ⟨j, j', T, hT, rfl⟩

/-- **Every gauge-invariant operator is, block by block, a combination of operator spin
networks**: a linear operator, finite in its blocks or not, commutes with every gauge
transformation exactly when, for every pair of labellings `(j, j')`, the operator of its block
`Σ_{a, a'} ⟨j, a| O |j', a'⟩ |j, a⟩⟨j', a'|` is a finite combination of operator spin networks
of `(j, j')`. For an operator with infinitely many nonzero blocks, such as the electric term of
the Kogut–Susskind Hamiltonian, `O` is the formal sum of these block operators. -/
theorem commute_gauge_iff_sectorOp_mem_span (O : Module.End ℂ (PureSpace d V E)) :
    (∀ k : V → G, Commute ((pureSystem C Λ).gauge k : Module.End ℂ (PureSpace d V E)) O) ↔
      ∀ j j' : E → ι, SectorBasis.sectorOp (labelBasis d V E) j j'
          (SectorBasis.block (labelBasis d V E) j j' O) ∈
        Submodule.span ℂ {O' | ∃ T : ∀ v, VertexIdx Λ d j v × VertexIdx Λ d j' v → ℂ,
          (∀ v, T v ∈ ketBraIntertwiners Λ D j j' v) ∧ O' = operatorSpinNetwork d Λ j j' T} :=
  SectorBasis.commute_iff_sectorOp_mem_span (gauge_labelBasis C Λ)
    (repIntertwiners_sectorGauge_eq_span Λ D) O

end RepBasis

end LGT

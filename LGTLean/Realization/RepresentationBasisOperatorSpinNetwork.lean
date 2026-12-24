/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentationBasisSpinNetwork
import LGTLean.Net.SectorBlocks
import LGTLean.Rep.KetBraSector

/-!
# Gauge-invariant operators in the representation basis

Let every link of a finite lattice carry the link space `⊕_J V_J ⊗ V_J^*` in the representation
basis, one block for every member `D_J` of a family of matrix representations of a group `G`,
with no matter (`LGT.RepBasis.pureSystem`). For `SU(2)` with all spins this is the untruncated
pure gauge theory on finitely supported wave functions
(`LGTLean/Models/SU2Lattice/OperatorSpinNetwork.lean`). The states `|j, a⟩` form a basis
(`LGT.RepBasis.labelBasis`), sorted into the sectors of the labellings `j : E → ι`, and a gauge
transformation keeps every sector and acts on it by `S_j(k) = LGT.sectorGauge D Λ j k`
(`LGT.RepBasis.gauge_sectorEmb`).

**Blocks.** A linear operator `O` of the state space has a block
`M_{j j'} = (⟨j, a| O |j', a'⟩)` for every pair of labellings (`ManyBody.sectorBlock`), its matrix
from the sector of `j'` to the sector of `j`, and is determined by its blocks
(`ManyBody.ext_sectorBlock`). For every linear operator, finite in its blocks or not:

* `O` commutes with a gauge transformation `Θ_k` exactly when every block satisfies
  `S_j(k) M_{j j'} = M_{j j'} S_{j'}(k)` (`LGT.RepBasis.commute_gauge_iff_block`);
* hence `O` commutes with every gauge transformation exactly when every block intertwines the
  sector actions (`LGT.RepBasis.commute_gauge_iff_mem_blockIntertwiners`), equivalently when every
  block, with its indices regrouped by vertices, is invariant under the product over the vertices
  of `vertexRep(j) ⊗ vertexRep(j')^∨`, the vertex representations of the ket and the reversed bra
  on the lattice `Λ.sum Λ.reverse` (`LGT.RepBasis.commute_gauge_iff_vertexRep`).

**Operators with finitely many nonzero blocks.** In the finitely supported representation basis
a linear operator maps every basis state into finitely many sectors, but may have infinitely many
nonzero blocks, as the identity does. The finite linear combinations of the operators
`|j, a⟩⟨j', a'|` are the operators with finitely many nonzero blocks
(`ManyBody.finiteBlockOperators`, `ManyBody.eq_sum_sectorOp`), and this is the class in
which a spanning statement can hold. For them:

* the **operator spin network** of a pair of labellings `(j, j')` and intertwiners `T_v` of
  `vertexRep(j) ⊗ vertexRep(j')^∨` at the vertices is `Σ_{a, a'} (Π_v T_v) |j, a⟩⟨j', a'|`
  (`LGT.RepBasis.operatorSpinNetwork`, `LGT.RepBasis.operatorSpinNetwork_apply`), the
  intertwiners at `v` being the invariants of the vertex representation of `Λ.sum Λ.reverse`,
  identified with `vertexRep(j) ⊗ vertexRep(j')^∨` by `LGT.intertwiners_sum_reverse`; it has one
  nonzero block and commutes with every gauge transformation
  (`LGT.RepBasis.operatorSpinNetwork_mem_invariantOperators`);
* the operators with finitely many nonzero blocks that commute with every gauge transformation
  (`LGT.RepBasis.invariantOperators`) are spanned by the operator spin networks
  (`LGT.RepBasis.invariantOperators_eq_span_operatorSpinNetwork`);
* for every linear operator, an operator commutes with every gauge transformation exactly when
  the operator of each of its blocks is a combination of operator spin networks of that pair of
  labellings (`LGT.RepBasis.commute_gauge_iff_sectorOp_mem_span`), so that every gauge-invariant
  operator is a formal sum of operator spin networks.

The statements hold for every group and every family of representations; no averaging over the
group is used, since the invariants of the sectors of `Λ.sum Λ.reverse` are those of a product
group acting factorwise (`LGTLean/Rep/KetBraSector.lean`).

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

* `ManyBody.sectorBlock` — the block `⟨j, a| O |j', a'⟩` of an operator.
* `ManyBody.sectorOp` — the operator of a block, `Σ M(a, a') |j, a⟩⟨j', a'|`.
* `ManyBody.finiteBlockOperators` — the operators with finitely many nonzero blocks.
* `LGT.RepBasis.invariantOperators` — those commuting with every gauge transformation.
* `LGT.RepBasis.operatorSpinNetwork` — the operator spin network of a pair of labellings and
  intertwiners of the doubled vertex representations.
-/

open Matrix ManyBody

noncomputable section

namespace LGT

namespace RepBasis

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι] {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {D : ∀ J, G →* Matrix (d J) (d J) ℂ}
  {n : Type*} [Fintype n] [DecidableEq n] {Dj : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-! ### Blocks of a gauge-invariant operator -/

variable (C : Coupling D Dj) (Λ : Lattice V E)

/-- **An operator commutes with a gauge transformation exactly when its blocks intertwine the
sector actions**: `Θ_k O = O Θ_k` if and only if `S_j(k) M_{j j'} = M_{j j'} S_{j'}(k)` for every
pair of labellings, with `S = LGT.sectorGauge`. This holds for every linear operator. -/
theorem commute_gauge_iff_block (k : V → G) (O : Module.End ℂ (PureSpace d V E)) :
    Commute ((pureSystem C Λ).gauge k : Module.End ℂ (PureSpace d V E)) O ↔
      ∀ j j' : E → ι, sectorGauge D Λ j k * sectorBlock (labelBasis d V E) j j' O =
        sectorBlock (labelBasis d V E) j j' O * sectorGauge D Λ j' k :=
  commute_iff_sectorBlock _ (gauge_labelBasis C Λ k) O

/-- **An operator commutes with every gauge transformation exactly when every block intertwines
the sector actions** (`LGT.blockIntertwiners`). -/
theorem commute_gauge_iff_mem_blockIntertwiners (O : Module.End ℂ (PureSpace d V E)) :
    (∀ k : V → G, Commute ((pureSystem C Λ).gauge k : Module.End ℂ (PureSpace d V E)) O) ↔
      ∀ j j' : E → ι, sectorBlock (labelBasis d V E) j j' O ∈ blockIntertwiners Λ D j j' := by
  simp only [commute_gauge_iff_block, mem_blockIntertwiners]
  exact ⟨fun h j j' k ↦ h k j j', fun h k j j' ↦ h j j' k⟩

/-- **Gauge invariance of an operator, vertex by vertex**: `O` commutes with every gauge
transformation exactly when, for every pair of labellings `(j, j')`, its block
`⟨j, a| O |j', a'⟩`, with the indices of the ket and the reversed bra regrouped by vertices, is
invariant under the product over the vertices of the vertex representations of `Λ.sum Λ.reverse`,
at `v` the representation `⊗_{e out} D^∨_{j_e} ⊗ ⊗_{e in} D_{j_e}` of the ket times its
contragredient `⊗_{e out} D_{j'_e} ⊗ ⊗_{e in} D^∨_{j'_e}` for the bra. -/
theorem commute_gauge_iff_vertexRep (O : Module.End ℂ (PureSpace d V E)) :
    (∀ k : V → G, Commute ((pureSystem C Λ).gauge k : Module.End ℂ (PureSpace d V E)) O) ↔
      ∀ j j' : E → ι,
        (fun c ↦ ketBraVec d j j' (sectorBlock (labelBasis d V E) j j' O)
            ((vertexEquiv (Λ.sum Λ.reverse) (Sum.elim j j')).symm c)) ∈
          (mulVecRepresentation (piKroneckerHom fun v ↦
            vertexRep (Λ.sum Λ.reverse) D (Sum.elim j j') v)).invariants := by
  rw [commute_gauge_iff_mem_blockIntertwiners]
  exact forall₂_congr fun j j' ↦ mem_blockIntertwiners_iff_vertexRep Λ D _

/-! ### Operator spin networks -/

/-- **The gauge-invariant operators with finitely many nonzero blocks**: the operators with
finitely many nonzero blocks between labelling sectors that commute with every gauge
transformation. -/
def invariantOperators : Submodule ℂ (Module.End ℂ (PureSpace d V E)) where
  carrier := {O | O ∈ finiteBlockOperators (labelBasis d V E) ∧
    ∀ k : V → G, Commute ((pureSystem C Λ).gauge k : Module.End ℂ (PureSpace d V E)) O}
  add_mem' hO hO' := ⟨add_mem hO.1 hO'.1, fun k ↦ (hO.2 k).add_right (hO'.2 k)⟩
  zero_mem' := ⟨zero_mem _, fun _ ↦ Commute.zero_right _⟩
  smul_mem' c _ hO := ⟨Submodule.smul_mem _ c hO.1, fun k ↦ (hO.2 k).smul_right c⟩

theorem mem_invariantOperators (O : Module.End ℂ (PureSpace d V E)) :
    O ∈ invariantOperators C Λ ↔ O ∈ finiteBlockOperators (labelBasis d V E) ∧
      ∀ k : V → G, Commute ((pureSystem C Λ).gauge k : Module.End ℂ (PureSpace d V E)) O :=
  Iff.rfl

/-- **The operator of an intertwining block commutes with every gauge transformation.** -/
theorem sectorOp_mem_invariantOperators {j j' : E → ι}
    {M : Matrix (∀ e, d (j e) × d (j e)) (∀ e, d (j' e) × d (j' e)) ℂ}
    (hM : M ∈ blockIntertwiners Λ D j j') :
    sectorOp (labelBasis d V E) j j' M ∈ invariantOperators C Λ := by
  classical
  refine ⟨sectorOp_mem_finiteBlockOperators (labelBasis d V E) j j' M,
    (commute_gauge_iff_mem_blockIntertwiners C Λ _).mpr fun i i' ↦ ?_⟩
  by_cases h : j = i ∧ j' = i'
  · obtain ⟨rfl, rfl⟩ := h
    rwa [sectorBlock_sectorOp]
  · rw [not_and_or] at h
    rw [sectorBlock_sectorOp_of_ne (labelBasis d V E) h]
    exact zero_mem _

variable (d) in
/-- **The operator spin network** of a pair of labellings `(j, j')` and a family `T` of tensors at
the vertices of `Λ.sum Λ.reverse`: `Σ_{a, a'} (Π_v T_v) |j, a⟩⟨j', a'|`, the operator of the block
spin network `LGT.blockSpinNetwork` (`LGT.RepBasis.operatorSpinNetwork_apply`). -/
def operatorSpinNetwork (j j' : E → ι)
    (T : ∀ v, VertexIdx (Λ.sum Λ.reverse) d (Sum.elim j j') v → ℂ) :
    Module.End ℂ (PureSpace d V E) :=
  sectorOp (labelBasis d V E) j j' (blockSpinNetwork d Λ j j' T)

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] [DecidableEq V] in
/-- **An operator spin network in the representation basis**: the operator
`Ψ ↦ Σ_{a, a'} (Π_v T_v(c_v)) ⟨j', a'|Ψ⟩ |j, a⟩`, the tensor at `v` evaluated on the indices
`c_v` of the ket and the reversed bra at `v`. -/
theorem operatorSpinNetwork_apply (j j' : E → ι)
    (T : ∀ v, VertexIdx (Λ.sum Λ.reverse) d (Sum.elim j j') v → ℂ) (Ψ : PureSpace d V E) :
    operatorSpinNetwork d Λ j j' T Ψ =
      ∑ a, ∑ a', ((∏ v, T v (vertexEquiv (Λ.sum Λ.reverse) (Sum.elim j j')
          ((ketBraIdxEquiv d j j').symm (a, a')) v)) * coeff d V E j' Ψ a') •
        labelBasis d V E ⟨j, a⟩ := by
  rw [operatorSpinNetwork, sectorOp_apply]
  rfl

/-- **Operator spin networks commute with every gauge transformation**, for intertwiners of the
doubled vertex representations at every vertex, and have one nonzero block. -/
theorem operatorSpinNetwork_mem_invariantOperators (j j' : E → ι)
    {T : ∀ v, VertexIdx (Λ.sum Λ.reverse) d (Sum.elim j j') v → ℂ}
    (hT : ∀ v, T v ∈ intertwiners (Λ.sum Λ.reverse) D (Sum.elim j j') v) :
    operatorSpinNetwork d Λ j j' T ∈ invariantOperators C Λ :=
  sectorOp_mem_invariantOperators C Λ (blockSpinNetwork_mem_blockIntertwiners Λ D j j' hT)

/-- **Operator spin networks span the gauge-invariant operators with finitely many nonzero
blocks**: every operator with finitely many nonzero blocks commuting with every gauge
transformation is a finite combination of operator spin networks of pairs of labellings `(j, j')`
with intertwiners of `vertexRep(j) ⊗ vertexRep(j')^∨` at every vertex, for any group and any
family of representations. -/
theorem invariantOperators_eq_span_operatorSpinNetwork :
    invariantOperators C Λ =
      Submodule.span ℂ {O | ∃ (j j' : E → ι)
        (T : ∀ v, VertexIdx (Λ.sum Λ.reverse) d (Sum.elim j j') v → ℂ),
        (∀ v, T v ∈ intertwiners (Λ.sum Λ.reverse) D (Sum.elim j j') v) ∧
          O = operatorSpinNetwork d Λ j j' T} := by
  refine le_antisymm (fun O hO ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [eq_sum_sectorOp _ hO.1]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    have hp := (commute_gauge_iff_mem_blockIntertwiners C Λ O).mp hO.2 p.1 p.2
    rw [blockIntertwiners_eq_span] at hp
    have h := Submodule.apply_mem_span_image_of_mem_span (sectorOp (labelBasis d V E) p.1 p.2) hp
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨p.1, p.2, T, hT, rfl⟩
  · rintro _ ⟨j, j', T, hT, rfl⟩
    exact operatorSpinNetwork_mem_invariantOperators C Λ j j' hT

/-- **Every gauge-invariant operator is, block by block, a combination of operator spin
networks**: a linear operator, finite in its blocks or not, commutes with every gauge
transformation exactly when, for every pair of labellings `(j, j')`, the operator of its block
`Σ_{a, a'} ⟨j, a| O |j', a'⟩ |j, a⟩⟨j', a'|` is a finite combination of operator spin networks
of `(j, j')`. For an operator with infinitely many nonzero blocks, such as the electric term of
the Kogut–Susskind Hamiltonian, `O` is the formal sum of these block operators. -/
theorem commute_gauge_iff_sectorOp_mem_span (O : Module.End ℂ (PureSpace d V E)) :
    (∀ k : V → G, Commute ((pureSystem C Λ).gauge k : Module.End ℂ (PureSpace d V E)) O) ↔
      ∀ j j' : E → ι, sectorOp (labelBasis d V E) j j' (sectorBlock (labelBasis d V E) j j' O) ∈
        Submodule.span ℂ {O' | ∃ T : ∀ v, VertexIdx (Λ.sum Λ.reverse) d (Sum.elim j j') v → ℂ,
          (∀ v, T v ∈ intertwiners (Λ.sum Λ.reverse) D (Sum.elim j j') v) ∧
            O' = operatorSpinNetwork d Λ j j' T} := by
  rw [commute_gauge_iff_mem_blockIntertwiners C Λ]
  refine forall₂_congr fun j j' ↦ ?_
  rw [blockIntertwiners_eq_span]
  constructor
  · intro h
    have h' := Submodule.apply_mem_span_image_of_mem_span (sectorOp (labelBasis d V E) j j') h
    refine Submodule.span_mono ?_ h'
    rintro _ ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨T, hT, rfl⟩
  · intro h
    have h' := Submodule.apply_mem_span_image_of_mem_span (sectorBlock (labelBasis d V E) j j') h
    rw [sectorBlock_sectorOp] at h'
    refine Submodule.span_mono ?_ h'
    rintro _ ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨T, hT, sectorBlock_sectorOp _ j j' _⟩

end RepBasis

end LGT

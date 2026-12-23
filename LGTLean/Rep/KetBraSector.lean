/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.LatticeSum
import LGTLean.Rep.VertexRepresentation

/-!
# Blocks of operators as arrays of the ket and the reversed bra

Let `D_J : G →* M_{d_J}(ℂ)` be a family of matrix representations of a group `G`, and let a
labelling `j : E → ι` of the links of a finite lattice `Λ` carry the sector action
`S_j(k) = ⊗_e D^∨_{j_e}(k_{s(e)}) ⊗ D_{j_e}(k_{t(e)})` (`LGT.sectorGauge`) on the coefficient
arrays `c(a)`, `a_e = (m_e, n_e)`. An operator maps the sector of a labelling `j'` (the bra)
into the sector of `j` (the ket) by a block `M`, which a gauge transformation sends to
`S_j(k) M S_{j'}(k)⁻¹`, the action of `S_j(k) ⊗ S_{j'}^∨(k)` on `M` as a function of its row and
column indices.

On the lattice `Λ.sum Λ.reverse`, with a ket copy of every link and a reversed bra copy, a
labelling is a pair `(j, j')` and its indices are those of the ket and of the bra, the row and
column indices of the reversed copy of a link being the column and row indices of the bra
(`LGT.ketBraIdxEquiv`): the contragredient of `D^∨(k_{s(e)}) ⊗ D(k_{t(e)})` is
`D(k_{s(e)}) ⊗ D^∨(k_{t(e)})`, which is the action on the reversed link with its indices
exchanged. Hence:

* `S_j ⊗ S_{j'}^∨` is the sector action of `Λ.sum Λ.reverse` for the labelling `(j, j')`
  (`LGT.sectorGauge_sum_reverse`), and a block intertwines the sector actions exactly when it is an
  invariant array of the sector `(j, j')` of `Λ.sum Λ.reverse`
  (`LGT.mem_repIntertwiners_sectorGauge_iff`);
* the vertex representation of `Λ.sum Λ.reverse` at `v` is the vertex representation
  `⊗_{e out} D^∨_{j_e} ⊗ ⊗_{e in} D_{j_e}` of `j` times the contragredient
  `⊗_{e out} D_{j'_e} ⊗ ⊗_{e in} D^∨_{j'_e}` of that of `j'` (`LGT.vertexRep_sum_reverse`), and its
  intertwiners are those of `vertexRep_v(j) ⊗ vertexRep_v(j')^∨`
  (`LGT.ketBraIntertwiners`, `LGT.intertwiners_sum_reverse`).

These identities serve the operators of a finite group in the group-element basis, which are
wave functions on the configurations of `Λ.sum Λ.reverse`
(`LGTLean/Realization/GroupElementOperatorSpinNetwork.lean`). The span and the dimension of the
intertwining blocks need no doubled lattice (`LGT.repIntertwiners_sectorGauge_eq_span` in
`LGTLean/Rep/VertexRepresentation.lean`). Nothing here assumes the group finite or the
representations unitary or irreducible.

## Sources

Zohar and Burrello, arXiv:1409.3085v2: the left and right actions on the link (lines 105–110)
and the gauge transformation `gaugetr` (lines 356–370). Haegeman et al., arXiv:1407.1025v2,
line 171, relate the projector onto the gauge-invariant subspace to spin networks (citing Baez,
arXiv:gr-qc/9411007). The block form of gauge invariance of operators is not displayed in the
sources.

## Main definitions

* `LGT.ketBraIdxEquiv` — the indices of the ket and of the reversed bra.
* `LGT.vertexKetBraEquiv`, `LGT.legKetBraEquiv` — the tensor indices and the link ends at a vertex
  of `Λ.sum Λ.reverse`, those of the ket and of the bra.
-/

open Matrix

noncomputable section

namespace LGT

variable {G : Type*} [Group G] {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
  [∀ J, DecidableEq (d J)] {V E : Type*} [Fintype E] [DecidableEq E] (Λ : Lattice V E)

/-! ### Indices of the ket and the reversed bra -/

variable (d) in
/-- **The indices of the ket and the bra**: a pair of indices `b_x` of `D_{J_x}` on every link `x`
of `Λ.sum Λ.reverse`, for the labelling `J = (j, j')`, is the index `a_e = b_e` of the ket and the
index `a'_e = (n, m)` of the bra when `b_ē = (m, n)` on the reversed copy `ē` of `e`: reversing
the link exchanges its row and column indices. -/
def ketBraIdxEquiv (j j' : E → ι) :
    (∀ x : E ⊕ E, d (Sum.elim j j' x) × d (Sum.elim j j' x)) ≃
      (∀ e, d (j e) × d (j e)) × (∀ e, d (j' e) × d (j' e)) where
  toFun b := (fun e ↦ b (.inl e), fun e ↦ (b (.inr e)).swap)
  invFun p
    | .inl e => p.1 e
    | .inr e => (p.2 e).swap
  left_inv b := by
    funext x
    cases x <;> rfl
  right_inv p := rfl

variable (D : ∀ J, G →* Matrix (d J) (d J) ℂ)

/-- **The sector action of the ket and the reversed bra is the sector action on the ket times
the contragredient of the sector action on the bra**: for the labelling `(j, j')` of
`Λ.sum Λ.reverse`, `sectorGauge` is `S_j(k) ⊗ S_{j'}^∨(k)` with `S = sectorGauge` of `Λ`, read
through the ket and bra indices (`LGT.ketBraIdxEquiv`). Accordingly, at every vertex the
representation `LGT.vertexRep` of `Λ.sum Λ.reverse` is
`⊗_{e out} D^∨_{j_e} ⊗ ⊗_{e in} D_{j_e} ⊗ ⊗_{e out} D_{j'_e} ⊗ ⊗_{e in} D^∨_{j'_e}`, the vertex
representation of `j` times the contragredient of that of `j'`. -/
theorem sectorGauge_sum_reverse (j j' : E → ι) (k : V → G) :
    sectorGauge D (Λ.sum Λ.reverse) (Sum.elim j j') k =
      (kroneckerHom (sectorGauge D Λ j) (dualHom (sectorGauge D Λ j')) k).submatrix
        (ketBraIdxEquiv d j j') (ketBraIdxEquiv d j j') := by
  ext b b'
  simp only [kroneckerHom_apply, sectorGauge_apply, piKronecker_apply, kroneckerMap_apply,
    submatrix_apply, dualHom_apply, transpose_apply, Fintype.prod_sum_type, Pi.inv_apply]
  congr 1
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [inv_inv]
  exact mul_comm (G := ℂ) _ _

/-- **A block intertwines the sector actions exactly when it is an invariant array of the ket and
the reversed bra**, under the sector action of `Λ.sum Λ.reverse` for the labelling `(j, j')`. -/
theorem mem_repIntertwiners_sectorGauge_iff {j j' : E → ι}
    (M : Matrix (∀ e, d (j e) × d (j e)) (∀ e, d (j' e) × d (j' e)) ℂ) :
    M ∈ repIntertwiners (sectorGauge D Λ j) (sectorGauge D Λ j') ↔
      (fun b ↦ M (ketBraIdxEquiv d j j' b).1 (ketBraIdxEquiv d j j' b).2) ∈
        (mulVecRepresentation (sectorGauge D (Λ.sum Λ.reverse) (Sum.elim j j'))).invariants := by
  rw [mem_repIntertwiners_iff,
    invariants_eq_comap_of_eq_submatrix _ (sectorGauge_sum_reverse Λ D j j')]
  rfl

/-! ### The doubled vertex representation -/

section Vertex

omit [Fintype E] [DecidableEq E] in
variable (d) in
/-- **The indices at a vertex of the ket and the reversed bra**: a tensor index at `v` of
`Λ.sum Λ.reverse` for the labelling `(j, j')` is a pair of tensor indices at `v` of `Λ`, one for
`j` (the ket copies of the links) and one for `j'` (the reversed bra copies; an outgoing link of
`Λ` is an incoming link of the reversed lattice and conversely). -/
def vertexKetBraEquiv (j j' : E → ι) (v : V) :
    VertexIdx (Λ.sum Λ.reverse) d (Sum.elim j j') v ≃ VertexIdx Λ d j v × VertexIdx Λ d j' v where
  toFun c := (fun
      | .inl e => c (.inl ⟨.inl e.val, e.property⟩)
      | .inr e => c (.inr ⟨.inl e.val, e.property⟩),
    fun
      | .inl e => c (.inr ⟨.inr e.val, e.property⟩)
      | .inr e => c (.inl ⟨.inr e.val, e.property⟩))
  invFun p
    | .inl ⟨.inl e, h⟩ => p.1 (.inl ⟨e, h⟩)
    | .inr ⟨.inl e, h⟩ => p.1 (.inr ⟨e, h⟩)
    | .inl ⟨.inr e, h⟩ => p.2 (.inr ⟨e, h⟩)
    | .inr ⟨.inr e, h⟩ => p.2 (.inl ⟨e, h⟩)
  left_inv c := by
    funext x
    rcases x with ⟨e | e, h⟩ | ⟨e | e, h⟩ <;> rfl
  right_inv p := by
    refine Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_) <;>
      rcases x with ⟨e, h⟩ | ⟨e, h⟩ <;> rfl

omit [Fintype E] [DecidableEq E] in
/-- The link ends at `v` of `Λ.sum Λ.reverse`: those of the ket copies and those of the reversed
bra copies of the links of `Λ`. -/
def legKetBraEquiv (v : V) : Leg (Λ.sum Λ.reverse) v ≃ Leg Λ v ⊕ Leg Λ v where
  toFun
    | .inl ⟨.inl e, h⟩ => .inl (.inl ⟨e, h⟩)
    | .inr ⟨.inl e, h⟩ => .inl (.inr ⟨e, h⟩)
    | .inl ⟨.inr e, h⟩ => .inr (.inr ⟨e, h⟩)
    | .inr ⟨.inr e, h⟩ => .inr (.inl ⟨e, h⟩)
  invFun
    | .inl (.inl e) => .inl ⟨.inl e.val, e.property⟩
    | .inl (.inr e) => .inr ⟨.inl e.val, e.property⟩
    | .inr (.inr e) => .inl ⟨.inr e.val, e.property⟩
    | .inr (.inl e) => .inr ⟨.inr e.val, e.property⟩
  left_inv x := by rcases x with ⟨e | e, h⟩ | ⟨e | e, h⟩ <;> rfl
  right_inv y := by rcases y with (⟨e, h⟩ | ⟨e, h⟩) | (⟨e, h⟩ | ⟨e, h⟩) <;> rfl

variable [DecidableEq V]

/-- **The vertex representation of the ket and the reversed bra is
`vertexRep(j) ⊗ vertexRep(j')^∨`**: at every vertex, the representation `LGT.vertexRep` of
`Λ.sum Λ.reverse` for the labelling `(j, j')` is the vertex representation of `j` times the
contragredient of that of `j'`, read through `LGT.vertexKetBraEquiv`. -/
theorem vertexRep_sum_reverse (j j' : E → ι) (v : V) (h : G) :
    vertexRep (Λ.sum Λ.reverse) D (Sum.elim j j') v h =
      (kroneckerHom (vertexRep Λ D j v) (dualHom (vertexRep Λ D j' v)) h).submatrix
        (vertexKetBraEquiv d Λ j j' v) (vertexKetBraEquiv d Λ j j' v) := by
  ext c c'
  simp only [kroneckerHom_apply, vertexRep_apply, piKronecker_apply, submatrix_apply,
    kroneckerMap_apply, dualHom_apply, transpose_apply]
  rw [← (legKetBraEquiv Λ v).symm.prod_comp, Fintype.prod_sum_type]
  congr 1 <;> refine Finset.prod_congr rfl fun x _ ↦ ?_ <;> rcases x with ⟨e, hx⟩ | ⟨e, hx⟩
  · rfl
  · rfl
  · change D (j' e) h _ _ = (D (j' e) h⁻¹⁻¹)ᵀᵀ _ _
    rw [inv_inv, transpose_transpose]
    rfl
  · rfl

/-- **The intertwiners of the ket and the reversed bra at a vertex are the invariants of
`vertexRep(j) ⊗ vertexRep(j')^∨`** (`LGT.ketBraIntertwiners`), read through
`LGT.vertexKetBraEquiv`. -/
theorem intertwiners_sum_reverse (j j' : E → ι) (v : V) :
    intertwiners (Λ.sum Λ.reverse) D (Sum.elim j j') v =
      (ketBraIntertwiners Λ D j j' v).comap
        (LinearEquiv.funCongrLeft ℂ ℂ (vertexKetBraEquiv d Λ j j' v).symm : _ →ₗ[ℂ] _) :=
  invariants_eq_comap_of_eq_submatrix _ (vertexRep_sum_reverse Λ D j j' v)

end Vertex

end LGT

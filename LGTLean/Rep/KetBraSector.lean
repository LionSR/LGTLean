/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.LatticeSum
import LGTLean.Rep.VertexRepresentation

/-!
# Blocks of operators between two sectors

Let `D_J : G →* M_{d_J}(ℂ)` be a family of matrix representations of a group `G`, and let a
labelling `j : E → ι` of the links of a finite lattice `Λ` carry the sector action
`S_j(k) = ⊗_e D^∨_{j_e}(k_{s(e)}) ⊗ D_{j_e}(k_{t(e)})` (`LGT.sectorGauge`) on the coefficient
arrays `c(a)`, `a_e = (m_e, n_e)`. An operator maps the sector of a labelling `j'` (the bra)
into the sector of `j` (the ket) by a **block**, a matrix `M` with rows indexed by the indices `a`
of `j` and columns by the indices `a'` of `j'`. The conjugation by a gauge transformation
sends `M` to `S_j(k) M S_{j'}(k)⁻¹`.

**The block as a state of the ket and the reversed bra.** Reading `M` as a function of its row
and column indices, the conjugation is the action of `S_j(k) ⊗ S_{j'}^∨(k)`. On the lattice
`Λ.sum Λ.reverse`, with a ket copy of every link and a reversed bra copy, a labelling is a pair
`(j, j')` and its indices are those of the ket and of the bra, the row and column indices of the
reversed copy of a link being the column and row indices of the bra (`LGT.ketBraIdxEquiv`):
the contragredient of `D^∨(k_{s(e)}) ⊗ D(k_{t(e)})` is `D(k_{s(e)}) ⊗ D^∨(k_{t(e)})`, which is the
action on the reversed link with its indices exchanged. Hence `S_j ⊗ S_{j'}^∨` is the sector
action of `Λ.sum Λ.reverse` for the labelling `(j, j')` (`LGT.sectorGauge_sum_reverse`), and

* a block **intertwines** the sector actions, `S_j(k) M = M S_{j'}(k)` for every `k`
  (`LGT.blockIntertwiners`), exactly when it is an invariant array of the sector `(j, j')` of
  `Λ.sum Λ.reverse` (`LGT.mem_blockIntertwiners_iff`);
* equivalently, with its indices regrouped by vertices, it is invariant under the product over the
  vertices of the vertex representations of `Λ.sum Λ.reverse`
  (`LGT.mem_blockIntertwiners_iff_vertexRep`); at `v` this is the vertex representation
  `⊗_{e out} D^∨_{j_e} ⊗ ⊗_{e in} D_{j_e}` of `j` times the contragredient
  `⊗_{e out} D_{j'_e} ⊗ ⊗_{e in} D^∨_{j'_e}` of that of `j'`, `vertexRep(j) ⊗ vertexRep(j')^∨`
  (`LGT.vertexKetBraRep`, `LGT.vertexRep_sum_reverse`), whose invariants are the intertwiners
  from the vertex representation of `j'` to that of `j` (`LGT.intertwiners_sum_reverse`);
* the intertwining blocks are spanned by the **block spin networks**
  `M(a, a') = Π_v T_v((a, a')|_v)` of intertwiners `T_v` of these vertex representations
  (`LGT.blockIntertwiners_eq_span`), and their dimension is `Π_v dim Inv_v(j, j')`
  (`LGT.finrank_blockIntertwiners`).

Nothing here assumes the group finite or the representations unitary or irreducible: the
statements serve the operators of a finite group in the group-element basis
(`LGTLean/Realization/GroupElementOperatorSpinNetwork.lean`) and the operators of any group in the
representation basis, `SU(2)` with all spins included
(`LGTLean/Realization/RepresentationBasisOperatorSpinNetwork.lean`).

## Sources

Zohar and Burrello, arXiv:1409.3085v2: the left and right actions on the link (lines 105–110)
and the gauge transformation `gaugetr` (lines 356–370). Haegeman et al., arXiv:1407.1025v2,
line 171, relate the projector onto the gauge-invariant subspace to spin networks (citing Baez,
arXiv:gr-qc/9411007). The block form of gauge invariance of operators is not displayed in the
sources.

## Main definitions

* `LGT.ketBraIdxEquiv` — the indices of the ket and of the reversed bra.
* `LGT.ketBraVec` — a block as an array of the ket and the reversed bra.
* `LGT.blockIntertwiners` — the blocks intertwining the sector actions.
* `LGT.vertexKetBraEquiv`, `LGT.legKetBraEquiv` — the tensor indices and the link ends at a vertex
  of `Λ.sum Λ.reverse`, those of the ket and of the bra.
* `LGT.vertexKetBraRep` — `vertexRep(j) ⊗ vertexRep(j')^∨` at a vertex.
* `LGT.blockSpinNetwork` — the block of a family of tensors at the vertices of `Λ.sum Λ.reverse`.
-/

open Matrix
open scoped Kronecker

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

omit [DecidableEq E] in
variable (d) in
/-- **A block as an array of the ket and the reversed bra**: `M ↦ (b ↦ M(a, a'))` with `(a, a')`
the ket and bra indices of `b`. -/
def ketBraVec (j j' : E → ι) :
    Matrix (∀ e, d (j e) × d (j e)) (∀ e, d (j' e) × d (j' e)) ℂ ≃ₗ[ℂ]
      ((∀ x : E ⊕ E, d (Sum.elim j j' x) × d (Sum.elim j j' x)) → ℂ) where
  toFun M b := M (ketBraIdxEquiv d j j' b).1 (ketBraIdxEquiv d j j' b).2
  invFun F a a' := F ((ketBraIdxEquiv d j j').symm (a, a'))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv M := by
    ext a a'
    simp
  right_inv F := by
    funext b
    simp

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [Fintype E] [DecidableEq E] in
theorem ketBraVec_apply (j j' : E → ι)
    (M : Matrix (∀ e, d (j e) × d (j e)) (∀ e, d (j' e) × d (j' e)) ℂ)
    (b : ∀ x : E ⊕ E, d (Sum.elim j j' x) × d (Sum.elim j j' x)) :
    ketBraVec d j j' M b = M (ketBraIdxEquiv d j j' b).1 (ketBraIdxEquiv d j j' b).2 :=
  rfl

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [Fintype E] [DecidableEq E] in
theorem ketBraVec_symm_apply (j j' : E → ι)
    (F : (∀ x : E ⊕ E, d (Sum.elim j j' x) × d (Sum.elim j j' x)) → ℂ)
    (a : ∀ e, d (j e) × d (j e)) (a' : ∀ e, d (j' e) × d (j' e)) :
    (ketBraVec d j j').symm F a a' = F ((ketBraIdxEquiv d j j').symm (a, a')) :=
  rfl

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
      (sectorGauge D Λ j k ⊗ₖ dualHom (sectorGauge D Λ j') k).submatrix (ketBraIdxEquiv d j j')
        (ketBraIdxEquiv d j j') := by
  ext b b'
  simp only [sectorGauge_apply, piKronecker_apply, kroneckerMap_apply, submatrix_apply,
    dualHom_apply, transpose_apply, Fintype.prod_sum_type, Pi.inv_apply]
  congr 1
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [inv_inv]
  exact mul_comm (G := ℂ) _ _

/-! ### Intertwining blocks -/

/-- **The blocks intertwining the sector actions** of the labellings `j` of the ket and `j'` of
the bra: the matrices `M` with `S_j(k) M = M S_{j'}(k)` for every gauge transformation `k`. -/
def blockIntertwiners (j j' : E → ι) :
    Submodule ℂ (Matrix (∀ e, d (j e) × d (j e)) (∀ e, d (j' e) × d (j' e)) ℂ) where
  carrier := {M | ∀ k : V → G, sectorGauge D Λ j k * M = M * sectorGauge D Λ j' k}
  add_mem' {M M'} hM hM' k := by
    rw [Matrix.mul_add, Matrix.add_mul, hM k, hM' k]
  zero_mem' k := by rw [Matrix.mul_zero, Matrix.zero_mul]
  smul_mem' c M hM k := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hM k]

theorem mem_blockIntertwiners {j j' : E → ι}
    (M : Matrix (∀ e, d (j e) × d (j e)) (∀ e, d (j' e) × d (j' e)) ℂ) :
    M ∈ blockIntertwiners Λ D j j' ↔
      ∀ k : V → G, sectorGauge D Λ j k * M = M * sectorGauge D Λ j' k :=
  Iff.rfl

/-- **A block intertwines the sector actions exactly when it is an invariant array of the ket and
the reversed bra**, under the sector action of `Λ.sum Λ.reverse` for the labelling `(j, j')`. -/
theorem mem_blockIntertwiners_iff {j j' : E → ι}
    (M : Matrix (∀ e, d (j e) × d (j e)) (∀ e, d (j' e) × d (j' e)) ℂ) :
    M ∈ blockIntertwiners Λ D j j' ↔
      ketBraVec d j j' M ∈
        (mulVecRepresentation (sectorGauge D (Λ.sum Λ.reverse) (Sum.elim j j'))).invariants := by
  have hvec : ∀ k : V → G, mulVecRepresentation (sectorGauge D (Λ.sum Λ.reverse) (Sum.elim j j'))
        k (ketBraVec d j j' M) =
      (fun p ↦ (sectorGauge D Λ j k * M * sectorGauge D Λ j' k⁻¹) p.1 p.2) ∘
        ketBraIdxEquiv d j j' := fun k ↦ by
    rw [mulVecRepresentation_apply, sectorGauge_sum_reverse, submatrix_mulVec_equiv,
      ← kronecker_dualHom_mulVec]
    congr 2
  have hM : ∀ k : V → G, sectorGauge D Λ j k * M * sectorGauge D Λ j' k⁻¹ = M ↔
      sectorGauge D Λ j k * M = M * sectorGauge D Λ j' k := fun k ↦ by
    constructor
    · intro h
      calc sectorGauge D Λ j k * M
          = sectorGauge D Λ j k * M * sectorGauge D Λ j' k⁻¹ * sectorGauge D Λ j' k := by
            rw [Matrix.mul_assoc (sectorGauge D Λ j k * M), ← map_mul, inv_mul_cancel, map_one,
              Matrix.mul_one]
        _ = M * sectorGauge D Λ j' k := by rw [h]
    · intro h
      rw [h, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  simp only [Representation.mem_invariants, hvec, mem_blockIntertwiners]
  refine forall_congr' fun k ↦ ?_
  rw [← hM]
  change _ ↔ _ ∘ _ = (fun p ↦ M p.1 p.2) ∘ ketBraIdxEquiv d j j'
  rw [(ketBraIdxEquiv d j j').surjective.injective_comp_right.eq_iff]
  constructor
  · intro h
    rw [h]
  · intro h
    ext a a'
    exact congrFun h (a, a')

/-- The intertwining blocks are the invariant arrays of the ket and the reversed bra, pulled back
along `LGT.ketBraVec`. -/
theorem blockIntertwiners_eq_comap (j j' : E → ι) :
    blockIntertwiners Λ D j j' =
      (mulVecRepresentation (sectorGauge D (Λ.sum Λ.reverse) (Sum.elim j j'))).invariants.comap
        (ketBraVec d j j' : _ →ₗ[ℂ] _) := by
  ext M
  exact mem_blockIntertwiners_iff Λ D M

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
      (vertexRep Λ D j v h ⊗ₖ dualHom (vertexRep Λ D j' v) h).submatrix
        (vertexKetBraEquiv d Λ j j' v) (vertexKetBraEquiv d Λ j j' v) := by
  ext c c'
  simp only [vertexRep_apply, piKronecker_apply, submatrix_apply, kroneckerMap_apply,
    dualHom_apply, transpose_apply]
  rw [← (legKetBraEquiv Λ v).symm.prod_comp, Fintype.prod_sum_type]
  congr 1 <;> refine Finset.prod_congr rfl fun x _ ↦ ?_ <;> rcases x with ⟨e, hx⟩ | ⟨e, hx⟩
  · rfl
  · rfl
  · change D (j' e) h _ _ = (D (j' e) h⁻¹⁻¹)ᵀᵀ _ _
    rw [inv_inv, transpose_transpose]
    rfl
  · rfl

/-- **The representation `vertexRep(j) ⊗ vertexRep(j')^∨` at a vertex**: `h` acts on the pairs of
tensor indices at `v` by the vertex representation of `j` on the first and the contragredient of
that of `j'` on the second. Its invariants are the intertwiners from the vertex representation of
`j'` to that of `j`. -/
def vertexKetBraRep (j j' : E → ι) (v : V) :
    G →* Matrix (VertexIdx Λ d j v × VertexIdx Λ d j' v) (VertexIdx Λ d j v × VertexIdx Λ d j' v)
      ℂ where
  toFun h := vertexRep Λ D j v h ⊗ₖ dualHom (vertexRep Λ D j' v) h
  map_one' := by simp
  map_mul' h h' := by rw [map_mul, map_mul, mul_kronecker_mul]

theorem vertexKetBraRep_apply (j j' : E → ι) (v : V) (h : G) :
    vertexKetBraRep Λ D j j' v h = vertexRep Λ D j v h ⊗ₖ dualHom (vertexRep Λ D j' v) h :=
  rfl

/-- **The intertwiners of the ket and the reversed bra at a vertex are the invariants of
`vertexRep(j) ⊗ vertexRep(j')^∨`** (`LGT.vertexKetBraRep`), read through
`LGT.vertexKetBraEquiv`. -/
theorem intertwiners_sum_reverse (j j' : E → ι) (v : V) :
    intertwiners (Λ.sum Λ.reverse) D (Sum.elim j j') v =
      (mulVecRepresentation (vertexKetBraRep Λ D j j' v)).invariants.comap
        (LinearEquiv.funCongrLeft ℂ ℂ (vertexKetBraEquiv d Λ j j' v).symm : _ →ₗ[ℂ] _) := by
  ext T
  simp only [intertwiners, Submodule.mem_comap, Representation.mem_invariants,
    mulVecRepresentation_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply,
    vertexRep_sum_reverse, vertexKetBraRep_apply]
  refine forall_congr' fun h ↦ ?_
  rw [submatrix_mulVec_equiv]
  exact (Equiv.eq_comp_symm _ _ _).symm

end Vertex

variable [DecidableEq V] [Fintype V]

/-- **A block intertwines the sector actions exactly when, with its indices regrouped by
vertices, it is invariant under the product of the doubled vertex representations**: at `v` the
representation `LGT.vertexRep` of `Λ.sum Λ.reverse` for the labelling `(j, j')`, which is
`⊗_{e out} D^∨_{j_e} ⊗ ⊗_{e in} D_{j_e}` on the ket times its contragredient
`⊗_{e out} D_{j'_e} ⊗ ⊗_{e in} D^∨_{j'_e}` on the bra. -/
theorem mem_blockIntertwiners_iff_vertexRep {j j' : E → ι}
    (M : Matrix (∀ e, d (j e) × d (j e)) (∀ e, d (j' e) × d (j' e)) ℂ) :
    M ∈ blockIntertwiners Λ D j j' ↔
      (fun c ↦ ketBraVec d j j' M ((vertexEquiv (Λ.sum Λ.reverse) (Sum.elim j j')).symm c)) ∈
        (mulVecRepresentation
          (piKroneckerHom fun v ↦ vertexRep (Λ.sum Λ.reverse) D (Sum.elim j j') v)).invariants := by
  rw [mem_blockIntertwiners_iff, invariants_sectorGauge_eq_map, Submodule.mem_map_equiv]
  rfl

variable (d) in
/-- **The block spin network** of a pair of labellings `(j, j')` and a family `T` of tensors at the
vertices of `Λ.sum Λ.reverse`: the block `M(a, a') = Π_v T_v(c_v)`, with `c_v` the indices of the
ket and of the reversed bra at `v`. -/
def blockSpinNetwork (j j' : E → ι)
    (T : ∀ v, VertexIdx (Λ.sum Λ.reverse) d (Sum.elim j j') v → ℂ) :
    Matrix (∀ e, d (j e) × d (j e)) (∀ e, d (j' e) × d (j' e)) ℂ :=
  (ketBraVec d j j').symm fun b ↦ ∏ v, T v (vertexEquiv (Λ.sum Λ.reverse) (Sum.elim j j') b v)

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [Fintype E] [DecidableEq E]
  [DecidableEq V] in
theorem blockSpinNetwork_apply (j j' : E → ι)
    (T : ∀ v, VertexIdx (Λ.sum Λ.reverse) d (Sum.elim j j') v → ℂ)
    (a : ∀ e, d (j e) × d (j e)) (a' : ∀ e, d (j' e) × d (j' e)) :
    blockSpinNetwork d Λ j j' T a a' =
      ∏ v, T v (vertexEquiv (Λ.sum Λ.reverse) (Sum.elim j j')
        ((ketBraIdxEquiv d j j').symm (a, a')) v) :=
  rfl

/-- **Block spin networks of intertwiners intertwine the sector actions.** -/
theorem blockSpinNetwork_mem_blockIntertwiners (j j' : E → ι)
    {T : ∀ v, VertexIdx (Λ.sum Λ.reverse) d (Sum.elim j j') v → ℂ}
    (hT : ∀ v, T v ∈ intertwiners (Λ.sum Λ.reverse) D (Sum.elim j j') v) :
    blockSpinNetwork d Λ j j' T ∈ blockIntertwiners Λ D j j' := by
  rw [mem_blockIntertwiners_iff, blockSpinNetwork, LinearEquiv.apply_symm_apply]
  exact prod_mem_invariants_sectorGauge _ D _ hT

/-- **The intertwining blocks are spanned by the block spin networks** of intertwiners of the
doubled vertex representations, for any group and any family of representations. -/
theorem blockIntertwiners_eq_span (j j' : E → ι) :
    blockIntertwiners Λ D j j' =
      Submodule.span ℂ {M | ∃ T : ∀ v, VertexIdx (Λ.sum Λ.reverse) d (Sum.elim j j') v → ℂ,
        (∀ v, T v ∈ intertwiners (Λ.sum Λ.reverse) D (Sum.elim j j') v) ∧
          M = blockSpinNetwork d Λ j j' T} := by
  rw [blockIntertwiners_eq_comap, invariants_sectorGauge_eq_span,
    Submodule.comap_equiv_eq_map_symm, Submodule.map_span]
  congr 1
  ext M
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨T, hT, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨_, ⟨T, hT, rfl⟩, rfl⟩

/-- **The dimension of the intertwining blocks** is `Π_v dim Inv_v(j, j')`, the product over the
vertices of the numbers of independent intertwiners of the doubled vertex representations. -/
theorem finrank_blockIntertwiners (j j' : E → ι) :
    Module.finrank ℂ (blockIntertwiners Λ D j j') =
      ∏ v, Module.finrank ℂ (intertwiners (Λ.sum Λ.reverse) D (Sum.elim j j') v) := by
  rw [blockIntertwiners_eq_comap, Submodule.comap_equiv_eq_map_symm,
    LinearEquiv.finrank_map_eq, finrank_invariants_sectorGauge]

end LGT

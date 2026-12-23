/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Rep.VertexRepresentation

/-!
# The gauge action on a sector with matter, vertex by vertex

Let a family `D_J : G →* M_{d_J}(ℂ)` of matrix representations of a group `G` label the blocks
of the link space `⊕_J V_J ⊗ V_J^*` in the representation basis, and let every vertex `v` carry a
finite-dimensional matter space with a basis indexed by `κ v`, on which `G` acts by a matrix
representation `Q_v` (the charge of the matter written in that basis). A state of the sector of
a labelling `j : E → ι` of the links is a coefficient array `c(m, a)`, `m_v ∈ κ v` the matter
state at every vertex and `a_e = (m_e, n_e)` a pair of indices of `D_{j_e}` on every link. A
gauge transformation `k : V → G` acts on it by

`k ↦ ⊗_v Q_v(k_v) ⊗ ⊗_e D^∨_{j_e}(k_{s(e)}) ⊗ D_{j_e}(k_{t(e)})` (`LGT.matterSectorGauge`).

Regrouping the indices by vertices (`LGT.matterVertexEquiv`: the matter index of `v` goes to
`v`, the row index of a link to its source and the column index to its target, as in
`LGT.vertexEquiv`), this is the Kronecker product over the vertices of the representations

`matterVertexRep_v(h) = Q_v(h) ⊗ ⊗_{e out of v} D^∨_{j_e}(h) ⊗ ⊗_{e into v} D_{j_e}(h)`

(`LGT.matterSectorGauge_eq_submatrix`), the vertex representation of the pure theory
(`LGT.vertexRep`) times the matter at `v`. Its invariant tensors are the **matter-carrying
intertwiners** `Inv_v(j)` at `v` (`LGT.matterIntertwiners`). Hence:

* the invariant arrays of a sector are spanned by the products `(m, a) ↦ Π_v T_v(m_v, a|_v)` of
  matter-carrying intertwiners (`LGT.invariants_matterSectorGauge_eq_span`), and their dimension
  is `Π_v dim Inv_v(j)` (`LGT.finrank_invariants_matterSectorGauge`);
* the blocks `M` from the sector of `j'` to that of `j` intertwining the sector actions are
  spanned by the products `Π_v T_v` of intertwiners `T_v` of
  `matterVertexRep_v(j) ⊗ matterVertexRep_v(j')^∨` at the vertices
  (`LGT.repIntertwiners_matterSectorGauge_eq_span`), and their dimension is
  `Π_v dim Inv_v(j, j')` (`LGT.finrank_repIntertwiners_matterSectorGauge`).

Both rest on the statements of `LGTLean/Rep/PiKroneckerRepresentation.lean` for representations
of a product group that become Kronecker products over the vertices after a regrouping of indices
(`Matrix.invariants_eq_span_of_eq_submatrix`, `Matrix.repIntertwiners_eq_span_of_eq_submatrix`).
Nothing here assumes the group finite or the representations unitary or irreducible.

The pure theory is the case of one matter state at every vertex with the trivial charge; its
statements on the coefficient arrays of the links alone are those of
`LGTLean/Rep/VertexRepresentation.lean`.

## Conventions

Links are oriented by `src` and `dst`, and the vertex transformation acts by the left translation
on outgoing links and by the right translation on incoming links (`docs/plan.md`, section 2.4),
which in the representation basis is the contragredient on the row index at the source and `D`
on the column index at the target. The matter at `v` transforms by `Q_v(k_v)`, the charge
`Θ^Q_{k_v}` of the matter of arXiv:1409.3085v2, lines 148–153.

## Sources

Zohar and Burrello, arXiv:1409.3085v2: the representation basis `Fourier` (lines 93–101), the
transformation of the matter (lines 148–153), and the gauge transformation `gaugetr` acting on
the links and the matter with the physical states `Θ_{g,n} |phys⟩ = |phys⟩` (lines 356–370).
Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 807–812, on the
gauge-invariant operators with matter. The vertex-by-vertex form with matter is not displayed in
the sources.

## Main definitions

* `LGT.matterSectorGauge` — the gauge action on the coefficient arrays of a sector with matter.
* `LGT.matterVertexEquiv`, `LGT.matterVertexRep`, `LGT.matterIntertwiners` — the regrouping by
  vertices, the representation `Q_v ⊗ vertexRep_v` at a vertex and its invariants.
* `LGT.matterKetBraIntertwiners` — the invariants of
  `matterVertexRep_v(j) ⊗ matterVertexRep_v(j')^∨`.
* `LGT.matterBlockSpinNetwork` — the block `Π_v T_v` of tensors at the vertices.
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace LGT

variable {G : Type*} [Group G] {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
  [∀ J, DecidableEq (d J)] {V E : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  {κ : V → Type*} [∀ v, Fintype (κ v)] [∀ v, DecidableEq (κ v)]
  (D : ∀ J, G →* Matrix (d J) (d J) ℂ) (Q : ∀ v, G →* Matrix (κ v) (κ v) ℂ) (Λ : Lattice V E)

/-- **The gauge action on the coefficient arrays of the sector `j` with matter**:
`k ↦ ⊗_v Q_v(k_v) ⊗ ⊗_e D^∨_{j_e}(k_{s(e)}) ⊗ D_{j_e}(k_{t(e)})`, the charge of the matter at
every vertex times the gauge action on the links (`LGT.sectorGauge`). -/
def matterSectorGauge (j : E → ι) :
    (V → G) →* Matrix ((∀ v, κ v) × ∀ e, d (j e) × d (j e))
      ((∀ v, κ v) × ∀ e, d (j e) × d (j e)) ℂ :=
  kroneckerHom (piKroneckerHom Q) (sectorGauge D Λ j)

theorem matterSectorGauge_apply (j : E → ι) (k : V → G) :
    matterSectorGauge D Q Λ j k = piKroneckerHom Q k ⊗ₖ sectorGauge D Λ j k :=
  rfl

variable (κ) in
/-- **Regrouping the indices of the matter and the links by vertices**: the matter index of `v`
goes to `v`, the row index of a link to its source and the column index to its target. -/
def matterVertexEquiv (j : E → ι) :
    (∀ v, κ v) × (∀ e, d (j e) × d (j e)) ≃ ∀ v, κ v × VertexIdx Λ d j v :=
  pairEquiv (Equiv.refl _) (vertexEquiv Λ j)

omit [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [∀ J, Fintype (d J)]
  [∀ J, DecidableEq (d J)] [∀ v, Fintype (κ v)] [∀ v, DecidableEq (κ v)] in
theorem matterVertexEquiv_apply (j : E → ι) (p : (∀ v, κ v) × (∀ e, d (j e) × d (j e)))
    (v : V) : matterVertexEquiv κ Λ j p v = (p.1 v, vertexEquiv Λ j p.2 v) :=
  rfl

/-- **The representation at a vertex with matter**,
`h ↦ Q_v(h) ⊗ ⊗_{e out} D^∨_{j_e}(h) ⊗ ⊗_{e in} D_{j_e}(h)` on the matter-carrying tensors at
`v`. -/
def matterVertexRep (j : E → ι) (v : V) :
    G →* Matrix (κ v × VertexIdx Λ d j v) (κ v × VertexIdx Λ d j v) ℂ :=
  kroneckerHom (Q v) (vertexRep Λ D j v)

/-- **The matter-carrying intertwiners at a vertex**: the invariant tensors `Inv_v(j)` of
`V_{Q_v} ⊗ ⊗_{e out} V_{j_e}^* ⊗ ⊗_{e in} V_{j_e}`. -/
def matterIntertwiners (j : E → ι) (v : V) :
    Submodule ℂ (κ v × VertexIdx Λ d j v → ℂ) :=
  (mulVecRepresentation (matterVertexRep D Q Λ j v)).invariants

/-- **The gauge action on a sector with matter is the product of the vertex representations with
matter**, after regrouping the indices by vertices. -/
theorem matterSectorGauge_eq_submatrix (j : E → ι) (k : V → G) :
    matterSectorGauge D Q Λ j k =
      (piKroneckerHom (fun v ↦ matterVertexRep D Q Λ j v) k).submatrix (matterVertexEquiv κ Λ j)
        (matterVertexEquiv κ Λ j) :=
  kroneckerHom_eq_submatrix (Equiv.refl _) (vertexEquiv Λ j) (fun _ ↦ by simp)
    (sectorGauge_eq_submatrix Λ D j) k

/-- **The invariant arrays of a sector with matter are spanned by the products of matter-carrying
intertwiners** `(m, a) ↦ Π_v T_v(m_v, a|_v)`, for any group and any representations. -/
theorem invariants_matterSectorGauge_eq_span (j : E → ι) :
    (mulVecRepresentation (matterSectorGauge D Q Λ j)).invariants =
      Submodule.span ℂ {c | ∃ T : ∀ v, κ v × VertexIdx Λ d j v → ℂ,
        (∀ v, T v ∈ matterIntertwiners D Q Λ j v) ∧
          c = fun p ↦ ∏ v, T v (matterVertexEquiv κ Λ j p v)} :=
  invariants_eq_span_of_eq_submatrix _ (matterSectorGauge_eq_submatrix D Q Λ j)

/-- **The dimension of the invariant arrays of a sector with matter** is `Π_v dim Inv_v(j)`. -/
theorem finrank_invariants_matterSectorGauge (j : E → ι) :
    Module.finrank ℂ (mulVecRepresentation (matterSectorGauge D Q Λ j)).invariants =
      ∏ v, Module.finrank ℂ (matterIntertwiners D Q Λ j v) :=
  finrank_invariants_of_eq_submatrix _ (matterSectorGauge_eq_submatrix D Q Λ j)

/-- **The intertwiners of the ket and the bra at a vertex with matter**: the invariant tensors of
`matterVertexRep_v(j) ⊗ matterVertexRep_v(j')^∨`, the intertwiners from the vertex
representation with matter of `j'` to that of `j`. -/
def matterKetBraIntertwiners (j j' : E → ι) (v : V) :
    Submodule ℂ ((κ v × VertexIdx Λ d j v) × (κ v × VertexIdx Λ d j' v) → ℂ) :=
  (mulVecRepresentation (kroneckerHom (matterVertexRep D Q Λ j v)
    (dualHom (matterVertexRep D Q Λ j' v)))).invariants

variable (d κ) in
/-- **The block spin network with matter** of a pair of labellings `(j, j')` and a family `T` of
tensors at the vertices, each a function of the matter-carrying indices at `v` of the ket and of
the bra: the block `M(p, p') = Π_v T_v(p|_v, p'|_v)`. -/
def matterBlockSpinNetwork (j j' : E → ι)
    (T : ∀ v, (κ v × VertexIdx Λ d j v) × (κ v × VertexIdx Λ d j' v) → ℂ) :
    Matrix ((∀ v, κ v) × ∀ e, d (j e) × d (j e)) ((∀ v, κ v) × ∀ e, d (j' e) × d (j' e)) ℂ :=
  Matrix.of fun p p' ↦ ∏ v, T v (matterVertexEquiv κ Λ j p v, matterVertexEquiv κ Λ j' p' v)

/-- **The intertwining blocks with matter are spanned by the block spin networks** of
intertwiners of `matterVertexRep_v(j) ⊗ matterVertexRep_v(j')^∨` at the vertices, for any group
and any representations. -/
theorem repIntertwiners_matterSectorGauge_eq_span (j j' : E → ι) :
    repIntertwiners (matterSectorGauge D Q Λ j) (matterSectorGauge D Q Λ j') =
      Submodule.span ℂ {M | ∃ T : ∀ v, (κ v × VertexIdx Λ d j v) × (κ v × VertexIdx Λ d j' v) → ℂ,
        (∀ v, T v ∈ matterKetBraIntertwiners D Q Λ j j' v) ∧
          M = matterBlockSpinNetwork d κ Λ j j' T} :=
  repIntertwiners_eq_span_of_eq_submatrix _ _ (matterSectorGauge_eq_submatrix D Q Λ j)
    (matterSectorGauge_eq_submatrix D Q Λ j')

/-- **The dimension of the intertwining blocks with matter** is `Π_v dim Inv_v(j, j')`, the
product over the vertices of the dimensions of the invariants of
`matterVertexRep_v(j) ⊗ matterVertexRep_v(j')^∨`. -/
theorem finrank_repIntertwiners_matterSectorGauge (j j' : E → ι) :
    Module.finrank ℂ
        (repIntertwiners (matterSectorGauge D Q Λ j) (matterSectorGauge D Q Λ j')) =
      ∏ v, Module.finrank ℂ (matterKetBraIntertwiners D Q Λ j j' v) :=
  finrank_repIntertwiners_of_eq_submatrix _ _ (matterSectorGauge_eq_submatrix D Q Λ j)
    (matterSectorGauge_eq_submatrix D Q Λ j')

end LGT

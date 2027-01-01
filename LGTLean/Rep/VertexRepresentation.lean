/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import LGTLean.Rep.PiKroneckerRepresentation

/-!
# The gauge action on a sector of the representation basis, vertex by vertex

Let a family `D_J : G →* M_{d_J}(ℂ)` of matrix representations of a group `G` label the blocks
of the link space `⊕_J V_J ⊗ V_J^*` in the representation basis, and fix a labelling
`j : E → ι` of the links of a finite lattice. The states of the sector `j` are the coefficient
arrays `c(a)`, `a_e = (m_e, n_e)` a pair of indices of `D_{j_e}` on every link. A gauge
transformation `k : V → G` acts on them by

`k ↦ ⊗_e D^∨_{j_e}(k_{s(e)}) ⊗ D_{j_e}(k_{t(e)})` (`LGT.sectorGauge`),

the contragredient `D^∨(h) = D(h⁻¹)ᵀ` at the source of every link on the row index and `D` at the
target on the column index. Regrouping the indices of all links by vertices (`LGT.vertexEquiv`:
the row index `m_e` goes to the source of `e`, the column index `n_e` to its target), this is the
Kronecker product over the vertices of the representations

`vertexRep_v(h) = ⊗_{e out of v} D^∨_{j_e}(h) ⊗ ⊗_{e into v} D_{j_e}(h)`

(`LGT.sectorGauge_eq_submatrix`). The invariant tensors of `vertexRep_v` are the
**intertwiners** `Inv_v(j)` at `v` (`LGT.intertwiners`). Since the invariants of a Kronecker
product of representations of a product group acting factorwise are spanned by products of
invariants, for any group (`Matrix.invariants_eq_span_of_eq_submatrix`), the invariant arrays of
the sector are spanned by the products `a ↦ Π_v T_v(a|_v)` of intertwiners
(`LGT.invariants_sectorGauge_eq_span`), and their dimension is `Π_v dim Inv_v(j)`
(`LGT.finrank_invariants_sectorGauge`). These arrays are the spin-network states of the sector.

An operator maps the sector of a labelling `j'` (the bra) into the sector of `j` (the ket) by a
**block**, a matrix `M` with rows indexed by the indices of `j` and columns by those of `j'`. The
blocks intertwining the sector actions, `S_j(k) M = M S_{j'}(k)` for every `k` with
`S = LGT.sectorGauge`, are spanned in the same way by the **block spin networks**
`M(a, a') = Π_v T_v(a|_v, a'|_v)` with `T_v` in the invariants `Inv_v(j, j')` of
`vertexRep_v(j) ⊗ vertexRep_v(j')^∨` (`LGT.ketBraIntertwiners`, `LGT.blockSpinNetwork`,
`LGT.repIntertwiners_sectorGauge_eq_span`), and their dimension is `Π_v dim Inv_v(j, j')`
(`LGT.finrank_repIntertwiners_sectorGauge`).

Nothing here assumes the group finite, the representations unitary or irreducible, or the family
of representations complete: the statements serve the finite groups in the group-element basis
(`LGTLean/Realization/GroupElementSpinNetwork.lean`) and every family in the representation
basis, `SU(2)` with all spins included
(`LGTLean/Realization/RepresentationBasisSpinNetwork.lean`).

## Conventions

Links are oriented by `src` and `dst`; a loop at `v` contributes two link ends at `v`. The vertex
transformation acts by the left translation on outgoing links and by the right translation on
incoming links (`docs/plan.md`, section 2.4), which in the representation basis is the
contragredient on the row index at the source and `D` on the column index at the target, as in
`LGT.RepBasis.leftHom` and `LGT.RepBasis.rightHom`. An intertwiner at `v` is thus an invariant
vector of `⊗_{e out} V_{j_e}^* ⊗ ⊗_{e in} V_{j_e}`, written in coordinates.

## Sources

Zohar and Burrello, arXiv:1409.3085v2: the representation basis `Fourier` (lines 93–101), the
left and right actions on the link (lines 105–110) and the gauge transformation `gaugetr` with
the physical states (lines 356–370). Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 490–512,
describe the decomposition into sectors of the Gauss law. Haegeman et al., arXiv:1407.1025v2,
line 171, relate the projector onto the gauge-invariant subspace to spin networks (citing Baez,
arXiv:gr-qc/9411007). The vertex-by-vertex form of the gauge action on a sector is Lemma `lem2` of
Baez (`main.tex`, lines 277–289), stated there for a compact Lie group, with `ρ_e` at the source of
the link and `ρ_e^*` at its target; the convention here is the opposite one.

## Main definitions

* `LGT.sectorGauge` — `k ↦ ⊗_e D^∨(k_{s(e)}) ⊗ D(k_{t(e)})`, the gauge action on the
  coefficient arrays of one sector.
* `LGT.Leg` — the link ends at a vertex, `LGT.VertexIdx` the multi-indices of a tensor at the
  vertex.
* `LGT.vertexEquiv` — the regrouping of the indices of all links by vertices.
* `LGT.vertexRep` — the representation `⊗_{out} D^∨ ⊗ ⊗_{in} D` at a vertex.
* `LGT.intertwiners` — its invariant vectors, `Inv_v(j)`.
* `LGT.ketBraIntertwiners` — the invariants `Inv_v(j, j')` of `vertexRep_v(j) ⊗ vertexRep_v(j')^∨`.
* `LGT.blockSpinNetwork` — the block `Π_v T_v` of tensors at the vertices.

## Main results

* `LGT.sectorGauge_eq_submatrix` — the gauge action on a sector is the Kronecker product of the
  vertex representations.
* `LGT.invariants_sectorGauge_eq_span` — the invariant arrays of a sector are spanned by products
  of intertwiners.
* `LGT.finrank_invariants_sectorGauge` — their dimension is `Π_v dim Inv_v(j)`.
* `LGT.repIntertwiners_sectorGauge_eq_span`, `LGT.finrank_repIntertwiners_sectorGauge` — the same
  for the blocks intertwining the actions on two sectors.
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace LGT

variable {G : Type*} [Group G] {ι : Type*} {d : ι → Type*} {V E : Type*}

/-! ### The gauge action on a sector -/

section Sector

variable [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] (D : ∀ J, G →* Matrix (d J) (d J) ℂ)
  [Fintype E] [DecidableEq E] (Λ : Lattice V E)

/-- **The gauge action on the coefficient arrays of the sector `j`**:
`k ↦ ⊗_e D^∨_{j_e}(k_{s(e)}) ⊗ D_{j_e}(k_{t(e)})`, the contragredient `D^∨(h) = D(h⁻¹)ᵀ` at the
source of every link acting on the row index and `D` at the target on the column index. -/
def sectorGauge (j : E → ι) :
    (V → G) →* Matrix (∀ e, d (j e) × d (j e)) (∀ e, d (j e) × d (j e)) ℂ where
  toFun k := piKronecker fun e ↦ dualHom (D (j e)) (k (Λ.src e)) ⊗ₖ D (j e) (k (Λ.dst e))
  map_one' := by simp
  map_mul' k k' := by simp [piKronecker_mul, Matrix.mul_kronecker_mul]

theorem sectorGauge_apply (j : E → ι) (k : V → G) :
    sectorGauge D Λ j k =
      piKronecker fun e ↦ dualHom (D (j e)) (k (Λ.src e)) ⊗ₖ D (j e) (k (Λ.dst e)) :=
  rfl

end Sector

variable (Λ : Lattice V E)

/-! ### Link ends and vertex tensors -/

/-- **The link ends at a vertex** `v`: the links with source `v` (outgoing) and the links with
target `v` (incoming). A loop at `v` has both ends at `v`. -/
abbrev Leg (v : V) : Type _ :=
  {e // Λ.src e = v} ⊕ {e // Λ.dst e = v}

/-- The link of a link end. -/
def legLink {v : V} : Leg Λ v → E :=
  Sum.elim Subtype.val Subtype.val

/-- **The multi-indices of a tensor at a vertex**: one index of `D_{j_e}` for every link end. -/
abbrev VertexIdx (d : ι → Type*) (j : E → ι) (v : V) : Type _ :=
  ∀ x : Leg Λ v, d (j (legLink Λ x))

/-- **Regrouping the indices of all links by vertices**: the row index `m_e` of the link `e`
goes to its source and the column index `n_e` to its target. -/
def vertexEquiv (j : E → ι) : (∀ e, d (j e) × d (j e)) ≃ ∀ v, VertexIdx Λ d j v where
  toFun a v
    | .inl e => (a e.val).1
    | .inr e => (a e.val).2
  invFun b e := (b (Λ.src e) (.inl ⟨e, rfl⟩), b (Λ.dst e) (.inr ⟨e, rfl⟩))
  left_inv a := rfl
  right_inv b := by
    funext v x
    rcases x with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> rfl

theorem vertexEquiv_inl (j : E → ι) (a : ∀ e, d (j e) × d (j e)) {v : V}
    (e : {e // Λ.src e = v}) : vertexEquiv Λ j a v (.inl e) = (a e.val).1 :=
  rfl

theorem vertexEquiv_inr (j : E → ι) (a : ∀ e, d (j e) × d (j e)) {v : V}
    (e : {e // Λ.dst e = v}) : vertexEquiv Λ j a v (.inr e) = (a e.val).2 :=
  rfl

variable [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] (D : ∀ J, G →* Matrix (d J) (d J) ℂ)

/-- The representation at a link end: the contragredient `D^∨_{j_e}` at an outgoing link and
`D_{j_e}` at an incoming link. -/
def legRep (j : E → ι) {v : V} :
    ∀ x : Leg Λ v, G →* Matrix (d (j (legLink Λ x))) (d (j (legLink Λ x))) ℂ
  | .inl e => dualHom (D (j e.val))
  | .inr e => D (j e.val)

variable [Fintype E] [DecidableEq E] [DecidableEq V]

/-- **The representation at a vertex**, `h ↦ ⊗_{e out} D^∨_{j_e}(h) ⊗ ⊗_{e in} D_{j_e}(h)` on the
tensors at `v`. -/
def vertexRep (j : E → ι) (v : V) : G →* Matrix (VertexIdx Λ d j v) (VertexIdx Λ d j v) ℂ :=
  (piKroneckerHom (legRep Λ D j)).comp (Pi.constMonoidHom (Leg Λ v) G)

theorem vertexRep_apply (j : E → ι) (v : V) (h : G) :
    vertexRep Λ D j v h = piKronecker fun x ↦ legRep Λ D j x h :=
  rfl

/-- **The intertwiners at a vertex**: the invariant tensors `Inv_v(j)` of
`⊗_{e out} V_{j_e}^* ⊗ ⊗_{e in} V_{j_e}`. -/
def intertwiners (j : E → ι) (v : V) : Submodule ℂ (VertexIdx Λ d j v → ℂ) :=
  (mulVecRepresentation (vertexRep Λ D j v)).invariants

/-! ### The gauge action vertex by vertex -/

omit [DecidableEq E] in
/-- A product over the links of terms depending on the link and on its source, regrouped by the
vertices. -/
theorem prod_prod_fiber {M : Type*} [CommMonoid M] [Fintype V] (s : E → V) (f : E → V → M) :
    ∏ v, ∏ e : {e // s e = v}, f e.val v = ∏ e, f e (s e) := by
  rw [← Fintype.prod_fiberwise s fun e ↦ f e (s e)]
  exact Finset.prod_congr rfl fun v _ ↦ Finset.prod_congr rfl fun e _ ↦ by rw [e.property]

variable [Fintype V]

/-- **The gauge action on a sector is the product of the vertex representations**: after
regrouping the indices by vertices, `sectorGauge j k = ⊗_v vertexRep_v(k_v)`. -/
theorem sectorGauge_eq_submatrix (j : E → ι) (k : V → G) :
    sectorGauge D Λ j k =
      (piKroneckerHom (fun v ↦ vertexRep Λ D j v) k).submatrix (vertexEquiv Λ j)
        (vertexEquiv Λ j) := by
  ext a a'
  simp only [sectorGauge_apply, piKronecker_apply, kroneckerMap_apply, submatrix_apply,
    piKroneckerHom_apply, vertexRep_apply, Finset.prod_mul_distrib]
  rw [← prod_prod_fiber Λ.src fun e w ↦ dualHom (D (j e)) (k w) (a e).1 (a' e).1,
    ← prod_prod_fiber Λ.dst fun e w ↦ D (j e) (k w) (a e).2 (a' e).2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Fintype.prod_sum_type]
  rfl

/-- **The invariant arrays of a sector are spanned by the products of intertwiners**
`a ↦ Π_v T_v(a|_v)`, for any group and any family of representations. -/
theorem invariants_sectorGauge_eq_span (j : E → ι) :
    (mulVecRepresentation (sectorGauge D Λ j)).invariants =
      Submodule.span ℂ {c | ∃ T : ∀ v, VertexIdx Λ d j v → ℂ,
        (∀ v, T v ∈ intertwiners Λ D j v) ∧ c = fun a ↦ ∏ v, T v (vertexEquiv Λ j a v)} :=
  invariants_eq_span_of_eq_submatrix _ (sectorGauge_eq_submatrix Λ D j)

/-- The coefficient array `a ↦ Π_v T_v(a|_v)` of a product of intertwiners is invariant. -/
theorem prod_mem_invariants_sectorGauge (j : E → ι) {T : ∀ v, VertexIdx Λ d j v → ℂ}
    (hT : ∀ v, T v ∈ intertwiners Λ D j v) :
    (fun a ↦ ∏ v, T v (vertexEquiv Λ j a v)) ∈
      (mulVecRepresentation (sectorGauge D Λ j)).invariants := by
  rw [invariants_sectorGauge_eq_span]
  exact Submodule.subset_span ⟨T, hT, rfl⟩

/-- **The dimension of the invariant arrays of a sector** is `Π_v dim Inv_v(j)`, the product over
the vertices of the numbers of independent intertwiners, for any group. -/
theorem finrank_invariants_sectorGauge (j : E → ι) :
    Module.finrank ℂ (mulVecRepresentation (sectorGauge D Λ j)).invariants =
      ∏ v, Module.finrank ℂ (intertwiners Λ D j v) :=
  finrank_invariants_of_eq_submatrix _ (sectorGauge_eq_submatrix Λ D j)

/-! ### Blocks between two sectors -/

omit [Fintype V] in
/-- **The intertwiners of the ket and the bra at a vertex**: the invariant tensors `Inv_v(j, j')`
of `vertexRep_v(j) ⊗ vertexRep_v(j')^∨`, the intertwiners from the vertex representation of `j'` to
that of `j`. -/
def ketBraIntertwiners (j j' : E → ι) (v : V) :
    Submodule ℂ (VertexIdx Λ d j v × VertexIdx Λ d j' v → ℂ) :=
  (mulVecRepresentation (kroneckerHom (vertexRep Λ D j v)
    (dualHom (vertexRep Λ D j' v)))).invariants

omit [Fintype E] [DecidableEq E] [DecidableEq V] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
variable (d) in
/-- **The block spin network** of a pair of labellings `(j, j')` and a family `T` of tensors at the
vertices, each a function of the indices at `v` of the ket and of the bra: the block
`M(a, a') = Π_v T_v(a|_v, a'|_v)`. -/
def blockSpinNetwork (j j' : E → ι) (T : ∀ v, VertexIdx Λ d j v × VertexIdx Λ d j' v → ℂ) :
    Matrix (∀ e, d (j e) × d (j e)) (∀ e, d (j' e) × d (j' e)) ℂ :=
  Matrix.of fun a a' ↦ ∏ v, T v (vertexEquiv Λ j a v, vertexEquiv Λ j' a' v)

/-- **The intertwining blocks are spanned by the block spin networks** of intertwiners of
`vertexRep_v(j) ⊗ vertexRep_v(j')^∨` at the vertices, for any group and any family of
representations. -/
theorem repIntertwiners_sectorGauge_eq_span (j j' : E → ι) :
    repIntertwiners (sectorGauge D Λ j) (sectorGauge D Λ j') =
      Submodule.span ℂ {M | ∃ T : ∀ v, VertexIdx Λ d j v × VertexIdx Λ d j' v → ℂ,
        (∀ v, T v ∈ ketBraIntertwiners Λ D j j' v) ∧ M = blockSpinNetwork d Λ j j' T} :=
  repIntertwiners_eq_span_of_eq_submatrix _ _ (sectorGauge_eq_submatrix Λ D j)
    (sectorGauge_eq_submatrix Λ D j')

/-- **The dimension of the intertwining blocks** is `Π_v dim Inv_v(j, j')`, the product over the
vertices of the dimensions of the invariants of `vertexRep_v(j) ⊗ vertexRep_v(j')^∨`. -/
theorem finrank_repIntertwiners_sectorGauge (j j' : E → ι) :
    Module.finrank ℂ (repIntertwiners (sectorGauge D Λ j) (sectorGauge D Λ j')) =
      ∏ v, Module.finrank ℂ (ketBraIntertwiners Λ D j j' v) :=
  finrank_repIntertwiners_of_eq_submatrix _ _ (sectorGauge_eq_submatrix Λ D j)
    (sectorGauge_eq_submatrix Λ D j')

end LGT

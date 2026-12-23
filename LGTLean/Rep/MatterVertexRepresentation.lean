/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Rep.SectorBasis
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

Both rest on two statements for any representations of a product group that become Kronecker
products over the vertices after a regrouping of indices: the invariants are spanned by products
of invariants of the factors (`Matrix.invariants_eq_span_of_eq_submatrix`), and so are the
intertwiners of two such representations, read as invariants of `S ⊗ S'^∨`
(`Matrix.repIntertwiners_eq_span_of_eq_submatrix`). Nothing here assumes the group finite or the
representations unitary or irreducible; no averaging over the group is used. These two statements
mention no gauge theory and belong with `Matrix.invariants_piKroneckerHom_eq_span` in QICLean.

The pure theory is the case of one matter state at every vertex with the trivial charge; the
pure statements (`LGTLean/Rep/VertexRepresentation.lean`, `LGTLean/Rep/KetBraSector.lean`) are
stated on the coefficient arrays of the links alone and are kept as they are.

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

* `Matrix.kroneckerHom` — the Kronecker product `h ↦ R(h) ⊗ R'(h)` of two representations.
* `LGT.pairEquiv` — the pairing of two regroupings of indices by vertices.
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

variable {V : Type*} {X Y : V → Type*}

/-- **The pairing of two regroupings of indices by vertices**: from `φ : ι ≃ Π_v X_v` and
`φ' : ι' ≃ Π_v Y_v`, the regrouping `(a, a') ↦ (v ↦ (φ a v, φ' a' v))`. -/
def pairEquiv {ι ι' : Type*} (φ : ι ≃ ∀ v, X v) (φ' : ι' ≃ ∀ v, Y v) :
    ι × ι' ≃ ∀ v, X v × Y v :=
  (φ.prodCongr φ').trans (Equiv.arrowProdEquivProdArrow V X Y).symm

theorem pairEquiv_apply {ι ι' : Type*} (φ : ι ≃ ∀ v, X v) (φ' : ι' ≃ ∀ v, Y v) (p : ι × ι')
    (v : V) : pairEquiv φ φ' p v = (φ p.1 v, φ' p.2 v) :=
  rfl

end LGT

namespace Matrix

variable {G : Type*} [Group G]

section Kronecker

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The Kronecker product of two matrix representations**, `h ↦ R(h) ⊗ R'(h)`. -/
def kroneckerHom (R : G →* Matrix X X ℂ) (R' : G →* Matrix Y Y ℂ) :
    G →* Matrix (X × Y) (X × Y) ℂ where
  toFun h := R h ⊗ₖ R' h
  map_one' := by simp
  map_mul' h h' := by rw [map_mul, map_mul, mul_kronecker_mul]

@[simp]
theorem kroneckerHom_apply (R : G →* Matrix X X ℂ) (R' : G →* Matrix Y Y ℂ) (h : G) :
    kroneckerHom R R' h = R h ⊗ₖ R' h :=
  rfl

/-- **Intertwiners are the invariants of `S ⊗ S'^∨`**: `S(h) M = M S'(h)` for every `h` exactly
when the matrix `M`, read as a vector of its row and column indices, is invariant under
`S ⊗ S'^∨`. -/
theorem mem_repIntertwiners_iff (S : G →* Matrix X X ℂ) (S' : G →* Matrix Y Y ℂ)
    (M : Matrix X Y ℂ) :
    M ∈ repIntertwiners S S' ↔
      (fun p : X × Y ↦ M p.1 p.2) ∈
        (mulVecRepresentation (kroneckerHom S (dualHom S'))).invariants := by
  simp only [Representation.mem_invariants, mulVecRepresentation_apply, kroneckerHom_apply,
    kronecker_dualHom_mulVec, mem_repIntertwiners]
  refine forall_congr' fun h ↦ ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩
  · rw [hM, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  · have hM' : S h * M * S' h⁻¹ = M := by
      ext a a'
      exact congrFun hM (a, a')
    calc S h * M = S h * M * S' h⁻¹ * S' h := by
          rw [Matrix.mul_assoc _ (S' h⁻¹), ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]
      _ = M * S' h := by rw [hM']

/-- The intertwiners of `S` and `S'` are the matrices of the invariant vectors of `S ⊗ S'^∨`. -/
theorem repIntertwiners_eq_map (S : G →* Matrix X X ℂ) (S' : G →* Matrix Y Y ℂ) :
    repIntertwiners S S' =
      (mulVecRepresentation (kroneckerHom S (dualHom S'))).invariants.map
        ((LinearEquiv.curry ℂ ℂ X Y).trans (Matrix.ofLinearEquiv ℂ) : _ →ₗ[ℂ] _) := by
  ext M
  rw [Submodule.mem_map_equiv, mem_repIntertwiners_iff]
  rfl

end Kronecker

variable {V : Type*} [Fintype V] [DecidableEq V] {X Y : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] [∀ v, Fintype (Y v)] [∀ v, DecidableEq (Y v)] {ι ι' : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {S : (V → G) →* Matrix ι ι ℂ} {S' : (V → G) →* Matrix ι' ι' ℂ}
  {R : ∀ v, G →* Matrix (X v) (X v) ℂ} {R' : ∀ v, G →* Matrix (Y v) (Y v) ℂ}

/-- **A representation of the product group that is a Kronecker product after regrouping**:
its invariants are those of the Kronecker product, read through the regrouping. -/
theorem invariants_eq_comap_of_eq_submatrix (φ : ι ≃ ∀ v, X v)
    (hS : ∀ k, S k = (piKroneckerHom R k).submatrix φ φ) :
    (mulVecRepresentation S).invariants =
      (mulVecRepresentation (piKroneckerHom R)).invariants.comap
        (LinearEquiv.funCongrLeft ℂ ℂ φ.symm : _ →ₗ[ℂ] _) := by
  ext c
  simp only [Submodule.mem_comap, Representation.mem_invariants, mulVecRepresentation_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply, hS, submatrix_mulVec_equiv]
  refine forall_congr' fun k ↦ ?_
  change (piKroneckerHom R k *ᵥ (c ∘ φ.symm)) ∘ φ = c ↔ _
  rw [← Equiv.eq_comp_symm]
  rfl

/-- **The invariants of a representation of the product group that is a Kronecker product after
regrouping are spanned by products of invariants of the factors**, `a ↦ Π_v T_v(φ a v)`. -/
theorem invariants_eq_span_of_eq_submatrix (φ : ι ≃ ∀ v, X v)
    (hS : ∀ k, S k = (piKroneckerHom R k).submatrix φ φ) :
    (mulVecRepresentation S).invariants =
      Submodule.span ℂ {c | ∃ T : ∀ v, X v → ℂ,
        (∀ v, T v ∈ (mulVecRepresentation (R v)).invariants) ∧ c = fun a ↦ ∏ v, T v (φ a v)} := by
  rw [invariants_eq_comap_of_eq_submatrix φ hS, invariants_piKroneckerHom_eq_span,
    Submodule.comap_equiv_eq_map_symm, Submodule.map_span]
  congr 1
  ext c
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨T, hT, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨_, ⟨T, hT, rfl⟩, rfl⟩

/-- **The dimension of the invariants of a representation of the product group that is a
Kronecker product after regrouping** is the product of the dimensions of the invariants of the
factors. -/
theorem finrank_invariants_of_eq_submatrix (φ : ι ≃ ∀ v, X v)
    (hS : ∀ k, S k = (piKroneckerHom R k).submatrix φ φ) :
    Module.finrank ℂ (mulVecRepresentation S).invariants =
      ∏ v, Module.finrank ℂ (mulVecRepresentation (R v)).invariants := by
  rw [invariants_eq_comap_of_eq_submatrix φ hS, Submodule.comap_equiv_eq_map_symm,
    LinearEquiv.finrank_map_eq, finrank_invariants_piKroneckerHom]

/-- **The contragredient of a Kronecker product after regrouping** is the Kronecker product of the
contragredients, after the same regrouping. -/
theorem dualHom_eq_submatrix (φ : ι ≃ ∀ v, X v)
    (hS : ∀ k, S k = (piKroneckerHom R k).submatrix φ φ) (k : V → G) :
    dualHom S k = (piKroneckerHom (fun v ↦ dualHom (R v)) k).submatrix φ φ := by
  ext a a'
  simp [hS, transpose_apply]

/-- **The Kronecker product of two Kronecker products after regrouping** is the Kronecker product
over the vertices of the Kronecker products of the factors, after the paired regrouping
`LGT.pairEquiv`. -/
theorem kroneckerHom_eq_submatrix (φ : ι ≃ ∀ v, X v) (φ' : ι' ≃ ∀ v, Y v)
    (hS : ∀ k, S k = (piKroneckerHom R k).submatrix φ φ)
    (hS' : ∀ k, S' k = (piKroneckerHom R' k).submatrix φ' φ') (k : V → G) :
    kroneckerHom S S' k =
      (piKroneckerHom (fun v ↦ kroneckerHom (R v) (R' v)) k).submatrix (LGT.pairEquiv φ φ')
        (LGT.pairEquiv φ φ') := by
  ext p q
  simp [hS, hS', kroneckerMap_apply, LGT.pairEquiv_apply, Finset.prod_mul_distrib]

/-- **The intertwiners of two representations of the product group that are Kronecker products
after regrouping are spanned by products of intertwiners of the factors**: the matrices
`M(a, a') = Π_v T_v(φ a v, φ' a' v)` with `T_v` invariant under `R_v ⊗ R'^∨_v`. -/
theorem repIntertwiners_eq_span_of_eq_submatrix (φ : ι ≃ ∀ v, X v) (φ' : ι' ≃ ∀ v, Y v)
    (hS : ∀ k, S k = (piKroneckerHom R k).submatrix φ φ)
    (hS' : ∀ k, S' k = (piKroneckerHom R' k).submatrix φ' φ') :
    repIntertwiners S S' =
      Submodule.span ℂ {M | ∃ T : ∀ v, X v × Y v → ℂ,
        (∀ v, T v ∈ (mulVecRepresentation (kroneckerHom (R v) (dualHom (R' v)))).invariants) ∧
          M = Matrix.of fun a a' ↦ ∏ v, T v (φ a v, φ' a' v)} := by
  rw [repIntertwiners_eq_map, invariants_eq_span_of_eq_submatrix (LGT.pairEquiv φ φ')
    (kroneckerHom_eq_submatrix φ φ' hS (dualHom_eq_submatrix φ' hS')), Submodule.map_span]
  congr 1
  ext M
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨T, hT, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨_, ⟨T, hT, rfl⟩, rfl⟩

/-- **The dimension of the intertwiners of two Kronecker products after regrouping** is the
product over the vertices of the dimensions of the intertwiners of the factors. -/
theorem finrank_repIntertwiners_of_eq_submatrix (φ : ι ≃ ∀ v, X v) (φ' : ι' ≃ ∀ v, Y v)
    (hS : ∀ k, S k = (piKroneckerHom R k).submatrix φ φ)
    (hS' : ∀ k, S' k = (piKroneckerHom R' k).submatrix φ' φ') :
    Module.finrank ℂ (repIntertwiners S S') =
      ∏ v, Module.finrank ℂ
        (mulVecRepresentation (kroneckerHom (R v) (dualHom (R' v)))).invariants := by
  rw [repIntertwiners_eq_map, LinearEquiv.finrank_map_eq,
    finrank_invariants_of_eq_submatrix (LGT.pairEquiv φ φ')
      (kroneckerHom_eq_submatrix φ φ' hS (dualHom_eq_submatrix φ' hS'))]

end Matrix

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

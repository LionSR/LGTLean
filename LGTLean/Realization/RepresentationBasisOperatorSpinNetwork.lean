/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentationBasisSpinNetwork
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
`M_{j j'} = (⟨j, a| O |j', a'⟩)` for every pair of labellings (`LGT.RepBasis.block`), its matrix
from the sector of `j'` to the sector of `j`, and is determined by its blocks
(`LGT.RepBasis.ext_block`). For every linear operator, finite in its blocks or not:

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
(`LGT.RepBasis.finiteBlockOperators`, `LGT.RepBasis.eq_sum_sectorOp`), and this is the class in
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

* `LGT.RepBasis.block` — the block `⟨j, a| O |j', a'⟩` of an operator.
* `LGT.RepBasis.sectorOp` — the operator of a block, `Σ M(a, a') |j, a⟩⟨j', a'|`.
* `LGT.RepBasis.finiteBlockOperators` — the operators with finitely many nonzero blocks.
* `LGT.RepBasis.invariantOperators` — those commuting with every gauge transformation.
* `LGT.RepBasis.operatorSpinNetwork` — the operator spin network of a pair of labellings and
  intertwiners of the doubled vertex representations.
-/

open Matrix

noncomputable section

namespace LGT

namespace RepBasis

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι] {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {D : ∀ J, G →* Matrix (d J) (d J) ℂ}
  {n : Type*} [Fintype n] [DecidableEq n] {Dj : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-! ### Blocks of an operator -/

variable (d V E) in
/-- **The block `(j, j')` of an operator**: the matrix `⟨j, a| O |j', a'⟩` from the sector of the
labelling `j'` to the sector of `j`. -/
def block (j j' : E → ι) :
    Module.End ℂ (PureSpace d V E) →ₗ[ℂ]
      Matrix (∀ e, d (j e) × d (j e)) (∀ e, d (j' e) × d (j' e)) ℂ where
  toFun O := Matrix.of fun a a' ↦ coeff d V E j (O (labelBasis d V E ⟨j', a'⟩)) a
  map_add' O O' := by
    ext a a'
    simp
  map_smul' c O := by
    ext a a'
    simp

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] [DecidableEq V] [DecidableEq E] in
theorem block_apply (j j' : E → ι) (O : Module.End ℂ (PureSpace d V E))
    (a : ∀ e, d (j e) × d (j e)) (a' : ∀ e, d (j' e) × d (j' e)) :
    block d V E j j' O a a' = coeff d V E j (O (labelBasis d V E ⟨j', a'⟩)) a :=
  rfl

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] [DecidableEq V] in
/-- **An operator on a state of a sector, read in another sector, is its block**:
`coeff j (O (sectorEmb j' c)) = M_{j j'} c`. -/
theorem coeff_apply_sectorEmb (j j' : E → ι) (O : Module.End ℂ (PureSpace d V E))
    (c : (∀ e, d (j' e) × d (j' e)) → ℂ) :
    coeff d V E j (O (sectorEmb d V E j' c)) = block d V E j j' O *ᵥ c := by
  rw [sectorEmb_apply, map_sum, map_sum]
  funext a
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    block_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] [DecidableEq V] [DecidableEq E] in
/-- **An operator is determined by its blocks.** -/
theorem ext_block {O O' : Module.End ℂ (PureSpace d V E)}
    (h : ∀ j j' : E → ι, block d V E j j' O = block d V E j j' O') : O = O' := by
  refine (labelBasis d V E).ext fun p ↦ ext_coeff fun j ↦ ?_
  funext a
  exact congrFun₂ (h j p.1) a p.2

variable (C : Coupling D Dj) (Λ : Lattice V E)

/-- **An operator commutes with a gauge transformation exactly when its blocks intertwine the
sector actions**: `Θ_k O = O Θ_k` if and only if `S_j(k) M_{j j'} = M_{j j'} S_{j'}(k)` for every
pair of labellings, with `S = LGT.sectorGauge`. This holds for every linear operator. -/
theorem commute_gauge_iff_block (k : V → G) (O : Module.End ℂ (PureSpace d V E)) :
    Commute ((pureSystem C Λ).gauge k : Module.End ℂ (PureSpace d V E)) O ↔
      ∀ j j' : E → ι, sectorGauge D Λ j k * block d V E j j' O =
        block d V E j j' O * sectorGauge D Λ j' k := by
  set Θ := ((pureSystem C Λ).gauge k : Module.End ℂ (PureSpace d V E))
  have hl : ∀ (j j' : E → ι) (c : (∀ e, d (j' e) × d (j' e)) → ℂ),
      coeff d V E j ((Θ * O) (sectorEmb d V E j' c)) =
        (sectorGauge D Λ j k * block d V E j j' O) *ᵥ c := fun j j' c ↦ by
    rw [Module.End.mul_apply, coeff_gauge, coeff_apply_sectorEmb, mulVec_mulVec]
  have hr : ∀ (j j' : E → ι) (c : (∀ e, d (j' e) × d (j' e)) → ℂ),
      coeff d V E j ((O * Θ) (sectorEmb d V E j' c)) =
        (block d V E j j' O * sectorGauge D Λ j' k) *ᵥ c := fun j j' c ↦ by
    rw [Module.End.mul_apply, gauge_sectorEmb, coeff_apply_sectorEmb, mulVec_mulVec]
  constructor
  · intro h j j'
    refine mulVec_injective (funext fun c ↦ ?_)
    rw [← hl, ← hr, h.eq]
  · intro h
    refine (labelBasis d V E).ext fun p ↦ ext_coeff fun j ↦ ?_
    rw [labelBasis_eq_sectorEmb, hl, hr, h]

/-- **An operator commutes with every gauge transformation exactly when every block intertwines
the sector actions** (`LGT.blockIntertwiners`). -/
theorem commute_gauge_iff_mem_blockIntertwiners (O : Module.End ℂ (PureSpace d V E)) :
    (∀ k : V → G, Commute ((pureSystem C Λ).gauge k : Module.End ℂ (PureSpace d V E)) O) ↔
      ∀ j j' : E → ι, block d V E j j' O ∈ blockIntertwiners Λ D j j' := by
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
        (fun c ↦ ketBraVec d j j' (block d V E j j' O)
            ((vertexEquiv (Λ.sum Λ.reverse) (Sum.elim j j')).symm c)) ∈
          (mulVecRepresentation (piKroneckerHom fun v ↦
            vertexRep (Λ.sum Λ.reverse) D (Sum.elim j j') v)).invariants := by
  rw [commute_gauge_iff_mem_blockIntertwiners]
  exact forall₂_congr fun j j' ↦ mem_blockIntertwiners_iff_vertexRep Λ D _

/-! ### Operators with finitely many nonzero blocks -/

variable (d V E) in
/-- **The operator of a block**: `Σ_{a, a'} M(a, a') |j, a⟩⟨j', a'|`, the block `M` from the
sector of `j'` to the sector of `j`, zero on the other sectors. -/
def sectorOp (j j' : E → ι) (M : Matrix (∀ e, d (j e) × d (j e)) (∀ e, d (j' e) × d (j' e)) ℂ) :
    Module.End ℂ (PureSpace d V E) :=
  sectorEmb d V E j ∘ₗ M.mulVecLin ∘ₗ coeff d V E j'

variable (d V E) in
/-- The operator of a block, as a linear map of the block. -/
def sectorOpLinear (j j' : E → ι) :
    Matrix (∀ e, d (j e) × d (j e)) (∀ e, d (j' e) × d (j' e)) ℂ →ₗ[ℂ]
      Module.End ℂ (PureSpace d V E) where
  toFun := sectorOp d V E j j'
  map_add' M M' := LinearMap.ext fun Ψ ↦ by simp [sectorOp]
  map_smul' c M := LinearMap.ext fun Ψ ↦ by simp [sectorOp]

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] [DecidableEq V] in
theorem sectorOpLinear_apply (j j' : E → ι)
    (M : Matrix (∀ e, d (j e) × d (j e)) (∀ e, d (j' e) × d (j' e)) ℂ) :
    sectorOpLinear d V E j j' M = sectorOp d V E j j' M :=
  rfl

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] [DecidableEq V] in
theorem sectorOp_apply (j j' : E → ι)
    (M : Matrix (∀ e, d (j e) × d (j e)) (∀ e, d (j' e) × d (j' e)) ℂ) (Ψ : PureSpace d V E) :
    sectorOp d V E j j' M Ψ =
      ∑ a, ∑ a', (M a a' * coeff d V E j' Ψ a') • labelBasis d V E ⟨j, a⟩ := by
  simp only [sectorOp, LinearMap.comp_apply, mulVecLin_apply, sectorEmb_apply, mulVec,
    dotProduct, Finset.sum_smul]

omit [DecidableEq ι] [DecidableEq V] [DecidableEq E] in
theorem coeff_labelBasis (j : E → ι) (a : ∀ e, d (j e) × d (j e)) :
    coeff d V E j (labelBasis d V E ⟨j, a⟩) = Pi.single a 1 := by
  classical
  funext a'
  simp [coeff_apply, Finsupp.single_apply, Pi.single_apply, eq_comm]

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] [DecidableEq V] [DecidableEq E] in
theorem coeff_labelBasis_of_ne {j j' : E → ι} (h : j ≠ j') (a : ∀ e, d (j e) × d (j e)) :
    coeff d V E j' (labelBasis d V E ⟨j, a⟩) = 0 := by
  classical
  funext a'
  simp [coeff_apply, h]

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] [DecidableEq V] in
/-- The block `(j, j')` of the operator of a block `M` is `M`. -/
@[simp]
theorem block_sectorOp (j j' : E → ι)
    (M : Matrix (∀ e, d (j e) × d (j e)) (∀ e, d (j' e) × d (j' e)) ℂ) :
    block d V E j j' (sectorOp d V E j j' M) = M := by
  classical
  ext a a'
  rw [block_apply, sectorOp, LinearMap.comp_apply, LinearMap.comp_apply, coeff_labelBasis,
    coeff_sectorEmb, mulVecLin_apply, mulVec_single_one]
  rfl

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] [DecidableEq V] in
/-- The operator of a block `(j, j')` has no other nonzero block. -/
theorem block_sectorOp_of_ne {j j' i i' : E → ι} (h : j ≠ i ∨ j' ≠ i')
    (M : Matrix (∀ e, d (j e) × d (j e)) (∀ e, d (j' e) × d (j' e)) ℂ) :
    block d V E i i' (sectorOp d V E j j' M) = 0 := by
  ext a a'
  rw [block_apply, sectorOp, LinearMap.comp_apply, LinearMap.comp_apply]
  rcases h with h | h
  · rw [coeff_sectorEmb_of_ne h]
    rfl
  · rw [coeff_labelBasis_of_ne (Ne.symm h), map_zero, map_zero]
    rfl

variable (d V E) in
/-- **The operators with finitely many nonzero blocks** between labelling sectors: the finite
combinations of the operators `|j, a⟩⟨j', a'|` (`LGT.RepBasis.eq_sum_sectorOp`). -/
def finiteBlockOperators : Submodule ℂ (Module.End ℂ (PureSpace d V E)) where
  carrier := {O | {p : (E → ι) × (E → ι) | block d V E p.1 p.2 O ≠ 0}.Finite}
  add_mem' {O O'} hO hO' := (hO.union hO').subset fun p hp ↦ by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hp (by rw [map_add, h.1, h.2, add_zero])
  zero_mem' := by simp
  smul_mem' c O hO := hO.subset fun p hp h ↦ hp (by rw [map_smul, h, smul_zero])

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] [DecidableEq V] in
/-- The operator of a block has finitely many nonzero blocks. -/
theorem sectorOp_mem_finiteBlockOperators (j j' : E → ι)
    (M : Matrix (∀ e, d (j e) × d (j e)) (∀ e, d (j' e) × d (j' e)) ℂ) :
    sectorOp d V E j j' M ∈ finiteBlockOperators d V E := by
  refine (Set.finite_singleton (j, j')).subset fun p hp ↦ ?_
  by_contra h
  refine hp (block_sectorOp_of_ne ?_ M)
  by_contra h'
  simp only [not_or, not_not] at h'
  exact h (Prod.ext h'.1.symm h'.2.symm)

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] [DecidableEq V] in
/-- **An operator with finitely many nonzero blocks is the sum of the operators of its blocks**:
`O = Σ_{(j, j')} Σ_{a, a'} ⟨j, a| O |j', a'⟩ |j, a⟩⟨j', a'|`, the sum running over the pairs of
labellings with a nonzero block. -/
theorem eq_sum_sectorOp {O : Module.End ℂ (PureSpace d V E)} (hO : O ∈ finiteBlockOperators d V E) :
    O = ∑ p ∈ Set.Finite.toFinset hO, sectorOp d V E p.1 p.2 (block d V E p.1 p.2 O) := by
  refine ext_block fun i i' ↦ ?_
  rw [map_sum]
  have hne : ∀ p : (E → ι) × (E → ι), p ≠ (i, i') →
      block d V E i i' (sectorOp d V E p.1 p.2 (block d V E p.1 p.2 O)) = 0 := fun p hp ↦
    block_sectorOp_of_ne (by
      by_contra h
      simp only [not_or, not_not] at h
      exact hp (Prod.ext h.1 h.2)) _
  by_cases hi : (i, i') ∈ Set.Finite.toFinset hO
  · rw [Finset.sum_eq_single_of_mem _ hi fun p _ hp ↦ hne p hp, block_sectorOp]
  · rw [Finset.sum_eq_zero fun p hp ↦ hne p fun h ↦ hi (h ▸ hp)]
    by_contra h
    exact hi ((Set.Finite.mem_toFinset hO).mpr h)

/-! ### Operator spin networks -/

/-- **The gauge-invariant operators with finitely many nonzero blocks**: the operators with
finitely many nonzero blocks between labelling sectors that commute with every gauge
transformation. -/
def invariantOperators : Submodule ℂ (Module.End ℂ (PureSpace d V E)) where
  carrier := {O | O ∈ finiteBlockOperators d V E ∧
    ∀ k : V → G, Commute ((pureSystem C Λ).gauge k : Module.End ℂ (PureSpace d V E)) O}
  add_mem' hO hO' := ⟨add_mem hO.1 hO'.1, fun k ↦ (hO.2 k).add_right (hO'.2 k)⟩
  zero_mem' := ⟨zero_mem _, fun _ ↦ Commute.zero_right _⟩
  smul_mem' c _ hO := ⟨Submodule.smul_mem _ c hO.1, fun k ↦ (hO.2 k).smul_right c⟩

theorem mem_invariantOperators (O : Module.End ℂ (PureSpace d V E)) :
    O ∈ invariantOperators C Λ ↔ O ∈ finiteBlockOperators d V E ∧
      ∀ k : V → G, Commute ((pureSystem C Λ).gauge k : Module.End ℂ (PureSpace d V E)) O :=
  Iff.rfl

/-- **The operator of an intertwining block commutes with every gauge transformation.** -/
theorem sectorOp_mem_invariantOperators {j j' : E → ι}
    {M : Matrix (∀ e, d (j e) × d (j e)) (∀ e, d (j' e) × d (j' e)) ℂ}
    (hM : M ∈ blockIntertwiners Λ D j j') :
    sectorOp d V E j j' M ∈ invariantOperators C Λ := by
  classical
  refine ⟨sectorOp_mem_finiteBlockOperators j j' M,
    (commute_gauge_iff_mem_blockIntertwiners C Λ _).mpr fun i i' ↦ ?_⟩
  by_cases h : j = i ∧ j' = i'
  · obtain ⟨rfl, rfl⟩ := h
    rwa [block_sectorOp]
  · rw [not_and_or] at h
    rw [block_sectorOp_of_ne h]
    exact zero_mem _

variable (d) in
/-- **The operator spin network** of a pair of labellings `(j, j')` and a family `T` of tensors at
the vertices of `Λ.sum Λ.reverse`: `Σ_{a, a'} (Π_v T_v) |j, a⟩⟨j', a'|`, the operator of the block
spin network `LGT.blockSpinNetwork` (`LGT.RepBasis.operatorSpinNetwork_apply`). -/
def operatorSpinNetwork (j j' : E → ι)
    (T : ∀ v, VertexIdx (Λ.sum Λ.reverse) d (Sum.elim j j') v → ℂ) :
    Module.End ℂ (PureSpace d V E) :=
  sectorOp d V E j j' (blockSpinNetwork d Λ j j' T)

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
  · rw [eq_sum_sectorOp hO.1]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    have hp := (commute_gauge_iff_mem_blockIntertwiners C Λ O).mp hO.2 p.1 p.2
    rw [blockIntertwiners_eq_span] at hp
    have h := Submodule.apply_mem_span_image_of_mem_span (sectorOpLinear d V E p.1 p.2) hp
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
      ∀ j j' : E → ι, sectorOp d V E j j' (block d V E j j' O) ∈
        Submodule.span ℂ {O' | ∃ T : ∀ v, VertexIdx (Λ.sum Λ.reverse) d (Sum.elim j j') v → ℂ,
          (∀ v, T v ∈ intertwiners (Λ.sum Λ.reverse) D (Sum.elim j j') v) ∧
            O' = operatorSpinNetwork d Λ j j' T} := by
  rw [commute_gauge_iff_mem_blockIntertwiners C Λ]
  refine forall₂_congr fun j j' ↦ ?_
  rw [blockIntertwiners_eq_span]
  constructor
  · intro h
    have h' := Submodule.apply_mem_span_image_of_mem_span (sectorOpLinear d V E j j') h
    rw [sectorOpLinear_apply] at h'
    refine Submodule.span_mono ?_ h'
    rintro _ ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨T, hT, rfl⟩
  · intro h
    have h' := Submodule.apply_mem_span_image_of_mem_span (block d V E j j') h
    rw [block_sectorOp] at h'
    refine Submodule.span_mono ?_ h'
    rintro _ ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨T, hT, block_sectorOp j j' _⟩

end RepBasis

end LGT

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentationBasisSpinNetwork
import LGTLean.Rep.MatterVertexRepresentation

/-!
# Spin networks and gauge-invariant operators with matter in the representation basis

Let every link of a finite lattice carry the link space `⊕_J V_J ⊗ V_J^*` in the representation
basis (`LGT.RepBasis.Space`, finitely supported families of blocks, one for every member `D_J` of
a family of matrix representations of a group `G`), and let every vertex `v` carry a
finite-dimensional matter space `MM v` with a matter structure (`LGT.Matter`) and a basis
`bM v` indexed by `κ v`, in which the charge acts by a matrix representation `Q_v`:
`Θ^Q_g |m⟩ = Σ_{m'} Q_v(g)_{m' m} |m'⟩` (the hypothesis `hQ`; `LGT.Matter.chargeMatrix` is such a
representation for any basis, `LGT.Matter.charge_basis`). The gauge system is
`LGT.RepBasis.matterSystem`; for `SU(2)` with all spins and two-colour fermions in the
fundamental representation it is `LGT.SU2Lattice.RepBasis.system`
(`LGTLean/Models/SU2Lattice/MatterSpinNetwork.lean`). The pure theory
`LGT.RepBasis.pureSystem` is the case of one matter state at every vertex with the trivial
charge (`LGT.RepBasis.pureSystem_eq_matterSystem`, `LGT.RepBasis.trivial_charge_basis`).

The states `|m, j, a⟩ = ⊗_v |m_v⟩ ⊗ ⊗_e E^{j_e}_{a_e}` form a basis
(`LGT.RepBasis.matterLabelBasis`), sorted into the sectors of the labellings `j : E → ι` of the
links. A gauge transformation keeps every sector and acts on it by
`⊗_v Q_v(k_v) ⊗ ⊗_e D^∨_{j_e}(k_{s(e)}) ⊗ D_{j_e}(k_{t(e)})` (`LGT.matterSectorGauge`,
`LGT.RepBasis.gauge_matterLabelBasis`), vertex by vertex `Q_v ⊗ vertexRep_v(j)`
(`LGT.matterSectorGauge_eq_submatrix`). Hence, through the theory of operators preserving the
sectors of a graded basis (`LGTLean/Rep/SectorBasis.lean`):

* a state is gauge invariant exactly when its coefficient array in every sector is invariant
  (`LGT.RepBasis.mem_physical_matterSystem_iff`), so that the gauge-invariant states are the
  finite sums over labellings of invariant tensors of the sectors
  (`LGT.RepBasis.mem_physical_matterSystem_iff_exists_sum`);
* **spin networks with matter**, a labelling with a matter-carrying intertwiner of
  `V_{Q_v} ⊗ ⊗_{e out} V^*_{j_e} ⊗ ⊗_{e in} V_{j_e}` at every vertex
  (`LGT.RepBasis.matterSpinNetwork`), are gauge invariant
  (`LGT.RepBasis.matterSpinNetwork_mem_physical`) and span the gauge-invariant subspace
  (`LGT.RepBasis.physical_matterSystem_eq_span`); in the sector of `j` the gauge-invariant states
  have dimension `Π_v dim Inv_v(j)` (`LGT.RepBasis.finrank_physical_matterSystem_inf_sector`);
* for every linear operator, `O` commutes with every gauge transformation exactly when every
  block `⟨m, j, a| O |m', j', a'⟩` intertwines the sector actions
  (`LGT.RepBasis.commute_matterSystem_gauge_iff`);
* the gauge-invariant operators with finitely many nonzero blocks
  (`LGT.RepBasis.matterInvariantOperators`) are spanned by the **operator spin networks with
  matter** `Σ (Π_v T_v) |m, j, a⟩⟨m', j', a'|` with `T_v` intertwiners of
  `matterVertexRep_v(j) ⊗ matterVertexRep_v(j')^∨` (`LGT.RepBasis.matterOperatorSpinNetwork`,
  `LGT.RepBasis.matterInvariantOperators_eq_span`), and every gauge-invariant operator is block by
  block a combination of them (`LGT.RepBasis.commute_matterSystem_gauge_iff_sectorOp_mem_span`);
  the intertwining blocks of `(j, j')` have dimension `Π_v dim Inv_v(j, j')`
  (`LGT.finrank_repIntertwiners_matterSectorGauge`).

The statements hold for every group, every family of representations of the links and every
finite-dimensional matter; no averaging over the group is used.

The statements with matter are proved here and not derived from the pure statements of
`LGTLean/Realization/RepresentationBasisSpinNetwork.lean` and
`LGTLean/Realization/RepresentationBasisOperatorSpinNetwork.lean`; conversely, those apply to
`pureSystem` with the coefficient arrays of the links alone, and are kept as they are. The pure
system is literally the instance of `matterSystem` with trivial matter, so the statements here
also apply to it, with one matter state at every vertex.

## Conventions

The vertex transformation acts by the left translation on outgoing links and by the right
translation on incoming links (`docs/plan.md`, section 2.4; `LGT.RepBasis.leftHom`,
`LGT.RepBasis.rightHom`), and by the charge `Θ^Q_g` of the matter at the vertex.

## Sources

Zohar and Burrello, arXiv:1409.3085v2: the representation basis `Fourier` (lines 93–101), the
transformation of the matter (lines 148–153), and the gauge transformation `gaugetr` on links and
matter with the physical states `Θ_{g,n} |phys⟩ = |phys⟩` (lines 356–370). Zohar, Cirac and
Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 807–812: the gauge-invariant operators are
said to be the traces of products of group elements along closed loops and along open loops
bounded by matter. Haegeman et al., arXiv:1407.1025v2, line 171, relate the projector onto the
gauge-invariant subspace to spin networks (citing Baez, arXiv:gr-qc/9411007). Spin networks with
matter and their operator form are not stated in the local sources.

**Scope restriction (operators with finitely many nonzero blocks; finite-dimensional matter):**
the sources do not specify the class of operators; the spanning statement for operators is proved
for the operators with finitely many nonzero blocks between labelling sectors, and the block
characterization for every linear operator. The matter at a vertex is finite-dimensional, as for
fermions and spins. Recorded in `docs/paper-gaps/zcr16_gauge_invariant_operators.tex`.

## Main definitions

* `LGT.Matter.chargeMatrix` — the matrix representation of the charge in a basis of the matter.
* `LGT.RepBasis.matterSystem` — the gauge theory with matter in the representation basis.
* `LGT.RepBasis.matterLabelBasis` — the states `|m, j, a⟩`.
* `LGT.RepBasis.matterSpinNetwork`, `LGT.RepBasis.matterOperatorSpinNetwork` — spin networks with
  matter and their operator form.
* `LGT.RepBasis.matterInvariantOperators` — the gauge-invariant operators with finitely many
  nonzero blocks.
-/

open Matrix ManyBody
open scoped Kronecker TensorProduct

noncomputable section

namespace LGT

/-! ### The charge as a matrix representation -/

section ChargeMatrix

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {Dj : G →* Matrix n n ℂ}
  {M : Type*} [AddCommGroup M] [Module ℂ M] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The charge of a matter site as a matrix representation**: the matrices of the gauge action
`Θ^Q_g` in a basis `b` of the matter. -/
def Matter.chargeMatrix (m : Matter Dj (Module.End ℂ M)) (b : Module.Basis κ ℂ M) :
    G →* Matrix κ κ ℂ :=
  (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp ((Units.coeHom _).comp m.charge)

/-- **The charge on a basis state**: `Θ^Q_g |x⟩ = Σ_{x'} Q(g)_{x' x} |x'⟩`. -/
theorem Matter.charge_basis (m : Matter Dj (Module.End ℂ M)) (b : Module.Basis κ ℂ M) (g : G)
    (x : κ) : (m.charge g : Module.End ℂ M) (b x) = ∑ x', m.chargeMatrix b g x' x • b x' := by
  conv_lhs => rw [← Matrix.toLinAlgEquiv_toMatrixAlgEquiv b (m.charge g : Module.End ℂ M)]
  rw [Matrix.toLinAlgEquiv_self]
  rfl

end ChargeMatrix

namespace RepBasis

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι] {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {D : ∀ J, G →* Matrix (d J) (d J) ℂ}
  {n : Type*} [Fintype n] [DecidableEq n] {Dj : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E]
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {κ : V → Type*} [∀ v, Fintype (κ v)] [∀ v, DecidableEq (κ v)]

/-! ### The gauge theory with matter -/

variable (d E MM) in
/-- The state space with matter: the matter space `MM v` at every vertex and the link space in
the representation basis at every link. -/
abbrev MatterSpace : Type _ :=
  (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)

/-- **The gauge theory with matter in the representation basis**, with the link of the coupling
`C` on every link and the matter `matter v` at every vertex. -/
def matterSystem (C : Coupling D Dj) (Λ : Lattice V E)
    (matter : ∀ v, Matter Dj (Module.End ℂ (MM v))) :
    GaugeSystem Λ Dj (fun _ ↦ Module.End ℂ (Space d)) (fun v ↦ Module.End ℂ (MM v))
      (Module.End ℂ (MatterSpace d E MM)) :=
  GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter

/-- **The pure gauge theory is the gauge theory with trivial matter** on a one-dimensional space
at every vertex. -/
theorem pureSystem_eq_matterSystem (C : Coupling D Dj) (Λ : Lattice V E) :
    pureSystem C Λ = matterSystem C Λ fun _ ↦ Matter.trivial Dj (Module.End ℂ (Unit →₀ ℂ)) :=
  rfl

/-- The trivial matter on a one-dimensional space acts on its basis vector by the trivial
representation. -/
theorem trivial_charge_basis (g : G) (x : Unit) :
    ((Matter.trivial Dj (Module.End ℂ (Unit →₀ ℂ))).charge g : Module.End ℂ (Unit →₀ ℂ))
        (Finsupp.basisSingleOne x) =
      ∑ x', (1 : G →* Matrix Unit Unit ℂ) g x' x • Finsupp.basisSingleOne x' := by
  simp [Matter.trivial]

variable (d E) in
/-- The labelled configurations with matter: a matter configuration and a configuration of matrix
units on all links are a labelling `j : E → ι`, the matter configuration and a choice of indices
of `D_{j_e}` on every link. -/
def matterLabelEquiv :
    (∀ v, κ v) × (E → Σ J, d J × d J) ≃ Σ j : E → ι, (∀ v, κ v) × ∀ e, d (j e) × d (j e) where
  toFun x := ⟨fun e ↦ (x.2 e).1, x.1, fun e ↦ (x.2 e).2⟩
  invFun p := (p.2.1, fun e ↦ ⟨p.1 e, p.2.2 e⟩)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype V] [Fintype E]

variable (d E) in
/-- **The states `|m, j, a⟩`**: the product of the matter basis states `bM v (m v)` at the
vertices and of the matrix units `E^{j_e}_{a_e}` on the links, a basis of the state space with
matter, indexed by the labelling `j` and the sector index `(m, a)`. -/
def matterLabelBasis (bM : ∀ v, Module.Basis (κ v) ℂ (MM v)) :
    Module.Basis (Σ j : E → ι, (∀ v, κ v) × ∀ e, d (j e) × d (j e)) ℂ (MatterSpace d E MM) :=
  (stateBasis d MM bM fun J ↦ Matrix.stdBasis ℂ (d J) (d J)).reindex (matterLabelEquiv d E)

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] [DecidableEq V] [DecidableEq E]
  [∀ v, Fintype (κ v)] [∀ v, DecidableEq (κ v)] in
theorem matterLabelBasis_apply (bM : ∀ v, Module.Basis (κ v) ℂ (MM v)) (j : E → ι)
    (m : ∀ v, κ v) (a : ∀ e, d (j e) × d (j e)) :
    matterLabelBasis d E bM ⟨j, m, a⟩ =
      PiTensorProduct.tprod ℂ (fun v ↦ bM v (m v)) ⊗ₜ[ℂ]
        PiTensorProduct.tprod ℂ fun e ↦ unitBasis d ⟨j e, a e⟩ := by
  rw [matterLabelBasis, Module.Basis.reindex_apply]
  change (Basis.piTensorProduct bM).tensorProduct
    (Basis.piTensorProduct fun _ : E ↦ unitBasis d) _ = _
  rw [Module.Basis.tensorProduct_apply', Basis.piTensorProduct_apply,
    Basis.piTensorProduct_apply]
  rfl

variable (C : Coupling D Dj) (Λ : Lattice V E) {matter : ∀ v, Matter Dj (Module.End ℂ (MM v))}
  {bM : ∀ v, Module.Basis (κ v) ℂ (MM v)} {Q : ∀ v, G →* Matrix (κ v) (κ v) ℂ}

/-- **A gauge transformation acts on the sectors of the states `|m, j, a⟩`**: it keeps the
labelling and acts on the sector index by `LGT.matterSectorGauge`,
`Θ_k |m, j, a⟩ = Σ_{m', a'} S_j(k)_{(m', a'), (m, a)} |m', j, a'⟩`, when the charge of the matter
acts on the basis `bM v` by `Q_v`. -/
theorem gauge_matterLabelBasis
    (hQ : ∀ v g x, ((matter v).charge g : Module.End ℂ (MM v)) (bM v x) =
      ∑ x', Q v g x' x • bM v x') (k : V → G) :
    SectorBasis.IsSectorAction (matterLabelBasis d E bM)
      ((matterSystem C Λ matter).gauge k : Module.End ℂ (MatterSpace d E MM))
      fun j ↦ matterSectorGauge D Q Λ j k := by
  rintro j ⟨m, a⟩
  rw [matterLabelBasis_apply, matterSystem, GaugeSystem.tensor_gauge_tprod]
  have hlink : ∀ e, ((C.gaugeLink.leftRight (k (Λ.src e), k (Λ.dst e)) :
      (Module.End ℂ (Space d))ˣ) : Module.End ℂ (Space d)) (unitBasis d ⟨j e, a e⟩) =
        ∑ p', (dualHom (D (j e)) (k (Λ.src e)) ⊗ₖ D (j e) (k (Λ.dst e))) p' (a e) •
          unitBasis d ⟨j e, p'⟩ := by
    intro e
    rw [GaugeLink.leftRight_apply, Units.val_mul, mul_apply_eq_comp]
    exact leftHom_rightHom_unitBasis D _ _ _ _
  simp only [hlink, hQ]
  rw [MultilinearMap.map_sum, MultilinearMap.map_sum, TensorProduct.sum_tmul,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m' _ ↦ ?_
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [MultilinearMap.map_smul_univ, MultilinearMap.map_smul_univ, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_smul, matterLabelBasis_apply, matterSectorGauge_apply,
    kroneckerMap_apply, piKroneckerHom_apply, piKronecker_apply, sectorGauge_apply,
    piKronecker_apply]
  simp only [RingHom.id_apply]

/-! ### Gauge-invariant states -/

/-- **A state with matter is gauge invariant exactly when its coefficient array in every sector
is invariant** under `LGT.matterSectorGauge` (arXiv:1409.3085v2, lines 367–370). -/
theorem mem_physical_matterSystem_iff
    (hQ : ∀ v g x, ((matter v).charge g : Module.End ℂ (MM v)) (bM v x) =
      ∑ x', Q v g x' x • bM v x') (Ψ : MatterSpace d E MM) :
    Ψ ∈ (matterSystem C Λ matter).physical ↔
      ∀ j, SectorBasis.coeff (matterLabelBasis d E bM) j Ψ ∈
        (mulVecRepresentation (matterSectorGauge D Q Λ j)).invariants := by
  rw [GaugeSystem.mem_physical_iff]
  exact SectorBasis.forall_apply_eq_self_iff (gauge_matterLabelBasis C Λ hQ) Ψ

/-- **The gauge-invariant states with matter are the finite sums over labellings of invariant
tensors of the sectors.** -/
theorem mem_physical_matterSystem_iff_exists_sum
    (hQ : ∀ v g x, ((matter v).charge g : Module.End ℂ (MM v)) (bM v x) =
      ∑ x', Q v g x' x • bM v x') (Ψ : MatterSpace d E MM) :
    Ψ ∈ (matterSystem C Λ matter).physical ↔
      ∃ (S : Finset (E → ι)) (c : ∀ j : E → ι, ((∀ v, κ v) × ∀ e, d (j e) × d (j e)) → ℂ),
        (∀ j, c j ∈ (mulVecRepresentation (matterSectorGauge D Q Λ j)).invariants) ∧
          Ψ = ∑ j ∈ S, SectorBasis.sectorEmb (matterLabelBasis d E bM) j (c j) := by
  rw [GaugeSystem.mem_physical_iff]
  exact SectorBasis.forall_apply_eq_self_iff_exists_sum (gauge_matterLabelBasis C Λ hQ) Ψ

variable (d E) in
/-- **The spin-network state with matter** of a labelling `j` and a family `T` of tensors at the
vertices, each a function of the matter state and the link indices at `v`: the state of the
coefficient array `(m, a) ↦ Π_v T_v(m_v, a|_v)` of the sector `j`. -/
def matterSpinNetwork (bM : ∀ v, Module.Basis (κ v) ℂ (MM v)) (j : E → ι)
    (T : ∀ v, κ v × VertexIdx Λ d j v → ℂ) : MatterSpace d E MM :=
  SectorBasis.sectorEmb (matterLabelBasis d E bM) j fun p ↦
    ∏ v, T v (matterVertexEquiv κ Λ j p v)

/-- **Spin-network states with matter are gauge invariant**: for every labelling and every family
of matter-carrying intertwiners, for any group and any representations. -/
theorem matterSpinNetwork_mem_physical
    (hQ : ∀ v g x, ((matter v).charge g : Module.End ℂ (MM v)) (bM v x) =
      ∑ x', Q v g x' x • bM v x') (j : E → ι) {T : ∀ v, κ v × VertexIdx Λ d j v → ℂ}
    (hT : ∀ v, T v ∈ matterIntertwiners D Q Λ j v) :
    matterSpinNetwork d E Λ bM j T ∈ (matterSystem C Λ matter).physical := by
  rw [GaugeSystem.mem_physical_iff]
  refine SectorBasis.apply_sectorEmb_eq_self (gauge_matterLabelBasis C Λ hQ) ?_
  rw [invariants_matterSectorGauge_eq_span]
  exact Submodule.subset_span ⟨T, hT, rfl⟩

/-- **Spin-network states with matter span the gauge-invariant subspace**: every gauge-invariant
state is a finite combination of spin-network states with a matter-carrying intertwiner of
`V_{Q_v} ⊗ ⊗_{e out} V^*_{j_e} ⊗ ⊗_{e in} V_{j_e}` at every vertex. -/
theorem physical_matterSystem_eq_span
    (hQ : ∀ v g x, ((matter v).charge g : Module.End ℂ (MM v)) (bM v x) =
      ∑ x', Q v g x' x • bM v x') :
    (matterSystem C Λ matter).physical =
      Submodule.span ℂ {Ψ | ∃ (j : E → ι) (T : ∀ v, κ v × VertexIdx Λ d j v → ℂ),
        (∀ v, T v ∈ matterIntertwiners D Q Λ j v) ∧ Ψ = matterSpinNetwork d E Λ bM j T} := by
  rw [SectorBasis.eq_span_sectorEmb (gauge_matterLabelBasis C Λ hQ)
    (GaugeSystem.mem_physical_iff _) fun j ↦ invariants_matterSectorGauge_eq_span D Q Λ j]
  congr 1
  ext Ψ
  constructor
  · rintro ⟨j, _, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨j, T, hT, rfl⟩
  · rintro ⟨j, T, hT, rfl⟩
    exact ⟨j, _, ⟨T, hT, rfl⟩, rfl⟩

/-- **The dimension of the gauge-invariant states with matter of a sector** is
`Π_v dim Inv_v(j)`, the product over the vertices of the numbers of independent
matter-carrying intertwiners. -/
theorem finrank_physical_matterSystem_inf_sector
    (hQ : ∀ v g x, ((matter v).charge g : Module.End ℂ (MM v)) (bM v x) =
      ∑ x', Q v g x' x • bM v x') (j : E → ι) :
    Module.finrank ℂ ((matterSystem C Λ matter).physical ⊓
        SectorBasis.sector (matterLabelBasis d E bM) j : Submodule ℂ _) =
      ∏ v, Module.finrank ℂ (matterIntertwiners D Q Λ j v) := by
  rw [SectorBasis.finrank_inf_sector (gauge_matterLabelBasis C Λ hQ)
    (GaugeSystem.mem_physical_iff _), finrank_invariants_matterSectorGauge]

/-! ### Gauge-invariant operators -/

/-- **An operator commutes with every gauge transformation exactly when every block intertwines
the sector actions**: `S_j(k) M_{j j'} = M_{j j'} S_{j'}(k)` for the blocks
`M_{j j'} = ⟨m, j, a| O |m', j', a'⟩` and every `k`. This holds for every linear operator. -/
theorem commute_matterSystem_gauge_iff
    (hQ : ∀ v g x, ((matter v).charge g : Module.End ℂ (MM v)) (bM v x) =
      ∑ x', Q v g x' x • bM v x') (O : Module.End ℂ (MatterSpace d E MM)) :
    (∀ k : V → G, Commute ((matterSystem C Λ matter).gauge k :
        Module.End ℂ (MatterSpace d E MM)) O) ↔
      ∀ j j' : E → ι, SectorBasis.block (matterLabelBasis d E bM) j j' O ∈
        repIntertwiners (matterSectorGauge D Q Λ j) (matterSectorGauge D Q Λ j') :=
  SectorBasis.commute_iff_mem_repIntertwiners (gauge_matterLabelBasis C Λ hQ) O

variable (d E) in
/-- **The operator spin network with matter** of a pair of labellings `(j, j')` and a family `T`
of tensors at the vertices, each a function of the matter-carrying indices at `v` of the ket and
of the bra: `Σ (Π_v T_v) |m, j, a⟩⟨m', j', a'|`. -/
def matterOperatorSpinNetwork (bM : ∀ v, Module.Basis (κ v) ℂ (MM v)) (j j' : E → ι)
    (T : ∀ v, (κ v × VertexIdx Λ d j v) × (κ v × VertexIdx Λ d j' v) → ℂ) :
    Module.End ℂ (MatterSpace d E MM) :=
  SectorBasis.sectorOp (matterLabelBasis d E bM) j j' (matterBlockSpinNetwork d κ Λ j j' T)

variable (bM matter) in
/-- **The gauge-invariant operators with matter with finitely many nonzero blocks** between
labelling sectors. -/
def matterInvariantOperators : Submodule ℂ (Module.End ℂ (MatterSpace d E MM)) :=
  SectorBasis.invariantOperators (matterLabelBasis d E bM)
    fun k : V → G ↦ ((matterSystem C Λ matter).gauge k : Module.End ℂ (MatterSpace d E MM))

/-- **Operator spin networks with matter span the gauge-invariant operators with finitely many
nonzero blocks**, for intertwiners of `matterVertexRep_v(j) ⊗ matterVertexRep_v(j')^∨` at every
vertex, for any group and any representations. -/
theorem matterInvariantOperators_eq_span
    (hQ : ∀ v g x, ((matter v).charge g : Module.End ℂ (MM v)) (bM v x) =
      ∑ x', Q v g x' x • bM v x') :
    matterInvariantOperators C Λ matter bM =
      Submodule.span ℂ {O | ∃ (j j' : E → ι)
        (T : ∀ v, (κ v × VertexIdx Λ d j v) × (κ v × VertexIdx Λ d j' v) → ℂ),
        (∀ v, T v ∈ matterKetBraIntertwiners D Q Λ j j' v) ∧
          O = matterOperatorSpinNetwork d E Λ bM j j' T} := by
  rw [matterInvariantOperators, SectorBasis.invariantOperators_eq_span
    (gauge_matterLabelBasis C Λ hQ) fun j j' ↦ repIntertwiners_matterSectorGauge_eq_span D Q Λ j j']
  congr 1
  ext O
  constructor
  · rintro ⟨j, j', _, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨j, j', T, hT, rfl⟩
  · rintro ⟨j, j', T, hT, rfl⟩
    exact ⟨j, j', _, ⟨T, hT, rfl⟩, rfl⟩

/-- **Every gauge-invariant operator with matter is, block by block, a combination of operator
spin networks with matter**: a linear operator, finite in its blocks or not, commutes with every
gauge transformation exactly when, for every pair of labellings `(j, j')`, the operator of its
block is a finite combination of operator spin networks of `(j, j')`. -/
theorem commute_matterSystem_gauge_iff_sectorOp_mem_span
    (hQ : ∀ v g x, ((matter v).charge g : Module.End ℂ (MM v)) (bM v x) =
      ∑ x', Q v g x' x • bM v x') (O : Module.End ℂ (MatterSpace d E MM)) :
    (∀ k : V → G, Commute ((matterSystem C Λ matter).gauge k :
        Module.End ℂ (MatterSpace d E MM)) O) ↔
      ∀ j j' : E → ι, SectorBasis.sectorOp (matterLabelBasis d E bM) j j'
          (SectorBasis.block (matterLabelBasis d E bM) j j' O) ∈
        Submodule.span ℂ {O' | ∃ T : ∀ v, (κ v × VertexIdx Λ d j v) ×
            (κ v × VertexIdx Λ d j' v) → ℂ,
          (∀ v, T v ∈ matterKetBraIntertwiners D Q Λ j j' v) ∧
            O' = matterOperatorSpinNetwork d E Λ bM j j' T} := by
  rw [SectorBasis.commute_iff_sectorOp_mem_span (gauge_matterLabelBasis C Λ hQ)
    fun j j' ↦ repIntertwiners_matterSectorGauge_eq_span D Q Λ j j']
  refine forall₂_congr fun j j' ↦ ?_
  congr! 3
  ext O'
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨T, hT, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨_, ⟨T, hT, rfl⟩, rfl⟩

end RepBasis

end LGT

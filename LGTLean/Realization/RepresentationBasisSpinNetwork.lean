/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentationBasisMatterSpinNetwork

/-!
# Spin networks in the representation basis

Let every link of a finite lattice carry the link space `⊕_J V_J ⊗ V_J^*` in the representation
basis (`LGT.RepBasis.Space`, finitely supported families of blocks, one for every member `D_J` of
a family of matrix representations of a group `G`), and let there be no matter. For `SU(2)` with
all spins this is the untruncated pure gauge theory on finitely supported wave functions
(`LGTLean/Models/SU2Lattice/SpinNetwork.lean`). The pure gauge system `LGT.RepBasis.pureSystem`
takes any coupling `C` for the link variable; the gauge transformations, hence the physical
subspace, do not depend on it. It is the theory with matter `LGT.RepBasis.matterSystem` for trivial
matter on a one-dimensional space at every vertex, from which the gauge action on the states is
derived (`LGT.RepBasis.gauge_labelBasis`); the results are those of
`LGTLean/Rep/SectorBasis.lean` on operators preserving the sectors of a graded basis.

The states `|j, a⟩ = ⊗_e E^{j_e}_{m_e n_e}`, a matrix unit in the block `j_e` on every link, form a
basis (`LGT.RepBasis.labelBasis`), one state for every **labelling** `j : E → ι` of the links and
every choice `a_e = (m_e, n_e)` of indices of `D_{j_e}`. The sector of the labelling `j` is the span
of its states, `⊗_e End(V_{j_e})`, the image of the coefficient arrays of `j` under
`LGT.SectorBasis.sectorEmb` (`LGT.SectorBasis.sector`). This file proves:

* **the gauge action preserves every sector** and acts on it by
  `⊗_e D^∨_{j_e}(k_{s(e)}) ⊗ D_{j_e}(k_{t(e)})` (`LGT.RepBasis.gauge_labelBasis`), that is, after
  regrouping the indices by vertices, by the vertex representations
  `⊗_{e out} V^*_{j_e} ⊗ ⊗_{e in} V_{j_e}` (`LGT.RepBasis.gauge_sectorEmb_vertex`);
* **a state is gauge invariant exactly when its coefficient array in every sector is invariant**
  (`LGT.RepBasis.mem_physical_iff`), so that the gauge-invariant states are exactly the finite
  sums over labellings of invariant tensors of the sectors
  (`LGT.RepBasis.mem_physical_iff_exists_sum`);
* **spin-network states**, a labelling with an intertwiner at every vertex
  (`LGT.RepBasis.spinNetwork`), are gauge invariant (`LGT.RepBasis.spinNetwork_mem_physical`)
  and span the gauge-invariant subspace (`LGT.RepBasis.physical_eq_span_spinNetwork`);
* in every sector the gauge-invariant states have dimension `Π_v dim Inv_v(j)`
  (`LGT.RepBasis.finrank_physical_inf_sector`).

The statements hold for every group and every family of representations; the invariants of the
sectors are those of a product group acting factorwise, spanned by products of invariants for any
group (`Matrix.invariants_piKroneckerHom_eq_span`), so no averaging over the group is used.

## Conventions

The vertex transformation acts by the left translation `Ψ_J ↦ D_J(g⁻¹)ᵀ Ψ_J` on outgoing links
and by the right translation `Ψ_J ↦ Ψ_J D_J(g)ᵀ` on incoming links (`docs/plan.md`, section 2.4;
`LGT.RepBasis.leftHom`, `LGT.RepBasis.rightHom`): the row index of a block carries the
contragredient at the source and the column index carries `D` at the target. The matrix units are
taken in the bases in which the blocks are written; for `SU(2)` these are the monomial bases, so
the intertwiners are written in coordinates of the monomial bases.

## Sources

Zohar and Burrello, arXiv:1409.3085v2: the representation basis `Fourier` (lines 93–101), the
left and right actions on the link (lines 105–110), and the gauge transformation `gaugetr` with
the physical states `Θ_{g,n} |phys⟩ = |phys⟩` (lines 356–370). Zohar, Cirac and Reznik,
arXiv:1503.02312v2, lines 490–512, describe the decomposition into sectors of the Gauss law, and
lines 2199–2251 the representation basis of `SU(2)`. Haegeman et al., arXiv:1407.1025v2, line
171, relate the projector onto the gauge-invariant subspace to spin networks (citing Baez,
arXiv:gr-qc/9411007, Lemma `lem2.5`, `main.tex`, lines 305–320: for a compact Lie group the
spin-network states span the gauge-invariant functions). Here the wave functions are finitely
supported in the representation basis, for any group and family of representations.

## Main definitions

* `LGT.RepBasis.pureSystem` — the pure gauge theory in the representation basis.
* `LGT.RepBasis.labelBasis` — the states `|j, a⟩`, a basis of the state space.
* `LGT.RepBasis.spinNetwork` — the spin-network state of a labelling and vertex tensors.
-/

open Matrix

noncomputable section

namespace LGT

namespace RepBasis

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι] {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {D : ∀ J, G →* Matrix (d J) (d J) ℂ}
  {n : Type*} [Fintype n] [DecidableEq n] {Dj : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E]

/-! ### The pure gauge theory -/

variable (d V E) in
/-- The state space of the pure gauge theory: a one-dimensional space at every vertex and the link
space in the representation basis at every link. -/
abbrev PureSpace : Type _ :=
  MatterSpace d E fun _ : V ↦ (Unit →₀ ℂ)

/-- **The pure gauge theory in the representation basis**, with the link of the coupling `C` on
every link and no matter: the gauge theory with trivial matter on a one-dimensional space at every
vertex. -/
def pureSystem (C : Coupling D Dj) (Λ : Lattice V E) :
    GaugeSystem Λ Dj (fun _ ↦ Module.End ℂ (Space d)) (fun _ ↦ Module.End ℂ (Unit →₀ ℂ))
      (Module.End ℂ (PureSpace d V E)) :=
  matterSystem C Λ fun _ ↦ Matter.trivial Dj _

/-! ### The states `|j, a⟩` -/

variable [Fintype V] [Fintype E]

variable (d V E) in
/-- **The states `|j, a⟩`**: the product of the matrix units `E^{j_e}_{a_e}` on all links, a basis
of the state space of the pure gauge theory. They are the states `|m, j, a⟩` of
`LGT.RepBasis.matterLabelBasis` for the one matter state at every vertex. -/
def labelBasis : Module.Basis (Σ j : E → ι, ∀ e, d (j e) × d (j e)) ℂ (PureSpace d V E) :=
  (matterLabelBasis d E fun _ : V ↦ Finsupp.basisSingleOne).reindex
    (Equiv.sigmaCongrRight fun _ ↦ Equiv.uniqueProd _ _)

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] [DecidableEq V] [DecidableEq E] in
theorem labelBasis_apply (j : E → ι) (a : ∀ e, d (j e) × d (j e)) :
    labelBasis d V E ⟨j, a⟩ =
      matterLabelBasis d E (fun _ : V ↦ Finsupp.basisSingleOne) ⟨j, default, a⟩ :=
  Module.Basis.reindex_apply _ _ _

variable (C : Coupling D Dj) (Λ : Lattice V E)

/-- **A gauge transformation acts on the sectors of the states `|j, a⟩`**: it keeps the labelling
and acts on the indices by the matrix `LGT.sectorGauge`,
`Θ_k |j, a⟩ = Σ_{a'} S_j(k)_{a' a} |j, a'⟩`. -/
theorem gauge_labelBasis (k : V → G) :
    SectorBasis.IsSectorAction (labelBasis d V E)
      ((pureSystem C Λ).gauge k : Module.End ℂ (PureSpace d V E)) fun j ↦ sectorGauge D Λ j k := by
  intro j a
  have h := gauge_matterLabelBasis C Λ (matter := fun _ ↦ Matter.trivial Dj _)
    (bM := fun _ ↦ Finsupp.basisSingleOne) (Q := fun _ ↦ (1 : G →* Matrix Unit Unit ℂ))
    (fun _ _ _ ↦ by simp [Matter.trivial]) k j (default, a)
  rw [labelBasis_apply, pureSystem, h, Fintype.sum_prod_type, Fintype.sum_unique]
  simp [labelBasis_apply, matterSectorGauge_apply]

/-- **The gauge action on a sector, vertex by vertex**: for a coefficient array written as a
tensor `T` with its indices grouped by vertices, `Θ_k` acts by `⊗_v vertexRep_v(k_v)`, the
representation `⊗_{e out} V^*_{j_e} ⊗ ⊗_{e in} V_{j_e}` at every vertex. -/
theorem gauge_sectorEmb_vertex (k : V → G) (j : E → ι) (T : (∀ v, VertexIdx Λ d j v) → ℂ) :
    ((pureSystem C Λ).gauge k : Module.End ℂ (PureSpace d V E))
        (SectorBasis.sectorEmb (labelBasis d V E) j (T ∘ vertexEquiv Λ j)) =
      SectorBasis.sectorEmb (labelBasis d V E) j
        ((piKroneckerHom (fun v ↦ vertexRep Λ D j v) k *ᵥ T) ∘ vertexEquiv Λ j) := by
  rw [(gauge_labelBasis C Λ k).apply_sectorEmb, sectorGauge_eq_submatrix, submatrix_mulVec_equiv,
    Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

/-! ### Gauge-invariant states -/

/-- **A state of the pure gauge theory is gauge invariant exactly when its coefficient array in
every sector is invariant** under `LGT.sectorGauge` (arXiv:1409.3085v2, lines 367–370). -/
theorem mem_physical_iff (Ψ : PureSpace d V E) :
    Ψ ∈ (pureSystem C Λ).physical ↔
      ∀ j, SectorBasis.coeff (labelBasis d V E) j Ψ ∈
        (mulVecRepresentation (sectorGauge D Λ j)).invariants := by
  rw [GaugeSystem.mem_physical_iff]
  exact SectorBasis.forall_apply_eq_self_iff (gauge_labelBasis C Λ) Ψ

/-- **The gauge-invariant states are the finite sums over labellings of invariant tensors of the
sectors**: `Ψ` is gauge invariant exactly when `Ψ = Σ_{j ∈ S} Ψ_j` for a finite set `S` of
labellings and invariant coefficient arrays `Ψ_j` of the sectors. -/
theorem mem_physical_iff_exists_sum (Ψ : PureSpace d V E) :
    Ψ ∈ (pureSystem C Λ).physical ↔
      ∃ (S : Finset (E → ι)) (c : ∀ j : E → ι, (∀ e, d (j e) × d (j e)) → ℂ),
        (∀ j, c j ∈ (mulVecRepresentation (sectorGauge D Λ j)).invariants) ∧
          Ψ = ∑ j ∈ S, SectorBasis.sectorEmb (labelBasis d V E) j (c j) := by
  rw [GaugeSystem.mem_physical_iff]
  exact SectorBasis.forall_apply_eq_self_iff_exists_sum (gauge_labelBasis C Λ) Ψ

/-- **The dimension of the gauge-invariant states of a sector** is `Π_v dim Inv_v(j)`, the
product over the vertices of the numbers of independent intertwiners. -/
theorem finrank_physical_inf_sector (j : E → ι) :
    Module.finrank ℂ ((pureSystem C Λ).physical ⊓
        SectorBasis.sector (labelBasis d V E) j : Submodule ℂ _) =
      ∏ v, Module.finrank ℂ (intertwiners Λ D j v) := by
  rw [SectorBasis.finrank_inf_sector (gauge_labelBasis C Λ) (GaugeSystem.mem_physical_iff _),
    finrank_invariants_sectorGauge]

variable (d V E) in
/-- **The spin-network state** of a labelling `j` of the links and a family `T` of vertex tensors:
the state of the coefficient array `a ↦ Π_v T_v(a|_v)` of the sector `j`, the row index of every
link contracted with the tensor at its source and the column index with the tensor at its
target. -/
def spinNetwork (j : E → ι) (T : ∀ v, VertexIdx Λ d j v → ℂ) : PureSpace d V E :=
  SectorBasis.sectorEmb (labelBasis d V E) j fun a ↦ ∏ v, T v (vertexEquiv Λ j a v)

/-- **Spin-network states are gauge invariant**: for every labelling and every family of
intertwiners, for any group and any family of representations. -/
theorem spinNetwork_mem_physical (j : E → ι) {T : ∀ v, VertexIdx Λ d j v → ℂ}
    (hT : ∀ v, T v ∈ intertwiners Λ D j v) :
    spinNetwork d V E Λ j T ∈ (pureSystem C Λ).physical := by
  rw [GaugeSystem.mem_physical_iff]
  exact SectorBasis.apply_sectorEmb_eq_self (gauge_labelBasis C Λ)
    (prod_mem_invariants_sectorGauge Λ D j hT)

/-- **Spin-network states span the gauge-invariant subspace**: every gauge-invariant state is a
finite combination of spin-network states with intertwiners at every vertex. -/
theorem physical_eq_span_spinNetwork :
    (pureSystem C Λ).physical =
      Submodule.span ℂ {Ψ | ∃ (j : E → ι) (T : ∀ v, VertexIdx Λ d j v → ℂ),
        (∀ v, T v ∈ intertwiners Λ D j v) ∧ Ψ = spinNetwork d V E Λ j T} :=
  SectorBasis.eq_span_sectorEmb (gauge_labelBasis C Λ) (GaugeSystem.mem_physical_iff _)
    (invariants_sectorGauge_eq_span Λ D)

end RepBasis

end LGT

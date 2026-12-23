/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.RepresentationBasis
import LGTLean.Realization.RepresentationBasisMatterSpinNetwork
import LGTLean.Realization.SU2Normalization

/-!
# Spin networks and gauge-invariant operators of `SU(2)` with fermions, untruncated

The gauge theory of `SU(2)` on an arbitrary finite lattice with a site of two-colour fermions in
the fundamental representation at every vertex and, on every link, the untruncated
representation basis `⊕_{k ∈ ℕ} V_{k/2} ⊗ V_{k/2}^*` over all spins `k/2` on finitely supported
wave functions, the link variable being the normalized Clebsch–Gordan coupling
(`LGT.SU2Irreps.normCoupling`). It is the system `LGT.SU2Lattice.RepBasis.system` of the
untruncated Kogut–Susskind Hamiltonian with fermions (`LGT.SU2Lattice.RepBasis.hamiltonian`), and
the instance of `LGT.RepBasis.matterSystem` for the fermion site `LGT.SU2Fermion.matter`, so the
results of `LGTLean/Realization/RepresentationBasisMatterSpinNetwork.lean` apply.

The fermion site `ℂ ⊕ ℂ² ⊕ ℂ` has the basis `LGT.SU2Fermion.siteBasis` (the empty state, the
two one-particle states, the pair), in which the gauge transformation `g` acts by
`1 ⊕ D(g) ⊕ det D(g)`, that is `1 ⊕ D(g) ⊕ 1` for `SU(2)`
(`LGT.SU2Fermion.chargeMatrix_siteBasis`): the matter at a vertex is the trivial, the fundamental
and the trivial representation. Hence:

* spin networks with matter, a labelling of the links by doubled spins and at every vertex an
  intertwiner of `(1 ⊕ ½ ⊕ 1) ⊗ ⊗_{e out} V^*_{j_e/2} ⊗ ⊗_{e in} V_{j_e/2}`, are gauge invariant
  (`LGT.SU2Lattice.RepBasis.matterSpinNetwork_mem_physical`) and span the gauge-invariant
  subspace (`LGT.SU2Lattice.RepBasis.physical_eq_span_matterSpinNetwork`); the sector of `j`
  contributes `Π_v dim Inv_v(j)` (`LGT.SU2Lattice.RepBasis.finrank_physical_inf_sector`);
* an operator commutes with every gauge transformation exactly when its blocks intertwine the
  sector actions (`LGT.SU2Lattice.RepBasis.commute_gauge_iff`), and the gauge-invariant operators
  with finitely many nonzero blocks are spanned by the operator spin networks with matter
  (`LGT.SU2Lattice.RepBasis.matterInvariantOperators_eq_span`); every gauge-invariant operator,
  the Hamiltonian included, is block by block a combination of them
  (`LGT.SU2Lattice.RepBasis.commute_gauge_iff_sectorOp_mem_span`).

The gauge group is any group `G` mapped into `SL(2, ℂ)` by `D`, in particular `SU(2)` itself; the
blocks of the links are written in the monomial bases of `LGT.SU2Irreps`.

## Sources

Zohar and Burrello, arXiv:1409.3085v2: the representation basis `Fourier` (lines 93–101), the
transformation of the matter (lines 148–153) and the gauge transformation `gaugetr` with the
physical states (lines 356–370). Zohar, Cirac and Reznik, arXiv:1503.02312v2, file
`progrep.tex`, lines 807–812 (the gauge-invariant operators with matter) and lines 2199–2251
(the representation basis of `SU(2)`). Kühn, Zohar, Cirac and Bañuls, arXiv:1505.04441,
lines 61–72 (two-colour fermions).

The statements hold on the untruncated link space with all spins, for `SU(2)` itself.
**Scope restriction (operators with finitely many nonzero blocks):** the spanning statement
`LGT.SU2Lattice.RepBasis.matterInvariantOperators_eq_span` is stated for the operators with
finitely many nonzero blocks; the block characterizations hold for every linear operator.
Recorded in `docs/paper-gaps/zcr16_gauge_invariant_operators.tex`.

## Main definitions

* `LGT.SU2Fermion.siteBasis` — the basis of the fermion site.
-/

open Matrix

noncomputable section

namespace LGT

namespace SU2Fermion

/-- **The basis of the two-colour fermion site** `ℂ × ℂ² × ℂ`: the empty state (`Sum.inl ()`),
the one-particle states of the two colours (`Sum.inr (Sum.inl a)`) and the pair
(`Sum.inr (Sum.inr ())`). -/
def siteBasis : Module.Basis (Unit ⊕ Fin 2 ⊕ Unit) ℂ Site :=
  (Module.Basis.singleton Unit ℂ).prod
    ((Pi.basisFun ℂ (Fin 2)).prod (Module.Basis.singleton Unit ℂ))

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ)

/-- **The fermion site carries `1 ⊕ D ⊕ det D`**: in the basis `siteBasis`, the gauge
transformation `g` acts by `1` on the empty state, by `D(g)` on the one-particle states and by
`det D(g)` on the pair. -/
theorem chargeMatrix_siteBasis (g : G) :
    (matter D).chargeMatrix siteBasis g =
      fromBlocks 1 0 0 (fromBlocks (D g) 0 0 (Matrix.of fun _ _ ↦ (D g).det)) := by
  ext (i | i | i) (j | j | j) <;>
    simp [Matter.chargeMatrix, LinearMap.toMatrixAlgEquiv_apply, siteBasis, matter, chargeHom]

/-- The charge of the fermion site on the basis `siteBasis`. -/
theorem charge_siteBasis (g : G) (x : Unit ⊕ Fin 2 ⊕ Unit) :
    ((matter D).charge g : Module.End ℂ Site) (siteBasis x) =
      ∑ x', (matter D).chargeMatrix siteBasis g x' x • siteBasis x' :=
  Matter.charge_basis _ _ g x

end SU2Fermion

namespace SU2Lattice

namespace RepBasis

open LGT.RepBasis

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)

/-- **Spin-network states with fermions are gauge invariant**: for every labelling `j` of the
links by doubled spins and every family of intertwiners of
`(1 ⊕ ½ ⊕ 1) ⊗ ⊗_{e out} V^*_{j_e/2} ⊗ ⊗_{e in} V_{j_e/2}` at the vertices. -/
theorem matterSpinNetwork_mem_physical (j : E → ℕ)
    {T : ∀ v, (Unit ⊕ Fin 2 ⊕ Unit) × VertexIdx Λ (fun k ↦ Fin (k + 1)) j v → ℂ}
    (hT : ∀ v, T v ∈ matterIntertwiners (SU2Irreps.irrep D)
      (fun _ ↦ (SU2Fermion.matter D).chargeMatrix SU2Fermion.siteBasis) Λ j v) :
    matterSpinNetwork _ E Λ (fun _ ↦ SU2Fermion.siteBasis) j T ∈
      (system D (SU2Irreps.normCoupling D hD) Λ).physical :=
  LGT.RepBasis.matterSpinNetwork_mem_physical _ Λ (fun _ ↦ SU2Fermion.charge_siteBasis D) j hT

/-- **Spin-network states with fermions span the gauge-invariant subspace of the untruncated
`SU(2)` theory with fermions.** -/
theorem physical_eq_span_matterSpinNetwork :
    (system D (SU2Irreps.normCoupling D hD) Λ).physical =
      Submodule.span ℂ {Ψ | ∃ (j : E → ℕ)
        (T : ∀ v, (Unit ⊕ Fin 2 ⊕ Unit) × VertexIdx Λ (fun k ↦ Fin (k + 1)) j v → ℂ),
        (∀ v, T v ∈ matterIntertwiners (SU2Irreps.irrep D)
          (fun _ ↦ (SU2Fermion.matter D).chargeMatrix SU2Fermion.siteBasis) Λ j v) ∧
          Ψ = matterSpinNetwork _ E Λ (fun _ ↦ SU2Fermion.siteBasis) j T} :=
  physical_matterSystem_eq_span _ Λ (fun _ ↦ SU2Fermion.charge_siteBasis D)

/-- **The dimension of the gauge-invariant states with spins `j`** in the theory with fermions
is `Π_v dim Inv_v(j)`, the product over the vertices of the numbers of independent intertwiners
of `(1 ⊕ ½ ⊕ 1) ⊗ ⊗_{e out} V^*_{j_e/2} ⊗ ⊗_{e in} V_{j_e/2}`. -/
theorem finrank_physical_inf_sector (j : E → ℕ) :
    Module.finrank ℂ ((system D (SU2Irreps.normCoupling D hD) Λ).physical ⊓
        SectorBasis.sector (matterLabelBasis _ E fun _ ↦ SU2Fermion.siteBasis) j :
          Submodule ℂ _) =
      ∏ v, Module.finrank ℂ (matterIntertwiners (SU2Irreps.irrep D)
        (fun _ ↦ (SU2Fermion.matter D).chargeMatrix SU2Fermion.siteBasis) Λ j v) :=
  finrank_physical_matterSystem_inf_sector _ Λ (fun _ ↦ SU2Fermion.charge_siteBasis D) j

/-- **An operator of the untruncated `SU(2)` theory with fermions commutes with every gauge
transformation exactly when every block intertwines the sector actions** of its labellings by
spins. -/
theorem commute_gauge_iff (O : Module.End ℂ (StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) :
    (∀ k : V → G, Commute ((system D (SU2Irreps.normCoupling D hD) Λ).gauge k :
        Module.End ℂ (StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) O) ↔
      ∀ j j' : E → ℕ,
        SectorBasis.block (matterLabelBasis _ E fun _ ↦ SU2Fermion.siteBasis) j j' O ∈
        repIntertwiners
          (matterSectorGauge (SU2Irreps.irrep D)
            (fun _ ↦ (SU2Fermion.matter D).chargeMatrix SU2Fermion.siteBasis) Λ j)
          (matterSectorGauge (SU2Irreps.irrep D)
            (fun _ ↦ (SU2Fermion.matter D).chargeMatrix SU2Fermion.siteBasis) Λ j') :=
  commute_matterSystem_gauge_iff _ Λ (fun _ ↦ SU2Fermion.charge_siteBasis D) O

/-- **Operator spin networks with fermions span the gauge-invariant operators of the untruncated
`SU(2)` theory with fermions with finitely many nonzero blocks.** -/
theorem matterInvariantOperators_eq_span :
    matterInvariantOperators (SU2Irreps.normCoupling D hD) Λ (fun _ ↦ SU2Fermion.matter D)
        (fun _ ↦ SU2Fermion.siteBasis) =
      Submodule.span ℂ {O | ∃ (j j' : E → ℕ)
        (T : ∀ v, ((Unit ⊕ Fin 2 ⊕ Unit) × VertexIdx Λ (fun k ↦ Fin (k + 1)) j v) ×
          ((Unit ⊕ Fin 2 ⊕ Unit) × VertexIdx Λ (fun k ↦ Fin (k + 1)) j' v) → ℂ),
        (∀ v, T v ∈ matterKetBraIntertwiners (SU2Irreps.irrep D)
          (fun _ ↦ (SU2Fermion.matter D).chargeMatrix SU2Fermion.siteBasis) Λ j j' v) ∧
          O = matterOperatorSpinNetwork _ E Λ (fun _ ↦ SU2Fermion.siteBasis) j j' T} :=
  LGT.RepBasis.matterInvariantOperators_eq_span _ Λ (fun _ ↦ SU2Fermion.charge_siteBasis D)

/-- **Every gauge-invariant operator of the untruncated `SU(2)` theory with fermions, the
Hamiltonian included, is block by block a combination of operator spin networks with
fermions.** -/
theorem commute_gauge_iff_sectorOp_mem_span
    (O : Module.End ℂ (StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) :
    (∀ k : V → G, Commute ((system D (SU2Irreps.normCoupling D hD) Λ).gauge k :
        Module.End ℂ (StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) O) ↔
      ∀ j j' : E → ℕ,
        SectorBasis.sectorOp (matterLabelBasis _ E fun _ ↦ SU2Fermion.siteBasis) j j'
            (SectorBasis.block (matterLabelBasis _ E fun _ ↦ SU2Fermion.siteBasis) j j' O) ∈
          Submodule.span ℂ {O' | ∃ T : ∀ v,
              ((Unit ⊕ Fin 2 ⊕ Unit) × VertexIdx Λ (fun k ↦ Fin (k + 1)) j v) ×
                ((Unit ⊕ Fin 2 ⊕ Unit) × VertexIdx Λ (fun k ↦ Fin (k + 1)) j' v) → ℂ,
            (∀ v, T v ∈ matterKetBraIntertwiners (SU2Irreps.irrep D)
              (fun _ ↦ (SU2Fermion.matter D).chargeMatrix SU2Fermion.siteBasis) Λ j j' v) ∧
              O' = matterOperatorSpinNetwork _ E Λ (fun _ ↦ SU2Fermion.siteBasis) j j' T} :=
  commute_matterSystem_gauge_iff_sectorOp_mem_span _ Λ (fun _ ↦ SU2Fermion.charge_siteBasis D) O

end RepBasis

end SU2Lattice

end LGT

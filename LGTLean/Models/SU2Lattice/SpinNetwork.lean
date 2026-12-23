/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentationBasisSpinNetwork
import LGTLean.Realization.SU2Normalization

/-!
# Spin networks of the untruncated pure `SU(2)` gauge theory

The pure gauge theory of `SU(2)` on an arbitrary finite lattice, with no matter and on every link
the untruncated representation basis `⊕_{k ∈ ℕ} V_{k/2} ⊗ V_{k/2}^*` over all spins `k/2`, on
finitely supported wave functions, the link variable being the normalized Clebsch–Gordan coupling
(`LGT.SU2Irreps.normCoupling`). It is `LGT.RepBasis.pureSystem` for the representations
`LGT.SU2Irreps.irrep D` of spin `k/2`, so the results of
`LGTLean/Realization/RepresentationBasisSpinNetwork.lean` apply:

* a labelling `j : E → ℕ` of the links by doubled spins gives a sector `⊗_e End(V_{j_e/2})`,
  preserved by the gauge transformations, which act on it at every vertex by
  `⊗_{e out} V^*_{j_e/2} ⊗ ⊗_{e in} V_{j_e/2}` (`LGT.RepBasis.gauge_sectorEmb_vertex`);
* the gauge-invariant states are the finite sums over labellings of invariant tensors of the
  sectors (`LGT.SU2Lattice.mem_physical_iff_exists_sum`);
* spin-network states, a labelling by spins and an intertwiner at every vertex, are gauge
  invariant (`LGT.SU2Lattice.spinNetwork_mem_physical`) and span the gauge-invariant subspace
  (`LGT.SU2Lattice.physical_eq_span_spinNetwork`);
* in the sector of `j` the gauge-invariant states have dimension `Π_v dim Inv_v(j)`
  (`LGT.SU2Lattice.finrank_physical_inf_sector`).

The gauge group is any group `G` mapped into `SL(2, ℂ)` by `D`, in particular `SU(2)` itself. The
blocks are written in the monomial bases of `LGT.SU2Irreps`, so the intertwiners are tensors in
the coordinates of these bases; the orthonormal bases differ from them by a diagonal rescaling of
every index (`LGT.SU2Irreps.linkBasis`), which changes neither the span nor the dimensions.

The source statement is formalized on the untruncated link space with all spins, so this file
carries no scope restriction: the spin-network decomposition holds for `SU(2)` itself, not for a
finite subgroup or a truncation. Sources: Zohar and Burrello, arXiv:1409.3085v2, the
representation basis `Fourier` (lines 93–101) and the gauge transformation `gaugetr` with the
physical states (lines 356–370); Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 490–512 and
2199–2251; Haegeman et al., arXiv:1407.1025v2, line 171 (spin networks, citing Baez,
arXiv:gr-qc/9411007, `main.tex`, lines 305–320).

## Main results

* `LGT.SU2Lattice.spinNetwork_mem_physical`, `LGT.SU2Lattice.physical_eq_span_spinNetwork`,
  `LGT.SU2Lattice.finrank_physical_inf_sector`, `LGT.SU2Lattice.mem_physical_iff_exists_sum`.
-/

noncomputable section

namespace LGT

namespace SU2Lattice

open RepBasis

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)

/-- **Spin-network states of `SU(2)` are gauge invariant**: for every labelling `j` of the links
by doubled spins and every family of intertwiners of `⊗_{e out} V^*_{j_e/2} ⊗ ⊗_{e in} V_{j_e/2}`
at the vertices. -/
theorem spinNetwork_mem_physical (j : E → ℕ) {T : ∀ v, VertexIdx Λ (fun k ↦ Fin (k + 1)) j v → ℂ}
    (hT : ∀ v, T v ∈ intertwiners Λ (SU2Irreps.irrep D) j v) :
    RepBasis.spinNetwork _ V E Λ j T ∈ (pureSystem (SU2Irreps.normCoupling D hD) Λ).physical :=
  RepBasis.spinNetwork_mem_physical _ Λ j hT

/-- **Spin-network states span the gauge-invariant subspace of the untruncated pure `SU(2)`
theory.** -/
theorem physical_eq_span_spinNetwork :
    (pureSystem (SU2Irreps.normCoupling D hD) Λ).physical =
      Submodule.span ℂ {Ψ | ∃ (j : E → ℕ) (T : ∀ v, VertexIdx Λ (fun k ↦ Fin (k + 1)) j v → ℂ),
        (∀ v, T v ∈ intertwiners Λ (SU2Irreps.irrep D) j v) ∧
          Ψ = RepBasis.spinNetwork _ V E Λ j T} :=
  RepBasis.physical_eq_span_spinNetwork _ Λ

/-- **The gauge-invariant states of the untruncated pure `SU(2)` theory are the finite sums over
labellings by spins of invariant tensors of the sectors.** -/
theorem mem_physical_iff_exists_sum (Ψ : PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :
    Ψ ∈ (pureSystem (SU2Irreps.normCoupling D hD) Λ).physical ↔
      ∃ (S : Finset (E → ℕ)) (c : ∀ j : E → ℕ, (∀ e, Fin (j e + 1) × Fin (j e + 1)) → ℂ),
        (∀ j, c j ∈
          (Matrix.mulVecRepresentation (sectorGauge (SU2Irreps.irrep D) Λ j)).invariants) ∧
          Ψ = ∑ j ∈ S, SectorBasis.sectorEmb (labelBasis _ V E) j (c j) :=
  RepBasis.mem_physical_iff_exists_sum _ Λ Ψ

/-- **The dimension of the gauge-invariant states with spins `j`** is `Π_v dim Inv_v(j)`, the
product over the vertices of the numbers of independent intertwiners of `SU(2)`. -/
theorem finrank_physical_inf_sector (j : E → ℕ) :
    Module.finrank ℂ ((pureSystem (SU2Irreps.normCoupling D hD) Λ).physical ⊓
        SectorBasis.sector (labelBasis (fun k : ℕ ↦ Fin (k + 1)) V E) j : Submodule ℂ _) =
      ∏ v, Module.finrank ℂ (intertwiners Λ (SU2Irreps.irrep D) j v) :=
  RepBasis.finrank_physical_inf_sector _ Λ j

end SU2Lattice

end LGT

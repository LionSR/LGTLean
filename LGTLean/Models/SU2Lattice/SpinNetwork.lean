/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentationBasisSpinNetworkBasis
import LGTLean.Realization.SU2ClebschGordan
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
  (`LGT.SU2Lattice.finrank_physical_inf_labelSector`);
* the gauge-invariant states have an orthonormal basis of spin-network states for the inner
  product in which the representation states `|j m n⟩` are orthonormal
  (`LGT.SU2Lattice.exists_basis_physical_spinNetwork`).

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
arXiv:gr-qc/9411007).

## Main results

* `LGT.SU2Lattice.exists_basis_physical_spinNetwork` — an orthonormal basis of the
  gauge-invariant states made of spin-network states.
* `LGT.SU2Lattice.spinNetwork_mem_physical`, `LGT.SU2Lattice.physical_eq_span_spinNetwork`,
  `LGT.SU2Lattice.finrank_physical_inf_labelSector`, `LGT.SU2Lattice.mem_physical_iff_exists_sum`.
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
          Ψ = ∑ j ∈ S, sectorEmb _ V E j (c j) :=
  RepBasis.mem_physical_iff_exists_sum _ Λ Ψ

/-- **The dimension of the gauge-invariant states with spins `j`** is `Π_v dim Inv_v(j)`, the
product over the vertices of the numbers of independent intertwiners of `SU(2)`. -/
theorem finrank_physical_inf_labelSector (j : E → ℕ) :
    Module.finrank ℂ ((pureSystem (SU2Irreps.normCoupling D hD) Λ).physical ⊓
        labelSector (fun k : ℕ ↦ Fin (k + 1)) V E j : Submodule ℂ _) =
      ∏ v, Module.finrank ℂ (intertwiners Λ (SU2Irreps.irrep D) j v) :=
  RepBasis.finrank_physical_inf_labelSector _ Λ j

/-- **The gauge-invariant states of the untruncated pure `SU(2)` theory have an orthonormal basis
of spin-network states**, one for every labelling of the links by doubled spins and every choice
of a basis intertwiner at each vertex. The inner product is the one in which the products of the
representation states `|j m n⟩`, the basis `LGT.SU2Irreps.linkBasis` of every link, are orthonormal
(`LGT.RepBasis.blockLabelBasis_eq_tprod`); on every link the reverse link variable is the adjoint
of the link variable for it (`LGT.SU2Irreps.linkInnerHom_eq_basisInner`). -/
theorem exists_basis_physical_spinNetwork :
    ∃ B : Module.Basis (Σ j : E → ℕ, ∀ v,
        Fin (Module.finrank ℂ (intertwiners Λ (SU2Irreps.irrep D) j v))) ℂ
        (pureSystem (SU2Irreps.normCoupling D hD) Λ).physical,
      (∀ p p', ManyBody.basisInner (blockLabelBasis V E SU2Irreps.blockBasis)
        (B p : PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E) (B p') = if p = p' then 1 else 0) ∧
      ∀ p : Σ j : E → ℕ, ∀ v,
          Fin (Module.finrank ℂ (intertwiners Λ (SU2Irreps.irrep D) j v)),
        ∃ T : ∀ v, VertexIdx Λ (fun k ↦ Fin (k + 1)) p.1 v → ℂ,
          (∀ v, T v ∈ intertwiners Λ (SU2Irreps.irrep D) p.1 v) ∧
            (B p : PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E) =
              RepBasis.spinNetwork _ V E Λ p.1 T :=
  RepBasis.exists_basis_physical_spinNetwork _ Λ (ρ := fun J a ↦ (SU2Irreps.monoNorm J a : ℂ))
    (fun J p ↦ by rw [← Complex.ofReal_div]; exact SU2Irreps.blockBasis_apply J p.1 p.2)
    fun J a ↦ Complex.ofReal_ne_zero.2 (SU2Irreps.monoNorm_pos J a).ne'

end SU2Lattice

end LGT

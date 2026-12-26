/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentationBasisSpinNetworkBasis
import LGTLean.Realization.SU2Normalization
import LGTLean.Realization.SU2Wigner

/-!
# An orthonormal spin-network basis of the untruncated pure `SU(2)` gauge theory

The pure gauge theory of `SU(2)` on an arbitrary finite lattice, with no matter and on every link
the untruncated representation basis `⊕_{k ∈ ℕ} V_{k/2} ⊗ V_{k/2}^*` over all spins `k/2`, on
finitely supported wave functions (`LGTLean/Models/SU2Lattice/SpinNetwork.lean`). Its blocks are
written in the monomial bases `x₀^{k-a} x₁^a`, and the states `|j m n⟩` of the sources are the
rescaled matrix units of the orthonormal bases `x^α / √α!` (`LGT.SU2Irreps.blockBasis`,
`LGT.SU2Irreps.linkBasis`); the inner product of the state space is the one in which the products
of the vectors of `LGT.SU2Irreps.linkBasis` over the links are orthonormal
(`LGT.SU2Lattice.stateBasis_blockBasis`), on every link the inner product
`LGT.SU2Irreps.linkInnerHom` of `L²(SU(2))` (`LGT.SU2Irreps.linkInnerHom_eq_basisInner`,
`LGT.SU2Irreps.inner_linkL2`).

The rescaling is diagonal: `|J/2, m, n⟩ = (‖x^m‖ / ‖x^n‖) E_{mn}` with the Fischer norms
`‖x^a‖ = √((J - a)! a!)` (`LGT.SU2Irreps.monoNorm`), and in the orthonormal bases the
representations are the Wigner representations `D^{J/2}(D g)` (`LGT.SU2Irreps.wignerIrrep`),
unitary on `SU(2)` (`LGT.SU2Irreps.wignerIrrep_mem_unitaryGroup`). The coordinates of a tensor at a
vertex change by the vertex weight `μ_v` of `LGT.vertexWeight`, and the intertwiners of the Wigner
vertex representations are those of the monomial ones multiplied by `μ_v`.

This file proves that **the gauge-invariant subspace has a basis of spin-network states,
orthonormal for this inner product** (`LGT.SU2Lattice.exists_basis_physical_spinNetwork`),
indexed by the labellings `j : E → ℕ` of the links by doubled spins together with one of
`dim Inv_v(j)` intertwiners at every vertex. The intertwiners at a vertex are taken orthonormal in
the orthonormal coordinates, `⟨μ_v T | μ_v T'⟩ = δ`, and the tensors `μ_v T` are intertwiners of
the Wigner vertex representations
(`LGT.SU2Lattice.vertexWeight_mul_orthonormalIntertwinerBasis_mem_wigner`).

The statement holds on the untruncated link space with all spins, for any group mapped into
`SL(2, ℂ)`, in particular `SU(2)` itself; it carries no scope restriction. Baez states
the orthonormal spin-network basis for `L²` of a compact Lie group (reference below); here the wave
functions are finitely supported in the representation basis.

## Sources

Zohar and Burrello, arXiv:1409.3085v2: the representation basis `Fourier`, orthonormal by the
great orthogonality theorem (lines 93–101), the left and right actions on the link (lines
105–110), and the gauge transformation `gaugetr` with the physical states (lines 356–370).
Haegeman et al., arXiv:1407.1025v2, line 171, relate the projector onto the gauge-invariant
subspace to spin networks (citing Baez, arXiv:gr-qc/9411007, `main.tex`, lines 305–320).

## Main results

* `LGT.SU2Lattice.stateBasis_blockBasis` — the product basis of the rescaled matrix units is the
  product of `LGT.SU2Irreps.linkBasis` over the links.
* `LGT.SU2Lattice.basisInner_orthonormalSpinNetworkBasis` — the spin-network basis is
  orthonormal.
* `LGT.SU2Lattice.vertexWeight_mul_orthonormalIntertwinerBasis_mem_wigner` — the basis
  intertwiners in orthonormal coordinates are intertwiners of the Wigner representations.
* `LGT.SU2Lattice.exists_basis_physical_spinNetwork` — **the gauge-invariant subspace of the
  untruncated pure `SU(2)` theory has an orthonormal basis of spin-network states**.
-/

open Matrix ManyBody Module

noncomputable section

namespace LGT

namespace SU2Lattice

open RepBasis SU2Irreps

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- **The product basis of the orthonormal states `|j m n⟩`**: the product basis of the rescaled
matrix units `LGT.SU2Irreps.blockBasis` is the product over the links of
`LGT.SU2Irreps.linkBasis`, with the basis vector at every vertex. -/
theorem stateBasis_blockBasis [Finite V] [Finite E] :
    stateBasis (fun k : ℕ ↦ Fin (k + 1)) (fun _ : V ↦ Unit →₀ ℂ)
        (fun _ ↦ Finsupp.basisSingleOne) blockBasis =
      (basisVecBasis ℂ fun _ : V ↦ Unit).tensorProduct
        (Basis.piTensorProduct fun _ : E ↦ linkBasis) :=
  rfl

/-- **The orthonormal spin-network basis of the untruncated pure `SU(2)` theory**: the
orthonormal spin-network states of `LGT.RepBasis.orthonormalSpinNetworkBasis` for the Fischer
norms. -/
def orthonormalSpinNetworkBasis :
    Basis (Σ j : E → ℕ, ∀ v, Fin (finrank ℂ (intertwiners Λ (irrep D) j v))) ℂ
      (pureSystem (normCoupling D hD) Λ).physical :=
  RepBasis.orthonormalSpinNetworkBasis Λ (normCoupling D hD) monoNorm_ne_zero blockBasis_eq_single

/-- **The spin-network basis of `SU(2)` is orthonormal** for the inner product in which the
products of the vectors of `LGT.SU2Irreps.linkBasis` are orthonormal. -/
theorem basisInner_orthonormalSpinNetworkBasis
    (p p' : Σ j : E → ℕ, ∀ v, Fin (finrank ℂ (intertwiners Λ (irrep D) j v))) :
    basisInner ((basisVecBasis ℂ fun _ : V ↦ Unit).tensorProduct
        (Basis.piTensorProduct fun _ : E ↦ linkBasis))
        (orthonormalSpinNetworkBasis D hD Λ p : PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E)
        (orthonormalSpinNetworkBasis D hD Λ p') = if p = p' then 1 else 0 := by
  rw [← stateBasis_blockBasis]
  exact RepBasis.basisInner_orthonormalSpinNetworkBasis Λ _ monoNorm_ne_zero
    blockBasis_eq_single p p'

/-- The vectors of the orthonormal spin-network basis of `SU(2)` are the spin-network states of
the intertwiners `LGT.RepBasis.orthonormalIntertwinerBasis` of the Fischer norms. -/
theorem orthonormalSpinNetworkBasis_apply
    (p : Σ j : E → ℕ, ∀ v, Fin (finrank ℂ (intertwiners Λ (irrep D) j v))) :
    (orthonormalSpinNetworkBasis D hD Λ p : PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E) =
      RepBasis.spinNetwork _ V E Λ p.1 fun v ↦
        orthonormalIntertwinerBasis Λ (irrep D) monoNorm_ne_zero p.1 v (p.2 v) :=
  RepBasis.orthonormalSpinNetworkBasis_apply Λ _ monoNorm_ne_zero blockBasis_eq_single p

omit [Fintype V] in
/-- **The basis intertwiners in orthonormal coordinates are intertwiners of the Wigner
representations**: `μ_v T_i` is invariant under
`⊗_{e out} D^{j_e/2}(D h)^∨ ⊗ ⊗_{e in} D^{j_e/2}(D h)`, the vertex representation of the Wigner
representations, unitary when `D` takes unitary values. -/
theorem vertexWeight_mul_orthonormalIntertwinerBasis_mem_wigner (j : E → ℕ) (v : V)
    (i : Fin (finrank ℂ (intertwiners Λ (irrep D) j v))) :
    vertexWeight Λ (fun J a ↦ ((monoNorm J a : ℝ) : ℂ)) j v *
        (orthonormalIntertwinerBasis Λ (irrep D) monoNorm_ne_zero j v i :
          VertexIdx Λ (fun k : ℕ ↦ Fin (k + 1)) j v → ℂ) ∈
      intertwiners Λ (wignerIrrep D) j v :=
  RepBasis.vertexWeight_mul_orthonormalIntertwinerBasis_mem Λ _ monoNorm_ne_zero
    (fun J g a b ↦ wignerIrrep_apply D J g a b) j v i

/-- **The gauge-invariant subspace of the untruncated pure `SU(2)` theory has an orthonormal
basis of spin-network states**: a basis indexed by the labellings `j` of the links by doubled
spins together with a choice of one of `dim Inv_v(j)` intertwiners at every vertex, orthonormal
for the inner product in which the products over the links of the states `|j m n⟩` of
`LGT.SU2Irreps.linkBasis` are orthonormal, whose every vector is a spin-network state `Ψ_{j,T}`
with an intertwiner `T_v ∈ Inv_v(j)` at every vertex. -/
theorem exists_basis_physical_spinNetwork :
    ∃ b : Basis (Σ j : E → ℕ, ∀ v, Fin (finrank ℂ (intertwiners Λ (irrep D) j v))) ℂ
        (pureSystem (normCoupling D hD) Λ).physical,
      (∀ p p', basisInner ((basisVecBasis ℂ fun _ : V ↦ Unit).tensorProduct
        (Basis.piTensorProduct fun _ : E ↦ linkBasis))
          (b p : PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E) (b p') = if p = p' then 1 else 0) ∧
        ∀ p : Σ j : E → ℕ, ∀ v, Fin (finrank ℂ (intertwiners Λ (irrep D) j v)),
          ∃ T : ∀ v, VertexIdx Λ (fun k : ℕ ↦ Fin (k + 1)) p.1 v → ℂ,
            (∀ v, T v ∈ intertwiners Λ (irrep D) p.1 v) ∧
              (b p : PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E) =
                RepBasis.spinNetwork _ V E Λ p.1 T :=
  ⟨orthonormalSpinNetworkBasis D hD Λ, basisInner_orthonormalSpinNetworkBasis D hD Λ,
    fun p ↦ ⟨_, fun v ↦ (orthonormalIntertwinerBasis Λ (irrep D) monoNorm_ne_zero p.1 v
      (p.2 v)).property, orthonormalSpinNetworkBasis_apply D hD Λ p⟩⟩

end SU2Lattice

end LGT

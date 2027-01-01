/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrthonormalCoordinateBasis
import LGTLean.Realization.GroupElementSpinNetwork

/-!
# Orthonormal intertwiner bases and the orthonormal spin-network basis

`LGT.GroupElement.spinNetworkBasis` builds an orthonormal basis of the gauge-invariant wave
functions of the pure gauge theory of a finite group from orthonormal bases of the intertwiner
spaces `Inv_v(j)` at every vertex and for every labelling of the links. Such bases exist: the
intertwiners are a subspace of the coordinate space of the tensors at `v`, and Gram–Schmidt
orthonormalization for the pairing `⟨T | T'⟩ = Σ_b conj(T(b)) T'(b)`
(`Submodule.exists_basis_star_dotProduct_eq_ite`) gives an orthonormal basis
(`LGT.GroupElement.intertwinerBasis`). Hence the gauge-invariant subspace has an orthonormal
basis of spin-network states (`LGT.GroupElement.exists_basis_invariants_spinNetwork`).

## Sources

As for `LGTLean/Realization/GroupElementSpinNetwork.lean`: the spin-network basis is not stated
as a theorem in the local sources; Haegeman et al., arXiv:1407.1025v2, line 171, relate the
projector onto the gauge-invariant subspace to spin networks, and the representation basis is
that of Zohar and Burrello, arXiv:1409.3085v2, `Fourier` (lines 93–101).

**Scope restriction (finite groups):** spin networks are defined for compact groups; this file
treats finite groups, as `LGT.FiniteFourier`. Recorded in
`docs/paper-gaps/zb14_finite_fourier_scope.tex`.

## Main definitions

* `LGT.GroupElement.intertwinerBasis` — an orthonormal basis of the intertwiners at a vertex.
* `LGT.GroupElement.orthonormalSpinNetworkBasis` — the spin-network basis of these intertwiner
  bases.

## Main results

* `LGT.GroupElement.star_intertwinerBasis_dotProduct` — the intertwiner basis is orthonormal.
* `LGT.GroupElement.exists_basis_invariants_spinNetwork` — **the gauge-invariant subspace has an
  orthonormal basis of spin-network states**.
-/

open Matrix Module

noncomputable section

namespace LGT

namespace GroupElement

open FiniteFourier

variable {G : Type*} [Group G] {ι : Type*} {d : ι → Type*} {V E : Type*} (Λ : Lattice V E)
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] (D : ∀ J, G →* Matrix (d J) (d J) ℂ)
  [Fintype E] [DecidableEq E] [DecidableEq V]

/-- **An orthonormal basis of the intertwiners** `Inv_v(j)` at a vertex, for the pairing
`⟨T | T'⟩ = Σ_b conj(T(b)) T'(b)` of the tensors at `v`, chosen by Gram–Schmidt
orthonormalization (`Submodule.exists_basis_star_dotProduct_eq_ite`). -/
def intertwinerBasis (j : E → ι) (v : V) :
    Basis (Fin (finrank ℂ (intertwiners Λ D j v))) ℂ (intertwiners Λ D j v) :=
  (Submodule.exists_basis_star_dotProduct_eq_ite (intertwiners Λ D j v)).choose

/-- **The intertwiner basis is orthonormal.** -/
theorem star_intertwinerBasis_dotProduct (j : E → ι) (v : V)
    (i i' : Fin (finrank ℂ (intertwiners Λ D j v))) :
    star (intertwinerBasis Λ D j v i : VertexIdx Λ d j v → ℂ) ⬝ᵥ
        (intertwinerBasis Λ D j v i' : VertexIdx Λ d j v → ℂ) = if i = i' then 1 else 0 :=
  (Submodule.exists_basis_star_dotProduct_eq_ite (intertwiners Λ D j v)).choose_spec i i'

variable [Fintype V] [Fintype G] [Fintype ι] [DecidableEq ι] {D}

/-- **The orthonormal spin-network basis** of the gauge-invariant wave functions: the
spin-network basis (`LGT.GroupElement.spinNetworkBasis`) of the orthonormal intertwiner bases
`LGT.GroupElement.intertwinerBasis`, one state for every labelling `j` of the links and every
choice of a basis intertwiner at each vertex. -/
def orthonormalSpinNetworkBasis (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D)) :
    Basis (Σ j : E → ι, ∀ v, Fin (finrank ℂ (intertwiners Λ D j v))) ℂ
      (gaugeRep (G := G) Λ).invariants :=
  spinNetworkBasis Λ hU hD (intertwinerBasis Λ D) (star_intertwinerBasis_dotProduct Λ D)

/-- The vectors of the orthonormal spin-network basis are the spin-network states of the basis
intertwiners. -/
theorem orthonormalSpinNetworkBasis_apply (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D))
    (p : Σ j : E → ι, ∀ v, Fin (finrank ℂ (intertwiners Λ D j v))) :
    (orthonormalSpinNetworkBasis Λ hU hD p : (E → G) → ℂ) =
      spinNetwork Λ D p.1 fun v ↦ intertwinerBasis Λ D p.1 v (p.2 v) :=
  spinNetworkBasis_apply Λ hU hD _ _ p

/-- **The orthonormal spin-network basis is orthonormal**: `⟨Ψ_p | Ψ_{p'}⟩ = δ_{p p'}`. -/
theorem star_orthonormalSpinNetworkBasis_dotProduct (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D))
    (p p' : Σ j : E → ι, ∀ v, Fin (finrank ℂ (intertwiners Λ D j v))) :
    star (orthonormalSpinNetworkBasis Λ hU hD p : (E → G) → ℂ) ⬝ᵥ
        (orthonormalSpinNetworkBasis Λ hU hD p' : (E → G) → ℂ) = if p = p' then 1 else 0 := by
  rw [orthonormalSpinNetworkBasis_apply, orthonormalSpinNetworkBasis_apply]
  exact star_spinNetwork_dotProduct_eq_ite Λ hU hD.2
    (fun j v i ↦ (intertwinerBasis Λ D j v i : _)) (star_intertwinerBasis_dotProduct Λ D) p p'

/-- **The gauge-invariant subspace has an orthonormal basis of spin-network states**: for a
finite group with a complete family of unitary irreducible representations there is a basis of
the gauge-invariant wave functions, indexed by the labellings `j` of the links together with a
choice of one of `dim Inv_v(j)` intertwiners at every vertex, that is orthonormal for
`⟨f | f'⟩ = Σ_g conj(f(g)) f'(g)` and whose every vector is a spin-network state
`Ψ_{j,T}` with an intertwiner `T_v ∈ Inv_v(j)` at every vertex. -/
theorem exists_basis_invariants_spinNetwork (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D)) :
    ∃ b : Basis (Σ j : E → ι, ∀ v, Fin (finrank ℂ (intertwiners Λ D j v))) ℂ
        (gaugeRep (G := G) Λ).invariants,
      (∀ p p', star (b p : (E → G) → ℂ) ⬝ᵥ (b p' : (E → G) → ℂ) = if p = p' then 1 else 0) ∧
        ∀ p : Σ j : E → ι, ∀ v, Fin (finrank ℂ (intertwiners Λ D j v)),
          ∃ T : ∀ v, VertexIdx Λ d p.1 v → ℂ, (∀ v, T v ∈ intertwiners Λ D p.1 v) ∧
            (b p : (E → G) → ℂ) = spinNetwork Λ D p.1 T :=
  ⟨orthonormalSpinNetworkBasis Λ hU hD, star_orthonormalSpinNetworkBasis_dotProduct Λ hU hD,
    fun p ↦ ⟨fun v ↦ intertwinerBasis Λ D p.1 v (p.2 v),
      fun v ↦ (intertwinerBasis Λ D p.1 v (p.2 v)).property,
      orthonormalSpinNetworkBasis_apply Λ hU hD p⟩⟩

end GroupElement

end LGT

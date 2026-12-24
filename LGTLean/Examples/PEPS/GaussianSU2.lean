/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.SU2Haar
import LGTLean.Realization.SU2Schur
import LGTLean.States.PEPS.Fermionic.GaugedCompact
import LGTLean.States.PEPS.Fermionic.GaussianMultiplet

/-!
# Gaussian fermionic projected entangled pair states with gauge group `SU(2)`

On an arbitrary finite lattice let the modes at every vertex and at every end of a link be
doublets of `SU(2)`, any number of them. Two doublets have one invariant form, `ε`, so arbitrary
matrices `τ x` between the doublets at a vertex and `β e` between those at the two ends of a link
give a Gaussian state with the symmetry (`LGT.FermionicPEPS.GaugedSU2.gaussian`). The gauged state
is a gauge-invariant vector of `L²(SU(2)^E; Λ)`, and for the normalized Haar measure

`⟨W_j(C)⟩ = ∫ D𝒢 tr D^j(hol_C 𝒢) p(𝒢)`, `p(𝒢) = w(𝒢) / ∫ D𝒢' w(𝒢')`,
`w(𝒢) = √det((1 - Γ_in(𝒢) M_D)/2)`

(`LGT.FermionicPEPS.GaugedSU2.expect_wilsonLoop`, `LGT.FermionicPEPS.GaugedSU2.density_eq`).

In arXiv:1607.08115 every leg and the matter carry one doublet, and the modes of some legs
transform under `D(g⁻¹)ᵀ = ε⁻¹ D(g) ε` instead of `D(g)`; the change of modes by `ε` on these legs
turns that state into the one of this file. The fiducial states with the assignment of the source
are in `LGTLean/Examples/PEPS/FermionicSU2Vertex.lean`.

Sources: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, lines 55–94, 159–206; Zohar, Wahl, Burrello
and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, lines 412–490 and 886–974.
-/

open Matrix MeasureTheory ManyBody.FibreL2

noncomputable section

namespace LGT

namespace FermionicPEPS

namespace GaugedSU2

open FermionFock SU2Irreps
open scoped FermionFock

/-- The defining representation of `SU(2)`. -/
def doublet : SU2 →* Matrix (Fin 2) (Fin 2) ℂ :=
  (specialUnitaryGroup (Fin 2) ℂ).subtype

theorem continuous_doublet : Continuous doublet :=
  continuous_subtypeVal

theorem doublet_mem_unitaryGroup (g : SU2) : doublet g ∈ unitaryGroup (Fin 2) ℂ :=
  g.property.1

/-- `g ε gᵀ = det(g) ε = ε`. Source: arXiv:1607.08115, lines 412–440. -/
theorem doublet_mul_eps_mul_transpose (g : SU2) :
    doublet g * eps * (doublet g)ᵀ = eps := by
  rw [mul_eps_mul_transpose, show (doublet g).det = 1 from g.property.2, one_smul]

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {κ : V → Type*} {ρ σ : E → Type*}
  [∀ x, Fintype (κ x)] [∀ x, DecidableEq (κ x)] [∀ e, Fintype (ρ e)] [∀ e, DecidableEq (ρ e)]
  [∀ e, Fintype (σ e)] [∀ e, DecidableEq (σ e)] {Λ : Lattice V E}

/-- **The Gaussian state of doublets of `SU(2)`**, for arbitrary matrices between the doublets of
every vertex and of every link. Source: arXiv:1607.08115, lines 412–490. -/
def gaussian (τ : ∀ x, Matrix (VertexMode κ ρ σ Λ x) (VertexMode κ ρ σ Λ x) ℂ)
    (β : ∀ e, Matrix (ρ e ⊕ σ e) (ρ e ⊕ σ e) ℂ) :
    FermionicPEPS Λ (fun x ↦ multipletRep (κ x) doublet) (fun e ↦ multipletRep (ρ e) doublet)
      fun e ↦ multipletRep (σ e) doublet :=
  multipletGaussian doublet_mem_unitaryGroup doublet_mul_eps_mul_transpose τ β

variable (T : FermionicPEPS Λ (fun x ↦ multipletRep (κ x) doublet)
  (fun e ↦ multipletRep (ρ e) doublet) fun e ↦ multipletRep (σ e) doublet)

/-- **The gauged state** of a fermionic projected entangled pair state of doublets, a vector of
`L²(SU(2)^E; Λ)`. -/
def gaugedState : Lp (Fock (Mode (fun x ↦ κ x × Fin 2) (fun e ↦ ρ e × Fin 2)
    fun e ↦ σ e × Fin 2)) 2 (Measure.pi fun _ : E ↦ haarSU2) :=
  T.gaugedStateL2 haarSU2 fun e ↦ continuous_multipletRep (ρ e) continuous_doublet

/-- **The gauged state is gauge invariant**, for the gauge field in the representation of spin
`j = k/2`. Source: arXiv:1607.08115, lines 940–974. -/
theorem gaugedState_mem_physical (k : ℕ) :
    gaugedState T ∈ (compactSystem (fun e ↦ ρ e × Fin 2) (fun e ↦ σ e × Fin 2) Λ
      (fun x ↦ multipletRep (κ x) doublet) haarSU2 (continuous_wignerHom k)).physical :=
  T.gaugedStateL2_mem_physical haarSU2 _ _

/-- **A Wilson loop of spin `j = k/2`** has the expectation value `∫ D𝒢 tr D^j(hol_C 𝒢) p(𝒢)`.
Source: arXiv:1710.11013, lines 188–206. -/
theorem expect_wilsonLoop (k : ℕ) {x : V} (c : Λ.Path x x) :
    expect ((compactSystem (fun e ↦ ρ e × Fin 2) (fun e ↦ σ e × Fin 2) Λ
        (fun x ↦ multipletRep (κ x) doublet) haarSU2 (continuous_wignerHom k)).wilsonLoop c)
        (gaugedState T) =
      ∫ g, (wignerHom k (c.holonomy g)).trace *
        (density (Measure.pi fun _ : E ↦ haarSU2) T.backgroundState g : ℂ)
          ∂Measure.pi fun _ : E ↦ haarSU2 :=
  T.expect_wilsonLoop haarSU2 _ _ c

/-- **The probability density of a background field for the Gaussian state of doublets.** Source:
arXiv:1710.11013, lines 198–206 and appendix `appd`, lines 503–522. -/
theorem density_eq (τ : ∀ x, Matrix (VertexMode κ ρ σ Λ x) (VertexMode κ ρ σ Λ x) ℂ)
    (β : ∀ e, Matrix (ρ e ⊕ σ e) (ρ e ⊕ σ e) ℂ) (g : E → SU2) :
    density (Measure.pi fun _ : E ↦ haarSU2) (gaussian τ β).backgroundState g =
      overlapWeight Λ (fun x ↦ multipletVertexMatrix eps Λ x (τ x))
          (fun e ↦ multipletBondMatrix eps e (β e))
          (fun e ↦ multipletRep (ρ e) doublet) g /
        ∫ g', overlapWeight Λ (fun x ↦ multipletVertexMatrix eps Λ x (τ x))
          (fun e ↦ multipletBondMatrix eps e (β e))
          (fun e ↦ multipletRep (ρ e) doublet) g' ∂Measure.pi fun _ : E ↦ haarSU2 :=
  density_gaussian haarSU2 (hT := vertexRep_multipletVertexMatrix doublet_mul_eps_mul_transpose τ)
    (hB := linkRep_multipletBondMatrix doublet_mem_unitaryGroup doublet_mul_eps_mul_transpose β)
    (fun e g ↦ multipletRep_mem_unitaryGroup (ρ e) (doublet_mem_unitaryGroup g)) g

end GaugedSU2

end FermionicPEPS

end LGT

end

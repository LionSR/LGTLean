/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.OrientationReversal
import LGTLean.Reduction.ContractiveLinkNorms
import LGTLean.Reduction.GaussPenaltyLinkHopping

/-!
# Gauge systems with contractive links and canonical fermions

The estimates for the Hamiltonian
```
H₀ = Σ_e h_e + Σ_v m_v + Σ_p β_p W(p) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)
```
of a lattice gauge theory on any finite lattice need little of the observables: the reverse link
variables are the adjoints of the link variables, these are contractions as matrices of
observables, and the matter operators have norm at most one, with self-adjoint string elements
(`LGT.GaugeSystem.IsContractiveFermionSystem`). It is not assumed that the gauge group acts
unitarily. Then a plaquette and a hop have norm at most the dimension of the representation, and the
Hamiltonian is self-adjoint term by term.

## Main definitions

* `LGT.GaugeSystem.IsContractiveFermionSystem` — the hypotheses on the observables.
* `LGT.GaugeSystem.IsContractiveFermionSystem.termBounds` — the numbers and strengths of the terms.

## Main results

* `LGT.GaugeSystem.IsContractiveFermionSystem.strength_termBounds`.
* `LGT.GaugeSystem.IsContractiveFermionSystem.star_gather_linkHopping`.
-/

open Finset Matrix
open scoped NNReal

noncomputable section

namespace LGT

namespace GaugeSystem

open ManyBody ManyBody.Potential

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} {𝒜 : Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  [CStarAlgebra 𝒜]

/-- **A gauge system with contractive links and fermions in a C⋆-algebra of observables**: the
reverse link variables are the adjoints, the link variables are contractions as matrices of
observables, `ψ†` is the adjoint of `ψ`, of norm at most one, and the string elements `τ_v` are
self-adjoint. -/
structure IsContractiveFermionSystem (S : GaugeSystem Λ D AL AM 𝒜) (τ : ∀ v, AM v) : Prop where
  isAdjointLink : S.IsAdjointLink
  isContraction_U : ∀ e, (S.U e).IsContraction
  isJWString : ∀ v, (S.matter v).IsJWString (τ v)
  isSelfAdjointString : IsSelfAdjointString S τ
  isAdjointMatter : IsAdjointMatter S
  norm_ψ_le_one : ∀ v a, ‖S.matterEmb v ((S.matter v).ψ a)‖ ≤ 1

variable [LinearOrder V] [Fintype V] [Fintype E] {S : GaugeSystem Λ D AL AM 𝒜} {τ : ∀ v, AM v}
  (hS : S.IsContractiveFermionSystem τ) {elec : ∀ e, AL e}
  {helec : ∀ e, elec e ∈ (S.link e).invariants} {mass : ∀ v, AM v}
  {hmass : ∀ v, mass v ∈ (S.matter v).invariants} {P : Type*} [Fintype P]
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}

/-- The Kogut–Susskind structure of the Hamiltonian. -/
local notation "𝕂" =>
  KogutSusskind.linkHopping S elec helec mass hmass plaq β t fun e ↦ star (t e)

namespace IsContractiveFermionSystem

section Bounds

variable {J : Type*} [Fintype J] {T : J → Finset V} {W : J → 𝒜} {g p s b r : ℕ}
  {ε μ β₀ t₀ δ : ℝ≥0} (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g)
  (hp : ∀ x, #{q | x ∈ (plaq q).2.vertices} ≤ p) (hsz : ∀ q, #(plaq q).2.vertices ≤ s)
  (hb : ∀ x, #{j | x ∈ T j} ≤ b) (hr : ∀ j, #(T j) ≤ r) (hε : ∀ e, ‖S.linkEmb e (elec e)‖ ≤ ε)
  (hμ : ∀ v, ‖S.matterEmb v (mass v)‖ ≤ μ) (hβ : ∀ q, ‖β q‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀)
  (hδ : ∀ j, ‖W j‖ ≤ δ)

variable (elec helec mass hmass plaq β t T W) in
include hS hg hp hsz hb hr hε hμ hβ ht hδ in
/-- **The numbers and the strengths of the terms** of the Hamiltonian, from the degree of the
lattice and the couplings: a plaquette and a hop have norm at most the dimension of the
representation times the coupling. -/
def termBounds : (𝕂).TermBounds ((𝕂).fermionicTerm τ) T W :=
  KogutSusskind.linkHoppingTermBounds τ elec helec mass hmass plaq β t (fun e ↦ star (t e)) T W hg
    hp hsz hb hr hε hμ hβ ht (fun e ↦ (norm_star _).trans_le (ht e)) hδ
    (fun _ ↦ norm_wilsonLoop_le_card hS.isAdjointLink hS.isContraction_U _)
    (fun _ ↦ norm_fermionHopping_le_card hS.isAdjointLink hS.isContraction_U
      (fun v ↦ (hS.isJWString v).mul_self) hS.isSelfAdjointString hS.isAdjointMatter
      hS.norm_ψ_le_one _)
    fun _ ↦ norm_fermionHopping_le_card hS.isAdjointLink hS.isContraction_U
      (fun v ↦ (hS.isJWString v).mul_self) hS.isSelfAdjointString hS.isAdjointMatter
      hS.norm_ψ_le_one _

theorem strength_termBounds (κ : ℝ) :
    (termBounds hS elec helec mass hmass plaq β t T W hg hp hsz hb hr hε hμ hβ ht hδ).strength κ =
      couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ :=
  KogutSusskind.strength_linkHoppingTermBounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ κ

end Bounds

include hS

/-- **The potential of the Hamiltonian is self-adjoint**: every term is sent to its adjoint by the
exchange of the two directions of every link and of the two orientations of every plaquette. -/
theorem star_gather_linkHopping (hel : ∀ e, IsSelfAdjoint (S.linkEmb e (elec e)))
    (hma : ∀ v, IsSelfAdjoint (S.matterEmb v (mass v))) {ρ : P → P}
    (hρ : S.IsOrientationReversal plaq β ρ) :
    star (gather (𝕂).vertexSupport ((𝕂).fermionicTerm τ)) =
      gather (𝕂).vertexSupport ((𝕂).fermionicTerm τ) :=
  KogutSusskind.star_gather_linkHopping hρ.involutive hρ.vertices <|
    KogutSusskind.fermionicTerm_linkHoppingSwap _ _ _ _ _ _ _ _ _ hel hma hρ.coupling
      (fun q ↦ (hρ.wilsonLoop q).trans (star_wilsonLoop hS.isAdjointLink _).symm)
      (fun _ ↦ rfl)
      fun _ ↦ star_fermionHopping hS.isSelfAdjointString hS.isAdjointMatter _ _
        fun a b ↦ star_wilsonLine hS.isAdjointLink _ a b

end IsContractiveFermionSystem

end GaugeSystem

end LGT

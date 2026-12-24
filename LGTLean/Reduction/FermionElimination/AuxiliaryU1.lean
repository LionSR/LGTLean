/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.AuxiliaryU1
import LGTLean.Reduction.FermionElimination.AuxiliaryModes
import LGTLean.Gauge.SystemMap
import LGTLean.Rep.Basic

/-!
# `SU(N)` through an auxiliary `U(1)` gauge field

Zohar and Cirac eliminate the fermions of an `SU(N)` lattice gauge theory by embedding it into a
`U(N)` theory (arXiv:1905.00652, lines 752–833): an auxiliary `U(1)` gauge field without dynamics
on every link, the link variables `U' = U e^{iφ}`, and the Hamiltonian `H_{U(N)}` obtained by
replacing `U` by `U'` everywhere. The enlarged gauge group `G × U(1)` has the central element
`(1, -1)`, represented by `-1` on the fermions, so the fermion elimination of arXiv:1805.05347
applies to the enlarged theory (arXiv:1905.00652, line 752: "the `U(1)` auxiliary field should be
introduced before converting the fermions to bosons").

The source relates the two theories through the configuration `|{φ = 0}⟩` of the auxiliary field
and the group average `|Ψ⟩ = 𝒩^{-1/2} ∫ 𝒟α e^{-i√(2N) Σ_x (D_0(x) - Q_0(x)) α(x)} |ψ⟩ ⊗ |{φ = 0}⟩`
(`Psi`, lines 764–770), normalized by `𝒩 = δ(0)^{N_L - N_V} (2π)^{N_V}` (line 809). In the flux
basis, where the auxiliary links carry finitely supported wave functions of an integer flux,
`|{φ = 0}⟩ = Σ_l |l⟩` is not a state and `δ(0)` has no meaning. This file states the content of
the source's argument without either: the source's `|Ψ⟩` is determined by its pairings
`⟨Ψ|χ⟩ = ⟨ψ| ev(Πχ)⟩` with the finitely supported states `χ` of the enlarged theory, where `Π` is
the average over the auxiliary `U(1)` gauge transformations, which on a finitely supported wave
function is the projection onto its components without auxiliary charge, and `ev` is the
evaluation `⟨{φ = 0}|` of the auxiliary field, which is defined on finitely supported wave
functions (`LGT.AuxiliaryU1.phiZeroAll`). On the physical states of the enlarged theory,
`ev ∘ Π = ev`.

The statements are about the evaluation map `ev : M ⊗ ℱ → M`, `m ⊗ χ_aux ↦ ⟨{φ = 0}|χ_aux⟩ m`:

* `ev H_{U(N)} = H_{SU(N)} ev` on every state (lines 758–762 and 818–826: `H_{U(N)}` commutes
  with all `φ`, and `⟨{φ = 0}|H_{U(N)}|{φ = 0}⟩ = H_{SU(N)}`), so
  `⟨Ψ_1|H_{U(N)}|χ⟩ = ⟨ψ_1|H_{SU(N)} ev χ⟩`, the source's preservation of the matrix elements of
  the Hamiltonian in the dual form;
* `ev Θ'_{(g, 1)} = Θ_g ev`: `ev` maps the states invariant under `G × U(1)` to states invariant
  under `G` (line 770: "`|Ψ⟩` ... has the complete `U(N)` gauge invariance").

## Main definitions

* `LGT.GaugeSystem.u1Extension` — the system enlarged by the auxiliary `U(1)` field in the flux
  basis, on `End M ⊗ End ℱ`.
* `LGT.GaugeSystem.u1ExtensionRep` — the same system acting on `M ⊗ ℱ`.
* `LGT.GaugeSystem.evalPhiZero` — the evaluation `ev` of the auxiliary field at `φ = 0`.
* `LGT.GaugeSystem.u1EliminationSetup` — the fermion elimination of the enlarged system with
  `z = (1, -1)`.

## Main results

* `LGT.GaugeSystem.evalPhiZero_comp_fermionicHamiltonian` — `ev H_{U(N)} = H_{SU(N)} ev`.
* `LGT.GaugeSystem.evalPhiZero_comp_gauge_inl` — `ev Θ'_{(g, 1)} = Θ_g ev`.
* `LGT.GaugeSystem.evalPhiZero_mem_physical` — `ev` maps physical states of the enlarged
  theory to physical states of the original one.
* `LGT.GaugeSystem.u1Extension_globalConj_fermionicHamiltonian` — the transformed enlarged
  Hamiltonian.

## Deviations from the source

Recorded in `docs/paper-gaps/zc19_auxiliary_u1_average.tex`.

* **Local fix (normalization `δ(0)`):** the map `|ψ⟩ ↦ |Ψ⟩` of the source lands outside the
  finitely supported states whenever the lattice has a closed path; it is replaced by its dual,
  the evaluation `ev`, defined on the finitely supported states and intertwining the
  Hamiltonians and the gauge transformations without normalization.
* The auxiliary gauge group is `G × U(1)`, not `U(N) = (SU(N) × U(1))/ℤ_N`; both have the same
  invariant states, and `U(N)` is the image of `G × U(1)` under the representation
  `D'(g, θ) = θ D(g)` (the quotient is ignored in the source as well, lines 754–758).

The image and the kernel of `ev` on the physical states, and the isomorphism of the physical
spaces claimed at lines 828–833, are in `AuxiliaryU1Physical.lean`.
-/

open Matrix
open scoped TensorProduct

noncomputable section

namespace LGT

open AuxiliaryU1 FermionElimination

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {M : Type*} [AddCommGroup M] [Module ℂ M] (GS : GaugeSystem Λ D AL AM (Module.End ℂ M))
  (c : ∀ v, (GS.matter v).AuxCharge circleRep) [DecidableEq E]

/-- **The system enlarged by the auxiliary `U(1)` field** in the flux basis: the gauge group
`G × U(1)`, the link `AL e ⊗ End(ℤ →₀ ℂ)` with `U' = U e^{iφ}`, the matter coupled to `U(1)`
through `c`. Source: arXiv:1905.00652, lines 752–758. -/
abbrev u1Extension :
    GaugeSystem Λ (auxRep D circleRep) (fun e ↦ AL e ⊗[ℂ] Module.End ℂ (ℤ →₀ ℂ)) AM
      (Module.End ℂ M ⊗[ℂ] Module.End ℂ (FluxSpace E)) :=
  GS.auxExtension AuxiliaryU1.link c (fluxSite E) (fluxSite_commute E)

/-- The operators of `M` and of the auxiliary field acting on `M ⊗ ℱ`. -/
abbrev tensorRep (M : Type*) [AddCommGroup M] [Module ℂ M] (E : Type*) :
    Module.End ℂ M ⊗[ℂ] Module.End ℂ (FluxSpace E) →ₐ[ℂ]
      Module.End ℂ (M ⊗[ℂ] FluxSpace E) :=
  Module.endTensorEndAlgHom

/-- **The enlarged system acting on the states** `M ⊗ ℱ` of the original theory and the
auxiliary field. -/
abbrev u1ExtensionRep :
    GaugeSystem Λ (auxRep D circleRep) (fun e ↦ AL e ⊗[ℂ] Module.End ℂ (ℤ →₀ ℂ)) AM
      (Module.End ℂ (M ⊗[ℂ] FluxSpace E)) :=
  (GS.u1Extension c).map (tensorRep M E)

/-- **The enlarged Hamiltonian** `H_{U(N)}`: the couplings of `K` with the link variables
`U' = U e^{iφ}` (arXiv:1905.00652, line 758). The mass terms must commute with the auxiliary
charges. -/
abbrev KogutSusskind.u1Extension {GS : GaugeSystem Λ D AL AM (Module.End ℂ M)} {P H : Type*}
    (K : GS.KogutSusskind P H) (c : ∀ v, (GS.matter v).AuxCharge circleRep)
    (hmass : ∀ v x, Commute (K.mass v) ((c v).charge x)) :
    (GS.u1Extension c).KogutSusskind P H :=
  K.auxExtension AuxiliaryU1.link c (fluxSite E) (fluxSite_commute E) hmass

variable (M E) [Fintype E]

/-- **The evaluation of the auxiliary field at `φ = 0`**, `m ⊗ χ ↦ ⟨{φ = 0}|χ⟩ m`: the
finitely supported form of the pairing with `|{φ = 0}⟩` of arXiv:1905.00652, lines 760–762. -/
def evalPhiZero : M ⊗[ℂ] FluxSpace E →ₗ[ℂ] M :=
  TensorProduct.rid ℂ M ∘ₗ LinearMap.lTensor M (phiZeroAll E)

variable {M E}

omit [DecidableEq E] in
@[simp]
theorem evalPhiZero_tmul (m : M) (x : FluxSpace E) :
    evalPhiZero E M (m ⊗ₜ x) = phiZeroAll E x • m := by
  simp [evalPhiZero]

omit [DecidableEq E] in
/-- An operator `a ⊗ b` with `⟨{φ = 0}| b = ⟨{φ = 0}|` satisfies `ev (a ⊗ b) = a ev`. -/
theorem evalPhiZero_comp_tensorRep (a : Module.End ℂ M) {b : Module.End ℂ (FluxSpace E)}
    (hb : phiZeroAll E ∘ₗ b = phiZeroAll E) :
    evalPhiZero E M ∘ₗ tensorRep M E (a ⊗ₜ b) = a ∘ₗ evalPhiZero E M := by
  refine TensorProduct.ext' fun m x ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, tensorRep, Module.endTensorEndAlgHom_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, evalPhiZero_tmul, map_smul]
  rw [← LinearMap.comp_apply (phiZeroAll E) b, hb]

omit [DecidableEq E] in
theorem phiZeroAll_comp_phiZeroOp : phiZeroAll E ∘ₗ phiZeroOp E = phiZeroAll E := by
  refine LinearMap.ext fun x ↦ ?_
  simp [phiZeroOp_apply, phiZeroAll_basisVec]

/-- **`ev H_{U(N)} = H_{SU(N)} ev`.** Evaluating the auxiliary field at `φ = 0` after the enlarged
Hamiltonian is the same as evaluating it before the original Hamiltonian, on every state of
`M ⊗ ℱ`. This is the identity `⟨{φ = 0}|H_{U(N)}|{φ = 0}⟩ = H_{SU(N)}` of arXiv:1905.00652,
lines 758–762, and gives `⟨Ψ_1|H_{U(N)}|Ψ_2⟩ = ⟨ψ_1|H_{SU(N)}|ψ_2⟩` (lines 818–830) in the dual
form `ev (H_{U(N)} χ) = H_{SU(N)} (ev χ)`, with no normalization. -/
theorem evalPhiZero_comp_fermionicHamiltonian [LinearOrder V] [Fintype V] {P H : Type*}
    [Fintype P] [Fintype H] (τ : ∀ v, AM v) (K : GS.KogutSusskind P H)
    (hmass : ∀ v x, Commute (K.mass v) ((c v).charge x)) :
    evalPhiZero E M ∘ₗ tensorRep M E
        ((K.u1Extension c hmass).fermionicHamiltonian τ) =
      K.fermionicHamiltonian τ ∘ₗ evalPhiZero E M := by
  have h1 := K.tmul_mul_auxExtension_fermionicHamiltonian AuxiliaryU1.link c (fluxSite E)
    (fluxSite_commute E) τ hmass (phiZeroOp_mul_fluxSite_U E) (phiZeroOp_mul_fluxSite_Urev E)
  have hω := evalPhiZero_comp_tensorRep (M := M) (1 : Module.End ℂ M)
    (phiZeroAll_comp_phiZeroOp (E := E))
  calc evalPhiZero E M ∘ₗ tensorRep M E
        ((K.u1Extension c hmass).fermionicHamiltonian τ)
      = (evalPhiZero E M ∘ₗ tensorRep M E (1 ⊗ₜ phiZeroOp E)) ∘ₗ tensorRep M E
        ((K.u1Extension c hmass).fermionicHamiltonian τ) := by
        rw [hω, Module.End.one_eq_id, LinearMap.id_comp]
    _ = evalPhiZero E M ∘ₗ tensorRep M E (K.fermionicHamiltonian τ ⊗ₜ phiZeroOp E) := by
        rw [LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← map_mul, h1]
    _ = K.fermionicHamiltonian τ ∘ₗ evalPhiZero E M :=
        evalPhiZero_comp_tensorRep _ phiZeroAll_comp_phiZeroOp

/-- **`ev Θ'_{(g, 1)} = Θ_g ev`**: the evaluation at `φ = 0` intertwines the transformations of
`G` of the enlarged system with those of the original one. -/
theorem evalPhiZero_comp_gauge_inl [Fintype V] (g : V → G) :
    evalPhiZero E M ∘ₗ
        ((GS.u1ExtensionRep c).gauge (fun v ↦ (g v, (1 : Circle))) :
          Module.End ℂ (M ⊗[ℂ] FluxSpace E)) =
      (GS.gauge g : Module.End ℂ M) ∘ₗ evalPhiZero E M := by
  rw [coe_map_gauge, coe_auxExtension_gauge_inl]
  exact evalPhiZero_comp_tensorRep _ (LinearMap.comp_id _)

/-- **The evaluation at `φ = 0` maps physical states to physical states**: a state of `M ⊗ ℱ`
invariant under `G × U(1)` evaluates to a state invariant under `G`. Source:
arXiv:1905.00652, lines 769–770. -/
theorem evalPhiZero_mem_physical [Fintype V] {χ : M ⊗[ℂ] FluxSpace E}
    (hχ : χ ∈ (GS.u1ExtensionRep c).physical) : evalPhiZero E M χ ∈ GS.physical := by
  refine (GS.mem_physical_iff _).2 fun g ↦ ?_
  have h := LinearMap.congr_fun (GS.evalPhiZero_comp_gauge_inl c g) χ
  simp only [LinearMap.coe_comp, Function.comp_apply] at h
  rw [← h, ((GS.u1ExtensionRep c).mem_physical_iff χ).1 hχ]

/-! ### The fermion elimination of the enlarged system -/

section Elimination

variable [Fintype V] [DecidableEq V]

/-- `D'(1, -1) = -1`: the element `(1, -1)` of `G × U(1)` acts as `-1` on the fermions, as the
element `-1` of `U(N)` does (arXiv:1805.05347, appendix A, lines 471–476). -/
theorem auxRep_circleRep_one_neg_one : auxRep D circleRep ((1 : G), (-1 : Circle)) = -1 := by
  simp

theorem one_neg_one_mul_self_circle : ((1 : G), (-1 : Circle)) * (1, -1) = 1 := by
  ext <;> simp

/-- **The fermion elimination of the system enlarged by the auxiliary `U(1)`**, with
`z = (1, -1)`: "the `U(1)` auxiliary field should be introduced before converting the fermions
to bosons" (arXiv:1905.00652, lines 752–754). -/
abbrev u1EliminationSetup (τ : ∀ v, AM v) (hτ : ∀ v, τ v * τ v = 1) (O : LinkOrder Λ) :
    Setup O (AuxAlgebra (Module.End ℂ M ⊗[ℂ] Module.End ℂ (FluxSpace E)) V E) :=
  (GS.u1Extension c).eliminationSetup τ ((1 : G), (-1 : Circle)) O hτ
    one_neg_one_mul_self_circle

/-- **The transformed enlarged Hamiltonian**: the fermion elimination of arXiv:1805.05347 applied
to `H_{U(N)}`, for any group `G`, in particular `SU(N)` for every `N`. Source:
arXiv:1905.00652, lines 752–754 and 833, with arXiv:1805.05347, lines 275–302. -/
theorem u1Extension_globalConj_fermionicHamiltonian [LinearOrder V] {P H : Type*} [Fintype P]
    [Fintype H] (τ : ∀ v, AM v) (hJW : ∀ v, (GS.matter v).IsJWString (τ v))
    (hτc : ∀ v x, Commute (τ v) ((c v).charge x)) (O : LinkOrder Λ) (K : GS.KogutSusskind P H)
    (hmass : ∀ v x, Commute (K.mass v) ((c v).charge x)) (hmτ : ∀ v, Commute (τ v) (K.mass v))
    {Ω : AuxAlgebra (Module.End ℂ M ⊗[ℂ] Module.End ℂ (FluxSpace E)) V E}
    (hΩ : ∀ ℓ, (GS.u1EliminationSetup c τ (fun v ↦ (hJW v).mul_self) O).ffDag ℓ * Ω = Ω) :
    (GS.u1EliminationSetup c τ (fun v ↦ (hJW v).mul_self) O).globalConj
        (physEmb _ V E
          ((K.u1Extension c hmass).fermionicHamiltonian τ)) * Ω =
      (∑ e, physEmb _ V E ((GS.u1Extension c).linkEmb e (K.electric e ⊗ₜ 1)) +
        (∑ v, physEmb _ V E ((GS.u1Extension c).matterEmb v (K.mass v)) +
          (∑ p, (K.plaquetteCoupling p * O.pathCoeff (K.plaquette p).2) •
              ((GS.u1EliminationSetup c τ (fun v ↦ (hJW v).mul_self) O).pathXi
                  (K.plaquette p).2 *
                physEmb _ V E ((GS.u1Extension c).wilsonLoop (K.plaquette p).2)) +
            ∑ h, (K.hopCoupling h * O.pathCoeff (K.hop h).2.2) •
              ((GS.u1EliminationSetup c τ (fun v ↦ (hJW v).mul_self) O).pathXi
                  (K.hop h).2.2 *
                (GS.u1Extension c).etaHopping τ (K.hop h).2.2)))) * Ω :=
  (GS.u1Extension c).globalConj_fermionicHamiltonian τ _ auxRep_circleRep_one_neg_one
    (fun v ↦ (hJW v).auxExtension (c v) (hτc v))
    (K.u1Extension c hmass) hmτ hΩ

end Elimination

end GaugeSystem

end LGT

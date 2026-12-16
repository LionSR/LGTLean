/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Z2Extension
import LGTLean.Reduction.FermionElimination.MajoranaVacuum

/-!
# Elimination of the fermions through an auxiliary `ℤ₂` gauge field

The fermion elimination of Zohar and Cirac for any gauge group `G` and any representation `D` of
it on the fermions, by way of the auxiliary `ℤ₂` gauge field of arXiv:1805.05347, Sec. 4
(lines 364–450). The enlarged system of `LGT.GaugeSystem.z2Extension` has the gauge group
`G × ℤ₂`, whose element `z = (1, -1)` is central, of order two and represented by `-1` on the
fermions; the generic theorem `LGT.GaugeSystem.globalConj_fermionicHamiltonian` therefore
applies to it with `P'_ℓ = X_ℓ` (`LGT.GaugeSystem.z2EliminationSetup_P`), whatever `G` is: for
`SU(2N + 1)`, for which no element `z` of `G` itself exists (arXiv:1805.05347, lines 366–368 and
appendix A), and equally for any other group.

The transformed enlarged Hamiltonian keeps the electric and mass terms, and its magnetic and
hopping terms are those of `LGT.GaugeSystem.globalConj_fermionicHamiltonian` for the original
system, each multiplied by the string `∏_{ℓ ∈ p} Z_ℓ` of the auxiliary field along its path
(`LGT.GaugeSystem.z2Extension_etaHopping`). Since the auxiliary qubits are not touched by the
transformation, this is the statement "we can directly apply the procedure of the previous
section" of arXiv:1805.05347, lines 406–408. The relation of the enlarged model to the original
one is in `LGTLean.Gauge.Z2Extension`; its deviations from the source, among them that the
enlarged physical space on a lattice without dangling links sees only the states of even total
fermion parity, are recorded in `docs/paper-gaps/zc18_bulk_sign_factors.tex`.

## Main definitions

* `LGT.GaugeSystem.z2EliminationSetup` — the fermion elimination of the enlarged system, with
  `z = (1, -1)`.
* `LGT.FermionElimination.auxLift` — the inclusion `a ⊗ γ ↦ (a ⊗ 1) ⊗ γ` of the extended
  algebra of the original system into that of the enlarged one.

## Main results

* `LGT.GaugeSystem.z2EliminationSetup_P` — `P'_ℓ = X_ℓ`.
* `LGT.GaugeSystem.z2Extension_etaHopping` — the transformed enlarged hopping term is the
  transformed original one times the string of `Z`.
* `LGT.GaugeSystem.z2Extension_globalConj_fermionicHamiltonian` — the transformed enlarged
  Hamiltonian.
* `LGT.GaugeSystem.z2EliminationSetup_vacuum_ne_zero` — the vacuum projection of the modes of
  type II is nonzero.
-/

open scoped TensorProduct

noncomputable section

namespace LGT

open FermionElimination Z2Extension

namespace FermionElimination

/-- The inclusion `a ⊗ γ ↦ (a ⊗ 1) ⊗ γ` of the extended algebra of `𝒜` into that of `𝒜 ⊗ Q`. -/
abbrev auxLift (𝒜 Q V E : Type*) [Ring 𝒜] [Algebra ℂ 𝒜] [Ring Q] [Algebra ℂ Q] [Fintype V]
    [Fintype E] : AuxAlgebra 𝒜 V E →ₐ[ℂ] AuxAlgebra (𝒜 ⊗[ℂ] Q) V E :=
  Algebra.TensorProduct.map Algebra.TensorProduct.includeLeft (AlgHom.id ℂ _)

end FermionElimination

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (GS : GaugeSystem Λ D AL AM 𝒜) {τ : ∀ v, AM v}
  (hJW : ∀ v, (GS.matter v).IsJWString (τ v)) {Q : Type*} [Ring Q] [Algebra ℂ Q]
  (q : E → Qubit →ₐ[ℂ] Q) (hq : Pairwise fun e e' ↦ ∀ a b, Commute (q e a) (q e' b))
  [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **The fermion elimination of the system with the auxiliary `ℤ₂` gauge field**: the
elimination of `LGT.GaugeSystem.eliminationSetup` for the enlarged system, with the element
`z = (1, -1)` of `G × ℤ₂`. Source: arXiv:1805.05347, lines 404–408. -/
abbrev z2EliminationSetup (O : LinkOrder Λ) : Setup O (AuxAlgebra (𝒜 ⊗[ℂ] Q) V E) :=
  (GS.z2Extension hJW q hq).eliminationSetup τ (1, -1) O (fun v ↦ (hJW v).mul_self)
    one_neg_one_mul_self

/-- **`P' = X`**: the operator `P'_ℓ` of the enlarged elimination is the Pauli matrix `X` of the
auxiliary qubit of `ℓ`, the operator `P' = X = e^{iπE'}` of arXiv:1805.05347, line 406. -/
theorem z2EliminationSetup_P (O : LinkOrder Λ) (ℓ : E) :
    (GS.z2EliminationSetup hJW q hq O).P ℓ = physEmb (𝒜 ⊗[ℂ] Q) V E (1 ⊗ₜ q ℓ pauliX) := by
  change physEmb (𝒜 ⊗[ℂ] Q) V E ((GS.z2Extension hJW q hq).linkEmb ℓ
    ((GS.link ℓ).z2Extension.left (1, -1))) = _
  rw [GaugeLink.z2Extension_left_one_neg_one, z2Extension_linkEmb_tmul, map_one]

omit [DecidableEq V] [DecidableEq E] in
/-- The operators of the auxiliary field commute with the operators of the original extended
algebra. -/
theorem commute_auxLift_physEmb (c : AuxAlgebra 𝒜 V E) (b : Q) :
    Commute (auxLift 𝒜 Q V E c)
      (physEmb (𝒜 ⊗[ℂ] Q) V E (Algebra.TensorProduct.includeRight b)) := by
  induction c using TensorProduct.inductionOn with
  | tmul x y =>
    exact commute_tmul (commute_tmul (Commute.one_right x) (Commute.one_left b))
      (Commute.one_right y)
  | add c c' hc hc' => rw [map_add]; exact hc.add_left hc'

omit [DecidableEq V] [DecidableEq E] in
theorem physEmb_tmul_eq_auxLift_mul (a : 𝒜) (b : Q) :
    physEmb (𝒜 ⊗[ℂ] Q) V E (a ⊗ₜ b) =
      auxLift 𝒜 Q V E (physEmb 𝒜 V E a) *
        physEmb (𝒜 ⊗[ℂ] Q) V E (Algebra.TensorProduct.includeRight b) := by
  change _ = (a ⊗ₜ (1 : Q)) ⊗ₜ (1 : MajoranaAlgebra (V ⊕ V × E)) * ((1 ⊗ₜ b) ⊗ₜ 1)
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul, mul_one]
  rfl

theorem z2Extension_auxMode (k : V ⊕ V × E) :
    (GS.z2Extension hJW q hq).auxMode τ k = auxLift 𝒜 Q V E (GS.auxMode τ k) := by
  rw [auxMode, auxMode, z2Extension_jwStringOn]
  rfl

/-- **The transformed enlarged hopping term** `η†_x W'(p) η_y` is the transformed original one
times the string of `Z` along `p`: `η†_x W(p) η_y ∏_{ℓ ∈ p} Z_ℓ`. Source: arXiv:1805.05347,
`Hhorvert2` (lines 380–388) and `etadef` (line 267). -/
theorem z2Extension_etaHopping [LinearOrder V] {x y : V} (p : Λ.Path x y) :
    (GS.z2Extension hJW q hq).etaHopping τ p =
      auxLift 𝒜 Q V E (GS.etaHopping τ p) * physEmb (𝒜 ⊗[ℂ] Q) V E (1 ⊗ₜ zString q p) := by
  set Z := physEmb (𝒜 ⊗[ℂ] Q) V E (Algebra.TensorProduct.includeRight (zString q p))
    with hZdef
  have hZ : ∀ c, Z * auxLift 𝒜 Q V E c = auxLift 𝒜 Q V E c * Z :=
    fun c ↦ (commute_auxLift_physEmb c _).eq.symm
  have hZ' : ∀ c d, Z * (auxLift 𝒜 Q V E c * d) = auxLift 𝒜 Q V E c * (Z * d) := by
    intro c d
    rw [← mul_assoc, hZ, mul_assoc]
  have hc : ∀ m, physEmb (𝒜 ⊗[ℂ] Q) V E ((GS.z2Extension hJW q hq).jwCreation τ x m) =
      auxLift 𝒜 Q V E (physEmb 𝒜 V E (GS.jwCreation τ x m)) := fun m ↦ by
    rw [z2Extension_jwCreation]
    rfl
  have ha : ∀ m, physEmb (𝒜 ⊗[ℂ] Q) V E ((GS.z2Extension hJW q hq).jwAnnihilation τ y m) =
      auxLift 𝒜 Q V E (physEmb 𝒜 V E (GS.jwAnnihilation τ y m)) := fun m ↦ by
    rw [z2Extension_jwAnnihilation]
    rfl
  rw [← Algebra.TensorProduct.includeRight_apply, ← hZdef]
  simp only [etaHopping, dotProduct, Matrix.mulVec, AlgHom.mapMatrix_apply, Matrix.map_apply,
    z2Extension_wilsonLine, physEmb_tmul_eq_auxLift_mul, ← hZdef, hc, ha, z2Extension_auxMode,
    map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc, hZ, hZ']

variable [LinearOrder V] {P H : Type*} [Fintype P] [Fintype H]

/-- **The transformed Hamiltonian with the auxiliary `ℤ₂` gauge field**, for any gauge group
`G` and any representation `D`. For couplings `K` whose mass terms commute with the string
elements, any order of the links, and the vacuum projection `Ω` of the modes of type II,
`𝒰 H' 𝒰† Ω = H̃' Ω` with
`H̃' = Σ_e E_e + Σ_v M_v + Σ_p β_p c_p ξ_p Tr W(p) ∏_{ℓ ∈ p} Z_ℓ
  + Σ_h t_h c_h ξ_h η†_{x_h} W(p_h) η_{y_h} ∏_{ℓ ∈ p_h} Z_ℓ`,
where `ξ` is built from the operators `P'_ℓ = X_ℓ`. Source: arXiv:1805.05347, lines 404–408,
with the transformed Hamiltonian of lines 275–302. -/
theorem z2Extension_globalConj_fermionicHamiltonian (O : LinkOrder Λ)
    (K : GS.KogutSusskind P H) (hmass : ∀ v, Commute (τ v) (K.mass v)) :
    (GS.z2EliminationSetup hJW q hq O).globalConj
        (physEmb (𝒜 ⊗[ℂ] Q) V E ((K.z2Extension hJW q hq hmass).fermionicHamiltonian τ)) *
        (GS.z2EliminationSetup hJW q hq O).vacuum =
      (∑ e, auxLift 𝒜 Q V E (physEmb 𝒜 V E (GS.linkEmb e (K.electric e))) +
        (∑ v, auxLift 𝒜 Q V E (physEmb 𝒜 V E (GS.matterEmb v (K.mass v))) +
          (∑ p, (K.plaquetteCoupling p * O.pathCoeff (K.plaquette p).2) •
              ((GS.z2EliminationSetup hJW q hq O).pathXi (K.plaquette p).2 *
                (auxLift 𝒜 Q V E (physEmb 𝒜 V E (GS.wilsonLoop (K.plaquette p).2)) *
                  physEmb (𝒜 ⊗[ℂ] Q) V E (1 ⊗ₜ zString q (K.plaquette p).2))) +
            ∑ h, (K.hopCoupling h * O.pathCoeff (K.hop h).2.2) •
              ((GS.z2EliminationSetup hJW q hq O).pathXi (K.hop h).2.2 *
                (auxLift 𝒜 Q V E (GS.etaHopping τ (K.hop h).2.2) *
                  physEmb (𝒜 ⊗[ℂ] Q) V E (1 ⊗ₜ zString q (K.hop h).2.2)))))) *
        (GS.z2EliminationSetup hJW q hq O).vacuum := by
  rw [(GS.z2Extension hJW q hq).globalConj_fermionicHamiltonian τ (1, -1) (z2Rep_one_neg_one D)
    (fun v ↦ (hJW v).z2Extension) (K.z2Extension hJW q hq hmass) hmass
    (Setup.ffDag_mul_vacuum _)]
  simp only [KogutSusskind.z2Extension, KogutSusskind.auxExtension, z2Extension_linkEmb_tmul,
    map_one, z2Extension_matterEmb, z2Extension_wilsonLoop, z2Extension_etaHopping,
    physEmb_tmul_eq_auxLift_mul, mul_one, one_mul]

omit [LinearOrder V] in
/-- **The vacuum projection of the modes of type II is nonzero** for the enlarged system, when
the observables of the original system and of the auxiliary field are nontrivial (for the
qubits on `⨂_e ℂ²`, `LGT.Z2Extension.qubitSite`). Source: arXiv:1805.05347, lines 205–220 and
257–265. -/
theorem z2EliminationSetup_vacuum_ne_zero [Nontrivial 𝒜] [Nontrivial Q] (O : LinkOrder Λ) :
    (GS.z2EliminationSetup hJW q hq O).vacuum ≠ 0 := by
  have : Nontrivial (𝒜 ⊗[ℂ] Q) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left ℂ 𝒜 Q
      (algebraMap ℂ Q).injective
  exact (GS.z2Extension hJW q hq).eliminationSetup_vacuum_ne_zero τ _ O _ _

end GaugeSystem

end LGT

end

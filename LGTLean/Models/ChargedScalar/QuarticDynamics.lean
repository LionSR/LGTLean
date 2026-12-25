/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.ChargedScalar.Dynamics
import LGTLean.Models.ChargedScalar.Quartic

/-!
# The dynamics of a charged scalar field with a quartic potential

Let the Hamiltonian `H_λ` of `LGTLean/Models/ChargedScalar/Quartic.lean`, with the quartic terms
`λ_v (φ†_v φ_v)²`, satisfy the conditions `LGT.ChargedScalar.IsSemibounded` for a bound from below.
Then, on a finite lattice without links from a vertex to itself, there is exactly one time evolution
`V(t) = e^{-itH_λ}` on the square-summable states (`LGT.ChargedScalar.quarticEvolution`,
`LGT.ChargedScalar.eq_quarticEvolution`).

* It preserves the physical Hilbert space and that of every sector of static charges
  (`LGT.ChargedScalar.preserves_physicalL2_quarticEvolution`,
  `LGT.ChargedScalar.preserves_sectorL2_quarticEvolution`), and commutes with the unitary gauge
  transformations (`LGT.ChargedScalar.gauge_quarticEvolution_apply`).
* It is the limit of the dynamics of the truncated Hamiltonians `p H_λ p`, where `p` is the
  projection onto the configurations with at most `N` particles and `N` antiparticles at every
  vertex and the fluxes of a finite set (`LGT.ChargedScalar.tendstoUniformlyOn_truncated_quartic`),
  without a rate. The Hamiltonian is truncated as a whole, not the fields in it.

For `λ = 0` the Hamiltonian is `LGT.ChargedScalar.hermitianHamiltonian`, whose dynamics in
`LGTLean/Models/ChargedScalar/Dynamics.lean` needs no bound from below. The statements are not taken
from a source.
-/

open scoped lp Topology
open ManyBody Filter

noncomputable section

namespace LGT

namespace ChargedScalar

open AbelianFlux Boson PureFlux BoseMatter BosonMatter

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* ℂˣ) (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)
  (s : V → ℤ) {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
  {f : E → F → ℝ} {W : V → ℕ → ℕ → ℝ} {r : V → ℝ} {t : E → ℂ} {lam : V → ℝ}
  (h : IsSemibounded Λ f W r t lam) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)

/-- **The time evolution** `e^{-iτH_λ}` of the theory with a quartic potential on the
square-summable states. -/
def quarticEvolution : UnitaryFlow ℓ²(Config Bool F V E, ℂ) :=
  .ofSelfAdjoint (isSelfAdjoint_closure_quarticHamiltonian χ u hc Λ s plaq β h hloop)

/-- The evolution solves the Schrödinger equation for all finite combinations of the product
states. -/
theorem isGeneratedBy_quarticEvolution :
    IsGeneratedBy (configBasis Bool F V E) (quarticEvolution χ u hc Λ s plaq β h hloop)
      (quarticHamiltonian χ u hc Λ s plaq β f W r t lam) :=
  isGeneratedBy_ofSelfAdjoint _

/-- **Uniqueness of the dynamics**: a strongly continuous unitary group that solves the Schrödinger
equation for the finite combinations of the product states is the time evolution. -/
theorem eq_quarticEvolution {U : UnitaryFlow ℓ²(Config Bool F V E, ℂ)}
    (hU : IsGeneratedBy (configBasis Bool F V E) U
      (quarticHamiltonian χ u hc Λ s plaq β f W r t lam)) :
    U = quarticEvolution χ u hc Λ s plaq β h hloop :=
  hU.eq_ofSelfAdjoint _

/-- **The time evolution preserves the Hilbert space of every sector of static charges.** -/
theorem preserves_sectorL2_quarticEvolution (ρ : (V → G) →* ℂˣ) :
    (quarticEvolution χ u hc Λ s plaq β h hloop).Preserves
      ((system χ u hc Λ s).sectorL2 (configBasis Bool F V E) ρ) :=
  GaugeSystem.KogutSusskind.preserves_sectorL2
    (K := quarticCouplings χ u hc Λ s plaq β f W r t lam)
    (gauge_configBasis χ u hc Λ (coe_charge_matter s))
    (isSelfAdjoint_closure_quarticHamiltonian χ u hc Λ s plaq β h hloop)
    (isGeneratedBy_quarticEvolution χ u hc Λ s plaq β h hloop) ρ

/-- **The time evolution preserves the physical Hilbert space.** -/
theorem preserves_physicalL2_quarticEvolution :
    (quarticEvolution χ u hc Λ s plaq β h hloop).Preserves
      ((system χ u hc Λ s).physicalL2 (configBasis Bool F V E)) :=
  preserves_sectorL2_quarticEvolution χ u hc Λ s plaq β h hloop 1

/-- **The time evolution commutes with the gauge transformations**, for unitary characters. -/
theorem gauge_quarticEvolution_apply (hχ : ∀ a g, ‖(χ a g : ℂ)‖ = 1) (g : V → G) (τ : ℝ)
    (ψ : ℓ²(Config Bool F V E, ℂ)) :
    extendL2 (configBasis Bool F V E) ((system χ u hc Λ s).gauge g : Module.End ℂ _)
        (quarticEvolution χ u hc Λ s plaq β h hloop τ ψ) =
      quarticEvolution χ u hc Λ s plaq β h hloop τ
        (extendL2 (configBasis Bool F V E) ((system χ u hc Λ s).gauge g : Module.End ℂ _) ψ) :=
  GaugeSystem.KogutSusskind.extendL2_gauge_apply_comm
    (K := quarticCouplings χ u hc Λ s plaq β f W r t lam)
    (isSelfAdjoint_closure_quarticHamiltonian χ u hc Λ s plaq β h hloop)
    (isGeneratedBy_quarticEvolution χ u hc Λ s plaq β h hloop)
    (GaugeSystem.isL2Bounded_gauge (gauge_configBasis χ u hc Λ (coe_charge_matter s))
      fun q ↦ norm_gaugePhase χ Λ (fun _ g n ↦ hc ▸ norm_chargeChar χ u hχ g n) hχ g q) τ ψ

/-- **Removal of the truncations**: the theories with at most `N_n` particles and `N_n`
antiparticles at every vertex and the fluxes of a finite set `K_n`, with the Hamiltonians
`p_n H_λ p_n`, converge to the untruncated theory when finally every flux belongs to `K_n`, and
`N_n → ∞`: the evolutions converge for every state, uniformly for `|τ| ≤ T`. -/
theorem tendstoUniformlyOn_truncated_quartic {ν : Type*} {l : Filter ν} {K : ν → Finset F}
    {N : ν → ℕ} (hK : ∀ a, ∀ᶠ n in l, a ∈ K n) (hN : Tendsto N l atTop)
    (ψ : ℓ²(Config Bool F V E, ℂ)) (T : ℝ) :
    TendstoUniformlyOn (fun n τ ↦ truncatedFlow
        (isSelfAdjoint_closure_quarticHamiltonian χ u hc Λ s plaq β h hloop) (K n) (N n) τ ψ)
      (fun τ ↦ quarticEvolution χ u hc Λ s plaq β h hloop τ ψ) l (Set.Icc (-T) T) :=
  tendstoUniformlyOn_truncatedFlow _ hK hN ψ T

end ChargedScalar

end LGT

end

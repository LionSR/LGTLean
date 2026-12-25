/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BoseMatter.Dynamics
import LGTLean.Models.ChargedScalar.SelfAdjoint

/-!
# The dynamics of abelian gauge theories with a charged scalar field

The Hamiltonian `H` of `LGTLean/Models/ChargedScalar/Defs.lean` on a finite lattice without links
from a vertex to itself has exactly one time evolution `V(t) = e^{-itH}` on the square-summable
states, for all real electric energies, on-site energies and pair amplitudes and all couplings
(`LGT.ChargedScalar.evolution`, `LGT.ChargedScalar.eq_evolution`). A mass term `M φ†φ` is included.

* It preserves the physical Hilbert space and that of every sector of static charges
  (`LGT.ChargedScalar.preserves_physicalL2_evolution`,
  `LGT.ChargedScalar.preserves_sectorL2_evolution`), and commutes with the unitary gauge
  transformations (`LGT.ChargedScalar.gauge_evolution_apply`).
* It is the limit of the dynamics of the bounded Hamiltonians `p H p`, where `p` is the projection
  onto the configurations with at most `N` particles and `N` antiparticles at every vertex and the
  fluxes of a finite set `K`, when these truncations are removed
  (`LGT.ChargedScalar.tendstoUniformlyOn_truncated`). Here `H` is truncated as a whole: the part
  `p φ†φ p` of a mass term is not the product of the truncated fields `p φ† p` and `p φ p`, since
  `p b b† p` is `N + 1` and `(p b p)(p b† p)` is zero on the states with `N` antiparticles.

The statements are not taken from a source; for the Hamiltonian see
`LGTLean/Models/ChargedScalar/Defs.lean`.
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
  (s : V → ℤ) {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (f : E → F → ℝ) (W : V → ℕ → ℕ → ℝ) (r : V → ℝ)
  (t : E → ℂ) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)

/-- **The time evolution** `e^{-iτH}` of the theory with a charged scalar field on the
square-summable states, for all energies and couplings. -/
def evolution : UnitaryFlow ℓ²(Config Bool F V E, ℂ) :=
  .ofSelfAdjoint (isSelfAdjoint_closure_hermitianHamiltonian χ u hc Λ s plaq β f W r t hloop)

/-- The evolution solves the Schrödinger equation for all finite combinations of the product
states. -/
theorem isGeneratedBy_evolution :
    IsGeneratedBy (configBasis Bool F V E) (evolution χ u hc Λ s plaq β f W r t hloop)
      (hermitianHamiltonian χ u hc Λ s plaq β f W r t) :=
  isGeneratedBy_ofSelfAdjoint _

/-- **Uniqueness of the dynamics**: a strongly continuous unitary group that solves the Schrödinger
equation for the finite combinations of the product states is the time evolution. -/
theorem eq_evolution {U : UnitaryFlow ℓ²(Config Bool F V E, ℂ)}
    (hU : IsGeneratedBy (configBasis Bool F V E) U
      (hermitianHamiltonian χ u hc Λ s plaq β f W r t)) :
    U = evolution χ u hc Λ s plaq β f W r t hloop :=
  hU.eq_ofSelfAdjoint _

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem coe_charge_matter (v : V) (g : G) :
    ((matter c (s v)).charge g : Module.End ℂ (Fock Bool)) =
      diagEnd (BosonMatter.chargeChar c charge (s v) g) := rfl

/-- **The time evolution preserves the Hilbert space of every sector of static charges.** -/
theorem preserves_sectorL2_evolution (ρ : (V → G) →* ℂˣ) :
    (evolution χ u hc Λ s plaq β f W r t hloop).Preserves
      ((system χ u hc Λ s).sectorL2 (configBasis Bool F V E) ρ) :=
  GaugeSystem.KogutSusskind.preserves_sectorL2 (K := couplings χ u hc Λ s plaq β f W r t)
    (gauge_configBasis χ u hc Λ (coe_charge_matter s))
    (isSelfAdjoint_closure_hermitianHamiltonian χ u hc Λ s plaq β f W r t hloop)
    (isGeneratedBy_evolution χ u hc Λ s plaq β f W r t hloop) ρ

/-- **The time evolution preserves the physical Hilbert space.** -/
theorem preserves_physicalL2_evolution :
    (evolution χ u hc Λ s plaq β f W r t hloop).Preserves
      ((system χ u hc Λ s).physicalL2 (configBasis Bool F V E)) :=
  preserves_sectorL2_evolution χ u hc Λ s plaq β f W r t hloop 1

/-- **The time evolution commutes with the gauge transformations**, for unitary characters. -/
theorem gauge_evolution_apply (hχ : ∀ a g, ‖(χ a g : ℂ)‖ = 1) (g : V → G) (τ : ℝ)
    (ψ : ℓ²(Config Bool F V E, ℂ)) :
    extendL2 (configBasis Bool F V E) ((system χ u hc Λ s).gauge g : Module.End ℂ _)
        (evolution χ u hc Λ s plaq β f W r t hloop τ ψ) =
      evolution χ u hc Λ s plaq β f W r t hloop τ
        (extendL2 (configBasis Bool F V E) ((system χ u hc Λ s).gauge g : Module.End ℂ _) ψ) :=
  GaugeSystem.KogutSusskind.extendL2_gauge_apply_comm (K := couplings χ u hc Λ s plaq β f W r t)
    (isSelfAdjoint_closure_hermitianHamiltonian χ u hc Λ s plaq β f W r t hloop)
    (isGeneratedBy_evolution χ u hc Λ s plaq β f W r t hloop)
    (GaugeSystem.isL2Bounded_gauge (gauge_configBasis χ u hc Λ (coe_charge_matter s))
      fun q ↦ norm_gaugePhase χ Λ (fun _ g n ↦ hc ▸ norm_chargeChar χ u hχ g n) hχ g q) τ ψ

/-- **Removal of the truncations**: the theories with at most `N_n` particles and `N_n`
antiparticles at every vertex and the fluxes of a finite set `K_n`, with the Hamiltonians
`p_n H p_n`, converge to the untruncated theory when finally every flux belongs to `K_n`, and
`N_n → ∞`: the evolutions converge for every state, uniformly for `|τ| ≤ T`, for all energies and
couplings. -/
theorem tendstoUniformlyOn_truncated {ν : Type*} {l : Filter ν} {K : ν → Finset F} {N : ν → ℕ}
    (hK : ∀ a, ∀ᶠ n in l, a ∈ K n) (hN : Tendsto N l atTop) (ψ : ℓ²(Config Bool F V E, ℂ))
    (T : ℝ) :
    TendstoUniformlyOn (fun n τ ↦ truncatedFlow
        (isSelfAdjoint_closure_hermitianHamiltonian χ u hc Λ s plaq β f W r t hloop)
        (K n) (N n) τ ψ)
      (fun τ ↦ evolution χ u hc Λ s plaq β f W r t hloop τ ψ) l (Set.Icc (-T) T) :=
  tendstoUniformlyOn_truncatedFlow _ hK hN ψ T

end ChargedScalar

end LGT

end

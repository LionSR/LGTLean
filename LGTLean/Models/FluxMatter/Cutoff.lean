/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.Fermionic
import LGTLean.Realization.CutoffFlux

/-!
# Abelian lattice gauge theory with a flux cutoff

The abelian gauge theory of `LGT.FluxMatter` on an arbitrary lattice with the links truncated to a
set `K` of fluxes: the link variable is `|l⟩ ↦ |l + u⟩` when `l, l + u ∈ K` and `0` otherwise
(`LGT.AbelianFlux.cutoffLink`). The Kogut–Susskind Hamiltonians with hard-core bosons and with
staggered fermions keep their form and stay gauge invariant.

The error of the truncation for `K` the fluxes of absolute value at most `N` is bounded in
`LGTLean.Models.FluxMatter.FluxCutoff`.

Source: Zohar and Burrello, arXiv:1409.3085v2, lines 569–573 (the truncated link).

**Scope restriction (truncation):** as for `LGT.AbelianFlux.cutoffLink`; recorded in
`docs/paper-gaps/zb14_link_truncation.tex`.

## Main definitions

* `LGT.FluxMatter.cutoffSystem`, `LGT.FluxMatter.cutoffCouplings`.
* `LGT.FluxMatter.cutoffHamiltonian`, `LGT.FluxMatter.cutoffFermionicHamiltonian`.

## Main results

* `LGT.FluxMatter.commute_gauge_cutoffHamiltonian`,
  `LGT.FluxMatter.commute_gauge_cutoffFermionicHamiltonian` — gauge invariance.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* 𝕜ˣ) (u : F) {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  (K : Set F) [DecidablePred (· ∈ K)]
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E) (s : V → ℤ)

/-- The gauge system `LGT.FluxMatter.system` with the links truncated to the fluxes in `K`. -/
def cutoffSystem : GaugeSystem Λ (charRep c) (fun _ : E ↦ Module.End 𝕜 (F →₀ 𝕜))
    (fun _ : V ↦ Module.End 𝕜 (Bool →₀ 𝕜)) (Module.End 𝕜 (StateSpace 𝕜 F V E)) :=
  GaugeSystem.tensor (ML := fun _ ↦ F →₀ 𝕜) (MM := fun _ ↦ Bool →₀ 𝕜) Λ
    (fun _ ↦ cutoffLink χ u K hc) (fun v ↦ HardCoreBoson.matter c (s v))

/-- The Kogut–Susskind couplings `LGT.FluxMatter.couplings` of the truncated system. -/
def cutoffCouplings {P : Type*} (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜) (f : E → F → 𝕜)
    (m : V → 𝕜) (t t' : E → 𝕜) :
    (cutoffSystem χ u hc K Λ s).KogutSusskind P (E ⊕ E) where
  electric e := fluxOperator (f e)
  electric_mem e := fluxOperator_mem_invariants_cutoff χ u K hc (f e)
  mass v := m v • HardCoreBoson.number 𝕜
  mass_mem v := Subalgebra.smul_mem _ (HardCoreBoson.number_mem_invariants c (s v)) _
  plaquette := plaq
  plaquetteCoupling := β
  hop := Sum.elim
    (fun e ↦ ⟨Λ.src e, Λ.dst e, .forward e (.nil (Λ.dst e))⟩)
    (fun e ↦ ⟨Λ.dst e, Λ.src e, .backward e (.nil (Λ.src e))⟩)
  hopCoupling := Sum.elim t t'

variable [Fintype V] [Fintype E] {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)
  (β : P → 𝕜) (f : E → F → 𝕜) (m : V → 𝕜) (t t' : E → 𝕜)

/-- The Hamiltonian of the truncated model with hard-core bosons. -/
def cutoffHamiltonian : Module.End 𝕜 (StateSpace 𝕜 F V E) :=
  (cutoffCouplings χ u hc K Λ s plaq β f m t t').interaction.hamiltonian

/-- **The truncated Hamiltonian is gauge invariant.** -/
theorem commute_gauge_cutoffHamiltonian (g : V → G) :
    Commute ((cutoffSystem χ u hc K Λ s).gauge g : Module.End 𝕜 (StateSpace 𝕜 F V E))
      (cutoffHamiltonian χ u hc K Λ s plaq β f m t t') :=
  (cutoffCouplings χ u hc K Λ s plaq β f m t t').commute_gauge_hamiltonian g

/-- The truncated Hamiltonian as a sum of its terms. -/
theorem cutoffHamiltonian_eq :
    cutoffHamiltonian χ u hc K Λ s plaq β f m t t' =
      ∑ e, (system χ u hc Λ s).linkEmb e (fluxOperator (f e)) +
        (∑ v, (system χ u hc Λ s).matterEmb v (m v • number 𝕜) +
          (∑ p, β p • (cutoffSystem χ u hc K Λ s).wilsonLoop (plaq p).2 +
            (∑ e, t e • (cutoffSystem χ u hc K Λ s).hopping
                (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) +
              ∑ e, t' e • (cutoffSystem χ u hc K Λ s).hopping
                (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))))) := by
  simp only [cutoffHamiltonian, LocalNet.Interaction.hamiltonian,
    GaugeSystem.KogutSusskind.interaction, Fintype.sum_sum_type, GaugeSystem.KogutSusskind.term,
    cutoffCouplings, Sum.elim_inl, Sum.elim_inr]
  rfl

variable [LinearOrder V]

/-- The Hamiltonian of the truncated model with staggered fermions. -/
def cutoffFermionicHamiltonian : Module.End 𝕜 (StateSpace 𝕜 F V E) :=
  (cutoffCouplings χ u hc K Λ s plaq β f m t t').fermionicHamiltonian τ

/-- **The truncated Hamiltonian with staggered fermions is gauge invariant.** -/
theorem commute_gauge_cutoffFermionicHamiltonian (g : V → G) :
    Commute ((cutoffSystem χ u hc K Λ s).gauge g : Module.End 𝕜 (StateSpace 𝕜 F V E))
      (cutoffFermionicHamiltonian χ u hc K Λ s plaq β f m t t') :=
  (cutoffCouplings χ u hc K Λ s plaq β f m t t').commute_gauge_fermionicHamiltonian τ
    (fun v ↦ parity_mem_invariants c (s v)) g

/-- The truncated Hamiltonian with staggered fermions as a sum of its terms. -/
theorem cutoffFermionicHamiltonian_eq :
    cutoffFermionicHamiltonian χ u hc K Λ s plaq β f m t t' =
      ∑ e, (system χ u hc Λ s).linkEmb e (fluxOperator (f e)) +
        (∑ v, (system χ u hc Λ s).matterEmb v (m v • number 𝕜) +
          (∑ p, β p • (cutoffSystem χ u hc K Λ s).wilsonLoop (plaq p).2 +
            (∑ e, t e • (cutoffSystem χ u hc K Λ s).fermionHopping τ
                (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) +
              ∑ e, t' e • (cutoffSystem χ u hc K Λ s).fermionHopping τ
                (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))))) := by
  simp only [cutoffFermionicHamiltonian, GaugeSystem.KogutSusskind.fermionicHamiltonian_eq,
    Fintype.sum_sum_type, cutoffCouplings, Sum.elim_inl, Sum.elim_inr]
  rfl

end FluxMatter

end LGT

end

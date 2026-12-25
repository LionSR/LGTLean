/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.Defs
import LGTLean.Models.Schwinger.ChargeTransport
import LGTLean.Rep.Intertwiner
import Mathlib.Algebra.Module.BigOperators

/-!
# Elimination of the gauge field in the lattice Schwinger model

On an open chain the Gauss law determines the flux on every link from the occupations of the
sites. The states in which every flux has this value are labelled by the occupations alone, and
the Hamiltonian maps them to one another. Restricted to them it is a Hamiltonian of the matter
alone, in which the electric term has become a long-range interaction between the charges.

Precisely, let `W` send the basis state `|occ⟩` of the matter to the product basis state
`|occ⟩ ⊗ |flux(occ)⟩`. Then `H ∘ W = W ∘ H_eff`, where `H` is the Hamiltonian of the lattice
Schwinger model and

`H_eff = Σ_n f(Σ_{k ≤ n} Q_k) + Σ_n m_n N_n + x Σ_n (a†_n a_{n+1} + a†_{n+1} a_n)`,

with `f` the electric energy as a function of the flux; for integer flux and `f(l) = κ l²` the
electric term is the long-range interaction `Σ_n κ (Σ_{k ≤ n} Q_k)²`. The statement holds for
fluxes in any additive group, so it covers the `ℤ_M` theories as well.

Source: Bañuls, Cichy, Cirac and Jansen, arXiv:1305.3765v2, `eq:H`, lines 279–285, where the
statement is asserted by citation; the hopping term there is `σ⁺_n σ⁻_{n+1} + σ⁻_n σ⁺_{n+1}`
and the electric term `Σ_n [ℓ + ½ Σ_{k ≤ n} ((-1)^k + σᶻ_k)]²`. The boundary field `ℓ` is part of
the background charge of the first site here.

## Main definitions

* `LGT.Schwinger.embed` — the map `W` from matter configurations to states of the gauge theory.
* `LGT.Schwinger.effectiveHamiltonian` — the Hamiltonian `H_eff` of the matter alone.

## Main results

* `LGT.Schwinger.hamiltonian_comp_embed` — **elimination of the gauge field**:
  `H ∘ W = W ∘ H_eff`, by the elimination for arbitrary matter of
  `LGTLean.Models.Schwinger.ChargeTransport`.
* `LGT.Schwinger.integerHamiltonian_comp_embed` — the same for the untruncated `U(1)` theory with
  electric energy `κ l²`.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace Schwinger

open AbelianFlux HardCoreBoson FluxMatter
open SpeciesMatter (Transports Lifts intertwine_add intertwine_sum)

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {Λ : Type*} [AddCommGroup Λ]
  (χ : Multiplicative Λ →* G →* 𝕜ˣ) (u : Λ) {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {L : ℕ} (bg : Fin (L + 1) → ℤ)

/-- The flux in `Λ` determined by the Gauss law: the integer flux in units of `u`. -/
def fluxIn (occ : Fin (L + 1) → Bool) (e : Fin L) : Λ :=
  flux bg occ e • u

/-! ### The effective Hamiltonian and the embedding -/

/-- The map `W` from the matter alone to the gauge theory: the configuration `occ` goes to the
product basis state with occupations `occ` and the flux that the Gauss law determines. -/
def embed (𝕜 : Type*) [CommRing 𝕜] (u : Λ) (bg : Fin (L + 1) → ℤ) :
    ((Fin (L + 1) → Bool) →₀ 𝕜) →ₗ[𝕜] StateSpace 𝕜 Λ L :=
  gaussEmbed (tensorBasis 𝕜) (charge bg) u

@[simp]
theorem embed_single (occ : Fin (L + 1) → Bool) (a : 𝕜) :
    embed 𝕜 u bg (Finsupp.single occ a) = a • tensorBasis 𝕜 occ (fluxIn u bg occ) :=
  gaussEmbed_single _ _ _ occ a

/-- **The map `W` is injective**: distinct configurations of the matter go to linearly
independent states of the gauge theory. -/
theorem embed_injective : Function.Injective (embed 𝕜 u bg) :=
  gaussEmbed_injective _ _ _ linearIndependent_tensorBasis

/-- The hop on the matter alone from the site `y` to the site `x`: `a†_x a_y`. -/
def hopEff (𝕜 : Type*) [CommRing 𝕜] (x y : Fin (L + 1)) :
    Module.End 𝕜 ((Fin (L + 1) → Bool) →₀ 𝕜) :=
  shiftEnd 𝕜 (hopCfg x y) * diagEnd (hopAmp 𝕜 x y)

theorem hopEff_single (x y : Fin (L + 1)) (occ : Fin (L + 1) → Bool) :
    hopEff 𝕜 x y (Finsupp.single occ 1) =
      Finsupp.single (hopCfg x y occ) (hopAmp 𝕜 x y occ) := by
  rw [hopEff, mul_apply_eq_comp, diagEnd_single, shiftEnd_single, mul_one]

/-- The hop from `y` to `x` moves a unit of charge from `y` to `x`. -/
theorem transports_hopEff {x y : Fin (L + 1)} (hxy : x ≠ y) :
    Transports (charge bg) (Pi.single x 1 - Pi.single y 1) (hopEff 𝕜 x y) := by
  classical
  intro occ occ' h
  rw [hopEff_single, Finsupp.single_apply] at h
  obtain ⟨rfl, ha⟩ := ite_ne_right_iff.mp h
  rcases h1 : occ y with _ | _
  · simp [hopAmp, h1] at ha
  · rcases h0 : occ x with _ | _
    · exact (charge_hop bg occ hxy h1 h0).trans (add_sub_assoc _ _ _)
    · simp [hopAmp, h0] at ha

/-- **The effective Hamiltonian of the matter alone**: the electric energy of the flux that the
Gauss law determines, a long-range interaction between the charges; the mass term; and the
hopping term without link variables. Source: arXiv:1305.3765v2, `eq:H`, lines 279–285. -/
def effectiveHamiltonian (x : 𝕜) (f : Λ → 𝕜) (m : Fin (L + 1) → 𝕜) :
    Module.End 𝕜 ((Fin (L + 1) → Bool) →₀ 𝕜) :=
  diagEnd (fun occ ↦ ∑ e, f (fluxIn u bg occ e)) +
    (diagEnd (fun occ ↦ ∑ v, m v * if occ v then 1 else 0) +
      (∑ e : Fin L, x • hopEff 𝕜 ((chain L).src e) ((chain L).dst e) +
        ∑ e : Fin L, x • hopEff 𝕜 ((chain L).dst e) ((chain L).src e)))

/-- **Elimination of the gauge field on an open chain.** The Hamiltonian of the lattice Schwinger
model maps the states in which the flux is the one determined by the Gauss law to one another,
and acts on them as the effective Hamiltonian of the matter alone: `H ∘ W = W ∘ H_eff`. The
fluxes form an arbitrary additive group; for integer flux the links are untruncated.
Source: arXiv:1305.3765v2, `eq:Hspin` and `eq:H`, lines 272–285. -/
theorem hamiltonian_comp_embed (x : 𝕜) (f : Λ → 𝕜) (m : Fin (L + 1) → 𝕜) :
    hamiltonian χ u hc bg x f m ∘ₗ embed 𝕜 u bg =
      embed 𝕜 u bg ∘ₗ effectiveHamiltonian u bg x f m := by
  have hE : ∀ e, (system χ u hc bg).linkEmb e (fluxOperator f) ∘ₗ embed 𝕜 u bg =
      embed 𝕜 u bg ∘ₗ diagEnd fun occ ↦ f (fluxIn u bg occ e) := fun e ↦
    comp_gaussEmbed_flux (f := fun l ↦ f (l e)) fun occ l ↦
      fluxOperator_tensorBasis χ u hc (chain L) bg e f occ l
  have hM : ∀ v, (system χ u hc bg).matterEmb v (m v • number 𝕜) ∘ₗ embed 𝕜 u bg =
      embed 𝕜 u bg ∘ₗ diagEnd fun occ ↦ m v * if occ v then 1 else 0 := fun v ↦
    Finsupp.lhom_ext fun occ a ↦ by
      simp only [LinearMap.comp_apply, embed_single, map_smul, LinearMap.smul_apply,
        number_tensorBasis, diagEnd_single, smul_smul]
      congr 1
      ring
  have hF : ∀ e : Fin L, (system χ u hc bg).hopping
        (.forward e (.nil ((chain L).dst e)) : (chain L).Path ((chain L).src e) _) ∘ₗ
        embed 𝕜 u bg = embed 𝕜 u bg ∘ₗ hopEff 𝕜 ((chain L).src e) ((chain L).dst e) := fun e ↦
    comp_gaussEmbed_forward (fun occ l ↦ by
      rw [hopEff_single, Finsupp.linearCombination_single]
      exact hopping_forward_tensorBasis χ u hc (chain L) bg e (chain_src_ne_dst e) occ l)
      (transports_hopEff bg (chain_src_ne_dst e))
  have hB : ∀ e : Fin L, (system χ u hc bg).hopping
        (.backward e (.nil ((chain L).src e)) : (chain L).Path ((chain L).dst e) _) ∘ₗ
        embed 𝕜 u bg = embed 𝕜 u bg ∘ₗ hopEff 𝕜 ((chain L).dst e) ((chain L).src e) := fun e ↦
    comp_gaussEmbed_backward (fun occ l ↦ by
      rw [hopEff_single, Finsupp.linearCombination_single]
      exact hopping_backward_tensorBasis χ u hc (chain L) bg e (chain_src_ne_dst e) occ l)
      (transports_hopEff bg (chain_src_ne_dst e).symm)
  rw [hamiltonian, FluxMatter.hamiltonian_eq, effectiveHamiltonian, diagEnd_sum, diagEnd_sum]
  refine LinearMap.ext fun ψ ↦ ?_
  have hE' := fun e ↦ LinearMap.congr_fun (hE e) ψ
  have hM' := fun v ↦ LinearMap.congr_fun (hM v) ψ
  have hF' := fun e ↦ LinearMap.congr_fun (hF e) ψ
  have hB' := fun e ↦ LinearMap.congr_fun (hB e) ψ
  simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply] at hE' hM' hF' hB'
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_add, map_sum, map_smul, hE', hM', hF', hB', Finset.univ_eq_empty, Finset.sum_empty,
    zero_add]

/-- **The spectrum of the effective Hamiltonian is that of the gauge theory on its Gauss-law
states**: the eigenspace of the effective Hamiltonian for `μ` is the preimage under `W` of the
eigenspace of the Hamiltonian of the gauge theory. -/
theorem eigenspace_effectiveHamiltonian (x : 𝕜) (f : Λ → 𝕜) (m : Fin (L + 1) → 𝕜) (μ : 𝕜) :
    Module.End.eigenspace (effectiveHamiltonian u bg x f m) μ =
      (Module.End.eigenspace (hamiltonian χ u hc bg x f m) μ).comap (embed 𝕜 u bg) :=
  LinearMap.eigenspace_eq_comap_of_comp_eq (hamiltonian_comp_embed χ u hc bg x f m)
    (embed_injective u bg) μ

/-- Every eigenvalue of the effective Hamiltonian is an eigenvalue of the Hamiltonian of the
gauge theory. -/
theorem hasEigenvalue_hamiltonian_of_effective (x : 𝕜) (f : Λ → 𝕜) (m : Fin (L + 1) → 𝕜)
    {μ : 𝕜} (hμ : Module.End.HasEigenvalue (effectiveHamiltonian u bg x f m) μ) :
    Module.End.HasEigenvalue (hamiltonian χ u hc bg x f m) μ :=
  LinearMap.hasEigenvalue_of_comp_eq (hamiltonian_comp_embed χ u hc bg x f m)
    (embed_injective u bg) hμ

/-- **Elimination of the gauge field in the lattice Schwinger model with integer flux**: for the
untruncated `U(1)` theory with electric energy `κ l²`, the effective Hamiltonian of the matter
has the electric term `Σ_n κ (Σ_{k ≤ n} Q_k)²`.
Source: arXiv:1305.3765v2, `eq:H`, lines 279–285. -/
theorem integerHamiltonian_comp_embed (c : G →* 𝕜ˣ) (x κ : 𝕜) (m : Fin (L + 1) → 𝕜) :
    integerHamiltonian c bg x κ m ∘ₗ embed 𝕜 (1 : ℤ) bg =
      embed 𝕜 (1 : ℤ) bg ∘ₗ effectiveHamiltonian (1 : ℤ) bg x (fun l ↦ κ * (l : 𝕜) ^ 2) m :=
  hamiltonian_comp_embed _ _ _ bg x _ m

end Schwinger

end LGT

end

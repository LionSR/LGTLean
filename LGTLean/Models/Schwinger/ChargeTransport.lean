/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.ChargeTransport
import LGTLean.Models.Schwinger.Flux
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Elimination of the gauge field on an open chain for arbitrary matter

On an open chain the configuration `s` of the matter determines the fluxes, by the charges
`Q s` of the sites and the Gauss law. The map `W` sends `s` to the state with that configuration
and these fluxes. This file proves that an operator of the gauge theory satisfies `K ∘ W = W ∘ T`,
with `T` an operator of the matter alone, as soon as the change of the fluxes by `K` is the one
that the Gauss law requires for the charge moved by `T`. The matter is an arbitrary set of
configurations with integer charges, the fluxes lie in any additive group, and no property of
the coefficients is used. The hard-core bosons of `LGT.Schwinger.hamiltonian_comp_embed` and the
fermions with any number of flavours of `LGT.Schwinger.speciesHamiltonian_comp_speciesEmbed` are
instances.

Source: Bañuls, Cichy, Cirac and Jansen, arXiv:1305.3765v2, lines 277–285 (one flavour);
Bañuls, Cichy, Cirac, Jansen and Kühn, arXiv:1611.00705, the elimination leading to
`spin_hamiltonian_raw` (several flavours).

## Main definitions

* `LGT.Schwinger.gaussEmbed` — the map `W`.

## Main results

* `LGT.Schwinger.comp_gaussEmbed_of_neutral`, `LGT.Schwinger.comp_gaussEmbed_forward`,
  `LGT.Schwinger.comp_gaussEmbed_backward` — **`K ∘ W = W ∘ T`** for neutral operators and for
  the two directions of hopping.
-/

noncomputable section

namespace LGT

namespace Schwinger

open SpeciesMatter (Transports Lifts)

variable {𝕜 : Type*} [CommRing 𝕜] {Λ : Type*} {L : ℕ} {S H : Type*} [AddCommGroup H] [Module 𝕜 H]
  (b : S → (Fin L → Λ) → H)

/-! ### The states determined by the Gauss law -/

variable [AddCommGroup Λ] (Q : S → Fin (L + 1) → ℤ) (u : Λ)

/-- **The map `W` from the matter alone to the gauge theory**: the configuration `s` goes to the
state `b s l` with the fluxes `l` that the Gauss law determines from the charges of `s`, in units
of `u`. -/
def gaussEmbed : (S →₀ 𝕜) →ₗ[𝕜] H :=
  Finsupp.linearCombination 𝕜 fun s ↦ b s fun e ↦ gaussFlux (Q s) e • u

theorem gaussEmbed_single (s : S) (a : 𝕜) :
    gaussEmbed b Q u (Finsupp.single s a) = a • b s fun e ↦ gaussFlux (Q s) e • u := by
  rw [gaussEmbed, Finsupp.linearCombination_single]

/-- `W` is injective when the states `b s l` are linearly independent. -/
theorem gaussEmbed_injective (hb : LinearIndependent 𝕜 fun p : S × (Fin L → Λ) ↦ b p.1 p.2) :
    Function.Injective (gaussEmbed (𝕜 := 𝕜) b Q u) :=
  hb.comp (fun s ↦ (s, fun e ↦ gaussFlux (Q s) e • u)) fun _ _ h ↦ congrArg Prod.fst h

variable {b Q u} {σ : (Fin L → Λ) → Fin L → Λ} {K : Module.End 𝕜 H} {T : Module.End 𝕜 (S →₀ 𝕜)}

/-- **`K ∘ W = W ∘ T`** when the change of the fluxes by `K` is the change of the fluxes of the
Gauss law between the configurations connected by `T`. -/
theorem comp_gaussEmbed (hK : Lifts b σ K T)
    (hσ : ∀ s s', T (Finsupp.single s 1) s' ≠ 0 →
      (σ fun e ↦ gaussFlux (Q s) e • u) = fun e ↦ gaussFlux (Q s') e • u) :
    K ∘ₗ gaussEmbed b Q u = gaussEmbed b Q u ∘ₗ T := by
  refine Finsupp.lhom_ext fun s a ↦ ?_
  have ha : (Finsupp.single s a : S →₀ 𝕜) = a • Finsupp.single s 1 := by simp
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ha, map_smul, map_smul, map_smul, map_smul]
  congr 1
  rw [gaussEmbed_single, one_smul, hK, gaussEmbed, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply]
  exact Finsupp.sum_congr fun s' hs' ↦ by rw [hσ s s' (Finsupp.mem_support_iff.mp hs')]

/-- An operator that changes neither the charges nor the fluxes. -/
theorem comp_gaussEmbed_of_neutral (hK : Lifts b id K T) (hT : Transports Q 0 T) :
    K ∘ₗ gaussEmbed b Q u = gaussEmbed b Q u ∘ₗ T :=
  comp_gaussEmbed hK fun s s' h ↦ by rw [hT s s' h, add_zero]; rfl

/-- A function of the fluxes acts on the states of the Gauss law as the function of the fluxes
that the charges determine, a long-range interaction of the charges. -/
theorem comp_gaussEmbed_flux {f : (Fin L → Λ) → 𝕜} (hK : ∀ s l, K (b s l) = f l • b s l) :
    K ∘ₗ gaussEmbed b Q u =
      gaussEmbed b Q u ∘ₗ diagEnd fun s ↦ f fun e ↦ gaussFlux (Q s) e • u := by
  refine Finsupp.lhom_ext fun s a ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, diagEnd_single, gaussEmbed_single,
    gaussEmbed_single, map_smul, hK, smul_smul, mul_comm]

/-- **A hop along the link `e` from its target to its source**, which raises the flux on `e`. -/
theorem comp_gaussEmbed_forward {e : Fin L}
    (hK : Lifts b (fun l ↦ Function.update l e (l e + u)) K T)
    (hT : Transports Q (Pi.single (Fin.castSucc e) 1 - Pi.single (Fin.succ e) 1) T) :
    K ∘ₗ gaussEmbed b Q u = gaussEmbed b Q u ∘ₗ T :=
  comp_gaussEmbed hK fun s s' h ↦ by
    rw [hT s s' h, ← add_sub_assoc, gaussFlux_hopForward]
    funext e'
    by_cases he : e' = e
    · subst he
      simp [add_smul]
    · simp [he]

/-- **A hop against the link `e` from its source to its target**, which lowers the flux on
`e`. -/
theorem comp_gaussEmbed_backward {e : Fin L}
    (hK : Lifts b (fun l ↦ Function.update l e (l e - u)) K T)
    (hT : Transports Q (Pi.single (Fin.succ e) 1 - Pi.single (Fin.castSucc e) 1) T) :
    K ∘ₗ gaussEmbed b Q u = gaussEmbed b Q u ∘ₗ T :=
  comp_gaussEmbed hK fun s s' h ↦ by
    rw [hT s s' h, ← add_sub_assoc, gaussFlux_hopBackward]
    funext e'
    by_cases he : e' = e
    · subst he
      simp [sub_smul]
    · simp [he]

end Schwinger

end LGT

end

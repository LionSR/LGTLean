/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SUNStringBreaking
import LGTLean.Reduction.StripStringOscillation

/-!
# The string of the `SU(N)` lattice gauge theory in one dimension breaks and forms again

The setting is that of `LGTLean/Examples/SUNStringBreaking.lean`: staggered fermions in the defining
representation of `SU(N)`, `N ≥ 2`, on an open chain between two static charges, `k = 2 m + 1 ≥ 3`
links with the electric energy `a E²`, no cutoff of the electric field, `C_F = (N² - 1) / (2 N)`.

* `LGT.FermionChain.exists_string_rabi`: **the formula of Rabi for all times.** For
  `|2 M - k a C_F| ≤ a C_F / 4` the probabilities of the string and of the broken string are those
  of two levels with a frequency `Ω` and a detuning `δ`, up to an error of the second order in the
  hopping that does not depend on the time.
* `LGT.FermionChain.exists_string_oscillation`: **at the resonance the string breaks and forms
  again**, with the probabilities `sin² (Ω τ)` and `cos² (Ω τ)`, and `Ω` is bounded from both sides
  by powers `k` of the hopping.

**What is not covered**: all that is not covered in `LGTLean/Examples/SUNStringBreaking.lean`, among
it the other order of the staggered masses for `N ≥ 3`. The two bounds of `Ω` have the same power
of the hopping, but they do not meet: the lower one has the mass `M`, of the order `k a C_F`, where
the upper one has the energy `a C_F` of one link, so that their ratio grows with the length like
`(C k)^k`, with `C` depending on `N` and `θ / θ₀`. The mass of the resonance is not computed.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct ComplexConjugate ComplexOrder

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace FermionChain

open RepFunctions YangMills StripString

variable {N m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {t : ι → lieAlgebra (specialUnitaryHom (Fin N))} {a M : ℝ} {ε : Fin (2 * m + 3) → ℂ}

/-- **The formula of Rabi for the string of the `SU(N)` lattice gauge theory.** Let `N ≥ 2`,
`k = 2 m + 1 ≥ 3`, `0 < |ε_e| ≤ θ` on the inner links, `N θ ≤ a C_F / 20` and
`|2 M - k a C_F| ≤ a C_F / 4`. There are a frequency `Ω ≥ 0` and a detuning `δ` with
`|δ - (2 M - k a C_F)| ≤ 108 N² θ² / (a C_F)` such that for every solution of the Schrödinger
equation in the gauge-invariant states of the sector that starts in the string, and at every time
`τ`, the probability of the broken string is

`Ω² / (Ω² + δ² / 4) · sin² (√(Ω² + δ² / 4) τ)`

up to `288 N² θ² / (a C_F)²`, and that of the string is one minus this up to
`576 N² θ² / (a C_F)²`. -/
theorem exists_string_rabi [NeZero N] (ht : IsColourBasis t) (hN : 2 ≤ N) (hm : 1 ≤ m)
    (ha : 0 < a) {θ : ℝ}
    (hε : ∀ e : Fin (2 * m + 3), 1 ≤ (e : ℕ) → (e : ℕ) ≤ 2 * m + 1 → 0 < ‖ε e‖ ∧ ‖ε e‖ ≤ θ)
    (hε0 : ∀ e : Fin (2 * m + 3), ¬(1 ≤ (e : ℕ) ∧ (e : ℕ) ≤ 2 * m + 1) → ε e = 0)
    (hθ : N * θ ≤ a * fundamentalCasimir (Fin N) / 20)
    (hM : |2 * M - (2 * m + 1 : ℕ) * (a * fundamentalCasimir (Fin N))| ≤
      a * fundamentalCasimir (Fin N) / 4)
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] :
    ∃ Ω δ : ℝ, 0 ≤ Ω ∧ |δ - (2 * M - (2 * m + 1 : ℕ) * (a * fundamentalCasimir (Fin N)))| ≤
        108 * (N * θ) ^ 2 / (a * fundamentalCasimir (Fin N)) ∧
      ∀ Ψ, IsSchroedingerCurve (stringHamiltonian ht a M ε) Ψ → IsString μ (Ψ 0) →
        (∀ s, Ψ s ∈ stringSector N m) → ∀ τ : ℝ,
          (∀ Φ, IsBrokenString ht μ Φ →
            |‖latticeInner (fun _ ↦ FermionFock.basis (Fin N)) μ Φ (Ψ τ)‖ ^ 2 -
              Ω ^ 2 / (Ω ^ 2 + δ ^ 2 / 4) * Real.sin (√(Ω ^ 2 + δ ^ 2 / 4) * τ) ^ 2| ≤
                288 * (N * θ / (a * fundamentalCasimir (Fin N))) ^ 2) ∧
          ∀ Φ, IsString μ Φ →
            |‖latticeInner (fun _ ↦ FermionFock.basis (Fin N)) μ Φ (Ψ τ)‖ ^ 2 -
              (1 - Ω ^ 2 / (Ω ^ 2 + δ ^ 2 / 4) * Real.sin (√(Ω ^ 2 + δ ^ 2 / 4) * τ) ^ 2)| ≤
                576 * (N * θ / (a * fundamentalCasimir (Fin N))) ^ 2 := by
  obtain ⟨φ, hφ⟩ := exists_isMatterBasis (N := N) (m := m) ht
  have hw : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → 0 < ‖amplitude ε v‖ ∧ ‖amplitude ε v‖ ≤ θ :=
    fun v h1 h2 ↦ by
      rw [amplitude, dite_eq_left (by omega : v < 2 * m + 3)]
      exact hε ⟨v, by omega⟩ h1 h2
  have hB : HopBound N m := hopBound_of_card isAdjoint_jw isFermion_jw (Fintype.card_fin N) hφ.basis
  rw [← boxEnergy_eq] at hθ hM ⊢
  obtain ⟨Ω, δ, h1, h2, h3⟩ := StripString.exists_rabi hN hm hB ha.le rfl
    (mul_pos ha (boxEnergy_pos hN)) (fun v h1 h2 ↦ (hw v h1 h2).1)
    (fun v h1 h2 ↦ (hw v h1 h2).2) hθ hM
  refine ⟨Ω, δ, h1, h2, fun Ψ hΨ hΨ0 hs τ ↦ ?_⟩
  obtain ⟨z, hz, h5⟩ := hφ.string_eq ε hΨ0
  refine ⟨fun Φ hΦ ↦ ?_, fun Φ hΦ ↦ ?_⟩
  · obtain ⟨z', hz', rfl⟩ := hφ.brokenString_eq ht hN ε hΦ
    rw [hφ.norm_latticeInner_eq ht hε0 μ hΨ hs hz hz' h5]
    exact (h3 τ).1
  · obtain ⟨z', hz', rfl⟩ := hφ.string_eq ε hΦ
    rw [hφ.norm_latticeInner_eq ht hε0 μ hΨ hs hz hz' h5]
    exact (h3 τ).2

/-- **At the resonance the string of the `SU(N)` lattice gauge theory breaks and forms again**, for
`N ≥ 2`. Let `k = 2 m + 1 ≥ 3`, `0 < θ₀ ≤ |ε_e| ≤ θ` on the inner links, and `N θ ≤ a C_F / 20`.
There are a mass `M` with `|2 M - k a C_F| ≤ 40 N² θ² / (a C_F)` and a frequency `Ω` with

`θ₁ (θ₁ / (5 M))^{k - 1} / (2 k) ≤ Ω ≤ 2 a C_F (6 N θ / (a C_F - 12 N θ))^k`, `θ₁ = θ₀ / √N`,

such that for every solution of the Schrödinger equation in the gauge-invariant states of the sector
that starts in the string, and at every time `τ`, the probability of the broken string is
`sin² (Ω τ)` up to `288 N² θ² / (a C_F)²`, and that of the string is `cos² (Ω τ)` up to
`576 N² θ² / (a C_F)²`. The errors do not depend on the time and on the length. -/
theorem exists_string_oscillation [NeZero N] (ht : IsColourBasis t) (hN : 2 ≤ N) (hm : 1 ≤ m)
    (ha : 0 < a) {θ₀ θ : ℝ} (hθ₀ : 0 < θ₀)
    (hε : ∀ e : Fin (2 * m + 3), 1 ≤ (e : ℕ) → (e : ℕ) ≤ 2 * m + 1 → θ₀ ≤ ‖ε e‖ ∧ ‖ε e‖ ≤ θ)
    (hε0 : ∀ e : Fin (2 * m + 3), ¬(1 ≤ (e : ℕ) ∧ (e : ℕ) ≤ 2 * m + 1) → ε e = 0)
    (hθ : N * θ ≤ a * fundamentalCasimir (Fin N) / 20)
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] :
    ∃ M Ω : ℝ, |2 * M - (2 * m + 1 : ℕ) * (a * fundamentalCasimir (Fin N))| ≤
        40 * (N * θ) ^ 2 / (a * fundamentalCasimir (Fin N)) ∧
      θ₀ / √N * (θ₀ / √N / (5 * M)) ^ (2 * m) / (2 * (2 * m + 1 : ℕ)) ≤ Ω ∧
      Ω ≤ 2 * (a * fundamentalCasimir (Fin N)) *
        (6 * (N * θ) / (a * fundamentalCasimir (Fin N) - 12 * (N * θ))) ^ (2 * m + 1) ∧
      ∀ Ψ, IsSchroedingerCurve (stringHamiltonian ht a M ε) Ψ → IsString μ (Ψ 0) →
        (∀ s, Ψ s ∈ stringSector N m) → ∀ τ : ℝ,
          (∀ Φ, IsBrokenString ht μ Φ →
            |‖latticeInner (fun _ ↦ FermionFock.basis (Fin N)) μ Φ (Ψ τ)‖ ^ 2 -
              Real.sin (Ω * τ) ^ 2| ≤ 288 * (N * θ / (a * fundamentalCasimir (Fin N))) ^ 2) ∧
          ∀ Φ, IsString μ Φ →
            |‖latticeInner (fun _ ↦ FermionFock.basis (Fin N)) μ Φ (Ψ τ)‖ ^ 2 -
              Real.cos (Ω * τ) ^ 2| ≤ 576 * (N * θ / (a * fundamentalCasimir (Fin N))) ^ 2 := by
  obtain ⟨φ, hφ⟩ := exists_isMatterBasis (N := N) (m := m) ht
  have hw : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → θ₀ ≤ ‖amplitude ε v‖ ∧ ‖amplitude ε v‖ ≤ θ :=
    fun v h1 h2 ↦ by
      rw [amplitude, dite_eq_left (by omega : v < 2 * m + 3)]
      exact hε ⟨v, by omega⟩ h1 h2
  have hB : HopBound N m := hopBound_of_card isAdjoint_jw isFermion_jw (Fintype.card_fin N) hφ.basis
  rw [← boxEnergy_eq] at hθ ⊢
  obtain ⟨M, Ω, h1, h2, h2', h3⟩ := StripString.exists_oscillation hN hm hB ha.le rfl
    (mul_pos ha (boxEnergy_pos hN)) hθ₀ (fun v h1 h2 ↦ (hw v h1 h2).1)
    (fun v h1 h2 ↦ (hw v h1 h2).2) hθ
  refine ⟨M, Ω, h1, h2, h2', fun Ψ hΨ hΨ0 hs τ ↦ ?_⟩
  obtain ⟨z, hz, h5⟩ := hφ.string_eq ε hΨ0
  refine ⟨fun Φ hΦ ↦ ?_, fun Φ hΦ ↦ ?_⟩
  · obtain ⟨z', hz', rfl⟩ := hφ.brokenString_eq ht hN ε hΦ
    rw [hφ.norm_latticeInner_eq ht hε0 μ hΨ hs hz hz' h5]
    exact (h3 τ).1
  · obtain ⟨z', hz', rfl⟩ := hφ.string_eq ε hΦ
    rw [hφ.norm_latticeInner_eq ht hε0 μ hΨ hs hz hz' h5]
    exact (h3 τ).2

end FermionChain

end LGT

end

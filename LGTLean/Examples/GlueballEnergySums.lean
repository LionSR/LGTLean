/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballMass
import LGTLean.Models.YangMills.SpectrumAddition

/-!
# The energies of several glueballs on the infinite lattice

Let `H` be the Hamiltonian of the pure `SU(2)` gauge theory on `ℤ^D`, `D ≥ 2`, at strong coupling,
on the gauge-invariant sector of the Hilbert space of the vacuum, and `m` its mass gap. Then the
spectrum of `H` contains `0, m, 2 m, 3 m, …` (`LGT.YangMills.exists_glueball_energy_multiples`).

For every compact gauge group and all points of the spectrum the statement is
`LGT.YangMills.IsLinkBasis.sum_mem_spectrumSet_gaugeInvariantFlow`.

**Limits.** Strong coupling and a fixed lattice spacing. The existence of scattering states of
several glueballs is not stated, and bound states with other energies are not excluded.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

/-- **The multiples of the mass gap are in the spectrum.** With the constants and for the couplings
of `LGT.YangMills.exists_mass_gap_second_order`, let `H` be the Hamiltonian of the pure `SU(2)`
gauge theory on `ℤ^D`, `D ≥ 2`, in the gauge-invariant sector. There is a number `m > 0` such that

* every point of the spectrum of `H` is `0` or a real number of at least `m`;
* **`n m` is a point of the spectrum for every `n = 0, 1, 2, …`**;
* `|m - (3 a + (7 / 15 - (16 D - 24) / 21) (2 Re β)² / a)| ≤ K θ³ / a²`. -/
theorem exists_glueball_energy_multiples [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 2) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 2))} (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 2))),
      IsIrrepBasis R b ∧ ∃ x₀ K : ℝ, 0 < x₀ ∧ 0 < K ∧
      ∀ {β : ℂ} {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → ‖β‖ ≤ θ →
        ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) D (fundamentalCasimir (Fin 2)) a β
            (1 / 2)) (m : ℝ), 0 < m ∧
          (∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator,
            z = 0 ∨ z.im = 0 ∧ m ≤ z.re) ∧
          (∀ n : ℕ, ((n * m : ℝ) : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator) ∧
          |m - (3 * a + massCoefficient D * ((2 * β.re) ^ 2 / a))| ≤ K * (θ ^ 3 / a ^ 2) := by
  have : NeZero D := ⟨by omega⟩
  have h := exists_mass_gap_second_order μ R hT hD
  obtain ⟨b, C, o, hb, hR, x₀, K, hx₀, hK, H⟩ := h
  refine ⟨b, C, o, hb, hR, x₀, K, hx₀, hK, fun {β a θ} ha hθ hθx hβ ↦ ?_⟩
  have h0 := H ha hθ hθx hβ
  obtain ⟨hs, m, hm, h1, h2, h3⟩ := h0
  refine ⟨hs, m, hm, h2, fun n ↦ ?_, h3⟩
  have h4 := hb.sum_mem_spectrumSet_gaugeInvariantFlow hs hT (Finset.range n) (E := fun _ ↦ m)
    fun _ _ ↦ h1
  rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4

end YangMills

end LGT

end

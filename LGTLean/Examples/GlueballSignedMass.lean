/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballInfiniteThree
import LGTLean.Models.YangMills.ThresholdThree
import LGTLean.Net.RealSpectrumLimit

/-!
# The mass gap of `SU(3)` lattice gauge theory through second order, for both signs of the coupling

Let `H = a ∑_e E_e² + β ∑_p (tr U_p + h.c.)` be the Hamiltonian of pure `SU(3)` gauge theory on
`ℤ^D`, `D ≥ 2`, with `β` real, in the gauge-invariant sector of the Hilbert space of the vacuum.
For `|β| ≤ θ ≤ x₀ a` the spectrum consists of `0` and of energies at least `m`, the mass gap,
which belongs to the spectrum, and

    m = (16 / 3) a - |β| + c β² / a + O(θ³ / a²).

Here `c = massCoefficientThree D` for `β ≤ 0`, where the lightest state is even under charge
conjugation, and `c = oddCoefficient D` for `β > 0`, where it is odd. No statement is made on the
momentum at which the minimum is attained. The lattice spacing is fixed.

The proof uses `IsGlueballSpectrumThree` (in `LGTLean/Examples/GlueballInfiniteThree.lean`): all
spectral values below `a (16 / 3 + g / 2)` other than `0` are eigenvalues of matrices `M(k)`, and
these are matched with the eigenvalues of the explicit second-order matrix `blochThree a β k`.

## Main results

* `LGT.YangMills.exists_mass_gap_three_second_order`: the theorem above.
* `LGT.YangMills.IsGlueballSpectrumThree.gap`: the gap from the description of the spectrum.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

local notation "G₃" => specialUnitaryGroup (Fin 3) ℂ
local notation "D₃" => specialUnitaryHom (Fin 3)

variable {L D : ℕ} {p q r w : PlaquetteIndex L D} {s t : Bool}

open FluxTail PatternGap ProductVacuum
open scoped TensorProduct

namespace IsGlueballSpectrumThree

variable {a β g δ : ℝ} {σ : Set ℂ}
  {M : (Fin D → ℂ) → Matrix (Plane D × Bool) (Plane D × Bool) ℂ}

/-- Every eigenvalue `r` of the second-order matrix at momentum `0` has an eigenvalue `e` of `M(0)`
with `|e - r| ≤ δ`; it lies in the spectrum `σ` and in `[a, a (16 / 3 + g / 4)]`. -/
theorem at_rest (h : IsGlueballSpectrumThree a β g δ σ M) {r : ℝ}
    (hr : (r : ℂ) ∈ spectrum ℂ (blochThree a β (0 : Fin D → ℂ))) :
    ∃ e : ℝ, (e : ℂ) ∈ spectrum ℂ (M 0) ∧ (e : ℂ) ∈ σ ∧ a ≤ e ∧
      e ≤ a * (16 / 3 + g / 4) ∧ |e - r| ≤ δ := by
  have h0 : (fun μ ↦ ((0 : Fin D → ℝ) μ : ℂ)) = 0 := by ext; simp
  have h1 := h.matched 0
  have h2 := h.band 0
  rw [h0] at h1 h2
  obtain ⟨e, he, he'⟩ := h1.exact_near hr
  obtain ⟨heσ, -, h3, h4⟩ := h2 _ he
  exact ⟨e, he, heσ, h3, h4, he'⟩

/-- Let `A` be self-adjoint, with a spectrum described by `IsGlueballSpectrumThree a β g δ`, and let
`D ≥ 2` and `|β| D ≤ a`. Then there is an `m ≥ a` in the spectrum of `A` such that every other
spectral value is `0` or real and at least `m`. This `m` is an eigenvalue of `M(k)` for some real
`k`, and `|m - signedMassThree D a β| ≤ δ`. -/
theorem gap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →ₗ.[ℂ] H} (h : IsGlueballSpectrumThree a β g δ (spectrumSet A) M)
    (hA : IsSelfAdjoint A) (hD : 2 ≤ D) (ha : 0 < a) (hg : 0 < g) (hβ : |β| * D ≤ a) :
    ∃ m : ℝ, a ≤ m ∧ (m : ℂ) ∈ spectrumSet A ∧
      (∀ z ∈ spectrumSet A, z = 0 ∨ z.im = 0 ∧ m ≤ z.re) ∧
      (∃ k : Fin D → ℝ, (m : ℂ) ∈ spectrum ℂ (M fun μ ↦ k μ)) ∧
      |m - signedMassThree D a β| ≤ δ := by
  have hD' : 1 ≤ D := by omega
  rw [signedMassThree_eq_min hD' ha hβ]
  obtain ⟨he, ho⟩ := thresholds_mem_blochThree hD a β
  have h0 : ((min (evenThreshold D a β) (oddCenter D a β) : ℝ) : ℂ) ∈
      spectrum ℂ (blochThree a β (0 : Fin D → ℂ)) := by
    rcases le_total (evenThreshold D a β) (oddCenter D a β) with h1 | h1
    · rwa [min_eq_left h1]
    · rwa [min_eq_right h1]
  obtain ⟨e, -, heA, hae, heu, heδ⟩ := h.at_rest h0
  have hall : ∀ z ∈ spectrumSet A, z = 0 ∨ z.im = 0 ∧ a ≤ z.re := by
    intro z hz
    rcases h.rest z hz with h1 | ⟨k, hk⟩ | ⟨x, rfl, hx⟩
    · exact .inl h1
    · exact .inr ⟨(h.band k z hk).2.1, (h.band k z hk).2.2.1⟩
    · exact .inr ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; nlinarith [mul_pos ha hg]⟩
  obtain ⟨m, hm, ham, hme, hmin⟩ := exists_least_mem_spectrumSet hA ha
    (fun z hz ↦ (hall z hz).imp_right And.right) heA (ha.trans_le hae).ne'
  have hm0 := Complex.ofReal_ne_zero.mpr (ha.trans_le ham).ne'
  have hmBand : ∃ k : Fin D → ℝ, (m : ℂ) ∈ spectrum ℂ (M fun μ ↦ k μ) := by
    refine ((h.rest _ hm).resolve_left hm0).resolve_right ?_
    rintro ⟨x, hx, hx'⟩
    have := Complex.ofReal_injective hx
    nlinarith [mul_pos ha hg]
  refine ⟨m, ham, hm, fun z hz ↦ ?_, hmBand, ?_⟩
  · by_cases hz0 : z = 0
    · exact .inl hz0
    exact .inr ⟨((hall z hz).resolve_left hz0).1, (hmin z hz).resolve_left hz0⟩
  · obtain ⟨k, hk⟩ := hmBand
    obtain ⟨u, hu, hu'⟩ := (h.matched k).model_near hk
    have hle := threshold_le_blochThree hD' ha hu
    simp only [Complex.ofReal_re] at hle hu'
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hu').1], by linarith [(abs_le.mp heδ).2]⟩

end IsGlueballSpectrumThree

variable (μ : Measure G₃) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  (R : IrrepFamily G₃ d) {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : κ → lieAlgebra D₃} (hT : IsColourBasis T)

/-- **The mass gap of pure `SU(3)` gauge theory on `ℤ^D`, `D ≥ 2`, through second order.** For the
Hamiltonian `a ∑_e E_e² + β ∑_p (tr U_p + h.c.)` with `|β| ≤ θ ≤ x₀ a`, the gauge-invariant spectrum
has the least nonzero point `m ≥ a`, and `|m - signedMassThree D a β| ≤ K θ³ / a²`. The coefficient
of `β² / a` in `signedMassThree` is `massCoefficientThree D` for `β ≤ 0` and `oddCoefficient D` for
`β > 0`. -/
theorem exists_mass_gap_three_second_order (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space D₃)) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 3))),
      IsIrrepBasis R b ∧ ∃ x₀ K : ℝ, 0 < x₀ ∧ 0 < K ∧
      ∀ {a β θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → |β| ≤ θ →
        ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin 3)) D (fundamentalCasimir (Fin 3))
            a (β : ℂ) (1 / 2)) (m : ℝ), a ≤ m ∧
          (m : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator ∧
          (∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator,
            z = 0 ∨ z.im = 0 ∧ m ≤ z.re) ∧
          |m - signedMassThree D a β| ≤ K * (θ ^ 3 / a ^ 2) := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ :=
    exists_glueball_dispersion_three μ R hT D
  have hD' : 0 < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  refine ⟨b, C, o, hb, hR, min x₀ (1 / D), absoluteConstantThree D K, lt_min hx₀ (by positivity),
    absoluteConstantThree_pos D hK, ?_⟩
  intro a β θ ha hθ hθx hβ
  obtain ⟨hs, M, -, hM, -⟩ := H ha hθ
    (hθx.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)) hβ
  have hβ' : |β| * D ≤ a := by
    rw [← le_div_iff₀ hD', ← one_div_mul_eq_div]
    exact hβ.trans (hθx.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le))
  obtain ⟨m, hm, hm', hmin, -, hδ⟩ := hM.gap
    (hb.gaugeInvariantFlow hT hs).isSelfAdjoint_generator hD ha hg hβ'
  exact ⟨hs, m, hm, hm', hmin, hδ⟩

end LGT.YangMills

end

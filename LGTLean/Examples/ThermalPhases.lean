/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ThermalStaggeredTransition

/-!
# Order at low temperature and no order at higher temperature, for the same couplings

The Kogut–Susskind Hamiltonian of `SU(N)`, `N ≥ 3`, on the torus `(ℤ/L)^D`, `D ≥ 2`, `4 ∣ L`, with
one species of massless fermions and without a truncation of the links, at strong coupling and a fixed
lattice spacing. The theorem `LGT.YangMills.IsQuarkLinkBasis.exists_order_and_disorder_torus`
contains two statements on the staggered density `s_v` for the same couplings and one basis of the
states of a link:

* for `T ≤ j / y₀`, `j = θ²/(a C_F)`, `⟨s_v s_w⟩ ≥ 1 - δ` for all vertices, **if** the distribution
  of the numbers of fermions is reflection positive;
* for `θ/ε₀ ≤ T ≤ a/y₁`, `|⟨s_v s_w⟩| ≤ C e^{-|v - w|}` for `v ≠ w`, without this hypothesis.

Both windows of temperatures are not empty for every `θ ≤ x₀ a`. Nothing is stated on the
temperatures between them, in particular not that there is only one transition.

Reflection positivity enters as one argument, `LGT.IsTorusReflectionPositive` of the distribution
`LGT.stateDistribution` of `LGT.occupation`. It is a hypothesis and is not proved here.
-/

open Finset ManyBody MeasureTheory LGT.FluxTail
open Matrix (specialUnitaryGroup)
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

/-- **Order at low temperature and no order at higher temperature, for the same couplings.** Let
`N ≥ 3`, and let `b` be a basis of the states of a link as in `LGT.YangMills.IsQuarkLinkBasis`. For
`D ≥ 2`, `K ≥ 1` and `δ > 0` there are positive numbers `x₀`, `y₀`, `y₁`, `ε₀` and `L₀` with the
following property. Let `0 < θ ≤ x₀ a`, let `L ≥ L₀` be a multiple of four, let the hopping
amplitudes on the torus `(ℤ/L)^D` be real with `|t_e| = θ`, and let the coefficients of the
plaquettes be real with `|β_p| ≤ K θ`.

* Let `b₀ j ≥ y₀`, `j = θ²/(a C_F)`. If the distribution of the numbers of fermions in the Gibbs
  state on the gauge-invariant states is reflection positive, `⟨s_v s_w⟩ ≥ 1 - δ` for all `v`, `w`.
* Let `b₀ a ≥ y₁` and `b₀ θ ≤ ε₀`. Then `⟨s_v⟩ = 0`, and `|⟨s_v s_w⟩| ≤ C e^{-|v - w|}` for `v ≠ w`,
  where `C` depends on `N` only.
* The second window of inverse temperatures, `y₁ / a ≤ b₀ ≤ ε₀ / θ`, is not empty.

The existence of the Gibbs state at every temperature is
`LGT.YangMills.IsLinkBasis.exists_isThermalFamily`. -/
theorem IsQuarkLinkBasis.exists_order_and_disorder_torus {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hq : IsQuarkLinkBasis μ T b ev o) (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) {K δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∃ (x₀ y₀ y₁ ε₀ : ℝ) (L₀ : ℕ), 0 < x₀ ∧ 0 < y₀ ∧ 0 < y₁ ∧ 0 < ε₀ ∧
      ∀ {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → y₁ / a ≤ ε₀ / θ ∧
      ∀ (L : ℕ) [NeZero L], 4 ∣ L → L₀ ≤ L →
        ∀ {t : (Fin D → ZMod L) × Fin D → ℂ}
          {β : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ}
          (r : (Fin D → ZMod L) ↪ ℕ),
        (∀ e, star (t e) = t e) → (∀ e, ‖t e‖ = θ) →
        (∀ p, star (β p) = β p) → (∀ p, ‖β p‖ ≤ K * θ) →
        ∀ {b₀ : ℝ} {η : Type} {ψ : η → ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L))
            (κ × Finset (Fin N))} {lam p : η → ℝ} {z : ℝ},
          IsGaugeGibbs b ev o (hypercubicTorus L D) (hypercubicSquares L D) β t a r b₀
            ψ lam p z →
          (y₀ ≤ b₀ * (θ ^ 2 / (a * fundamentalCasimir (Fin N))) →
            IsTorusReflectionPositive (stateDistribution occupation p ψ) →
            ∀ v w, 1 - δ ≤ configMean p ψ fun x ↦
              torusStaggeredDensity N v x * torusStaggeredDensity N w x) ∧
          (y₁ ≤ b₀ * a → b₀ * θ ≤ ε₀ →
            (∀ v, configMean p ψ (torusStaggeredDensity N v) = 0) ∧
            ∀ v w, v ≠ w →
              |configMean p ψ fun x ↦ torusStaggeredDensity N v x * torusStaggeredDensity N w x| ≤
                covarianceConst (2 * 2 ^ N) 1 1 1 1 * Real.exp (-latticeDist v w)) := by
  obtain ⟨x₀, y₀, L₀, hx₀, hy₀, H⟩ :=
    hq.exists_staggered_order_of_reflectionPositive hN hT D hD K δ hK hδ
  have hb := hq.isLinkBasis
  obtain ⟨-, -, ⟨f, hf⟩, -⟩ := hq
  obtain ⟨ε₁, y₁, hε₁, hy₁, H'⟩ := hb.exists_staggered_correlation_le_torus (by omega) hT hf D
  have hK0 : 0 < K := one_pos.trans_le hK
  refine ⟨min x₀ (ε₁ / K / y₁), y₀, y₁, ε₁ / K, L₀, lt_min hx₀ (by positivity), hy₀, hy₁,
    by positivity, fun {a θ} ha hθ hθa ↦ ⟨?_, ?_⟩⟩
  · have h1 := hθa.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le)
    rw [div_mul_eq_mul_div, le_div_iff₀ hy₁] at h1
    rw [div_le_div_iff₀ ha hθ]
    linarith
  intro L _ hL4 hL t β r ht hteq hβ hβle b₀ η ψ lam p z hG
  refine ⟨fun hb₀ hRP ↦ ?_, fun hb₁ hb₂ ↦ ?_⟩
  · exact H L hL4 hL r ha hθ (hθa.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le))
      ht hteq hβ hβle hb₀ hG hRP
  · have hθK : θ ≤ K * θ := le_mul_of_one_le_left hθ.le hK
    rw [le_div_iff₀ hK0] at hb₂
    exact (H' L ((by norm_num : Even 4).trans_dvd hL4) r ha (pos_of_mul_pos_left
      (hy₁.trans_le hb₁) ha.le) ht (fun e ↦ (hteq e).le.trans hθK) hβ hβle hb₁
        (by linarith)).2 hG

end YangMills

end LGT

end

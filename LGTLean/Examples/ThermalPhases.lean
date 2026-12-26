/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.TorusReflectionPositivity

/-!
# Order at low temperature and no order at higher temperature, for the same couplings

The Kogut–Susskind Hamiltonian of `SU(N)`, `N ≥ 3`, on the torus `(ℤ/L)^D`, `D ≥ 2`, `4 ∣ L`, with
one species of massless fermions and without a truncation of the links, at strong coupling and a
fixed lattice spacing. Let `s_v = ± (2 n_v / N - 1)` be the staggered density.

`LGT.YangMills.IsQuarkLinkBasis.exists_thermal_transition_torus`: let the hopping amplitudes be the
staggered ones with antiperiodic boundary conditions, and let all squares have one coefficient
`β ≤ 0`, `|β| ≤ K θ`. For `θ ≤ x₀ a` there are temperatures `T₁ = θ²/(a C_F y₀) < θ/ε₀ ≤ T₂ = a/y₁`,
such that for all large `L`

* `⟨s_v s_w⟩ ≥ 1 - δ` for all vertices at every temperature `T ≤ T₁`;
* `⟨s_v⟩ = 0` and `|⟨s_v s_w⟩| ≤ C e^{-|v - w|}`, `v ≠ w`, at every temperature `θ/ε₀ ≤ T ≤ T₂`.

So for fixed couplings the correlations at large distances are at least `1 - δ` at low temperature
and arbitrarily small at a higher one, uniformly in the volume.

`LGT.YangMills.IsQuarkLinkBasis.exists_order_and_disorder_torus` is the statement for other real
amplitudes and coefficients, with reflection positivity of the distribution of the numbers of
fermions as a hypothesis of the first part.

*What is not stated.* Anything on the temperatures between `T₁` and `θ/ε₀`, in particular that there
is only one transition, or of which order it is; anything above `T₂`; anything on the continuum
limit.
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

/-- **Order at low temperature and no order at a higher temperature.** Let `N ≥ 3`, and let `b` be a
basis of the states of a link as in `LGT.YangMills.IsQuarkLinkBasis`. For `D ≥ 2`, `K ≥ 1` and
`δ > 0` there are positive numbers `x₀`, `y₀`, `y₁`, `ε₀` and `L₀` with the following property. Let
`0 < θ ≤ x₀ a` and `-K θ ≤ β ≤ 0`. Then `θ²/(a C_F) / y₀ < θ / ε₀ ≤ a / y₁`. Let `L ≥ L₀` be a
multiple of four, and consider the untruncated Hamiltonian on the torus `(ℤ/L)^D` with the staggered
hopping amplitudes with antiperiodic boundary conditions in all directions
(`LGT.YangMills.staggeredHopping θ`) and the coefficient `β` of all plaquettes. At every temperature
`T > 0` the Gibbs state on the gauge-invariant states exists, and in it

* `⟨s_v s_w⟩ ≥ 1 - δ` for all vertices `v`, `w`, if `T ≤ θ²/(a C_F) / y₀`;
* `⟨s_v⟩ = 0`, and `|⟨s_v s_w⟩| ≤ C e^{-|v - w|}` for `v ≠ w`, if `θ/ε₀ ≤ T ≤ a/y₁`. The constant
  `C` depends on `N` only. -/
theorem IsQuarkLinkBasis.exists_thermal_transition_torus {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hq : IsQuarkLinkBasis μ T b ev o) (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) {K δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∃ (x₀ y₀ y₁ ε₀ : ℝ) (L₀ : ℕ), 0 < x₀ ∧ 0 < y₀ ∧ 0 < y₁ ∧ 0 < ε₀ ∧
      ∀ {a θ β : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → β ≤ 0 → -β ≤ K * θ →
        θ ^ 2 / (a * fundamentalCasimir (Fin N)) / y₀ < θ / ε₀ ∧ θ / ε₀ ≤ a / y₁ ∧
      ∀ (L : ℕ) [NeZero L], 4 ∣ L → L₀ ≤ L → ∀ (r : (Fin D → ZMod L) ↪ ℕ) {τ : ℝ}, 0 < τ →
        (∃ (η : Type) (ψ : η → ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L))
            (κ × Finset (Fin N))) (lam p : η → ℝ) (z : ℝ),
          IsGaugeGibbs b ev o (hypercubicTorus L D) (hypercubicSquares L D) (fun _ ↦ (β : ℂ))
            (staggeredHopping θ) a r τ⁻¹ ψ lam p z) ∧
        ∀ {η : Type} {ψ : η → ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L))
            (κ × Finset (Fin N))} {lam p : η → ℝ} {z : ℝ},
          IsGaugeGibbs b ev o (hypercubicTorus L D) (hypercubicSquares L D) (fun _ ↦ (β : ℂ))
            (staggeredHopping θ) a r τ⁻¹ ψ lam p z →
          (τ ≤ θ ^ 2 / (a * fundamentalCasimir (Fin N)) / y₀ →
            ∀ v w, 1 - δ ≤ configMean p ψ fun x ↦
              torusStaggeredDensity N v x * torusStaggeredDensity N w x) ∧
          (θ / ε₀ ≤ τ → τ ≤ a / y₁ →
            (∀ v, configMean p ψ (torusStaggeredDensity N v) = 0) ∧
            ∀ v w, v ≠ w →
              |configMean p ψ fun x ↦ torusStaggeredDensity N v x * torusStaggeredDensity N w x| ≤
                covarianceConst (2 * 2 ^ N) 1 1 1 1 * Real.exp (-latticeDist v w)) := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hb := hq.isLinkBasis
  obtain ⟨x₀, y₀, y₁, ε₀, L₀, hx₀, hy₀, hy₁, hε₀, H⟩ :=
    hq.exists_order_and_disorder_torus hN hT hD hK hδ
  refine ⟨min x₀ (fundamentalCasimir (Fin N) * y₀ / (2 * ε₀)), y₀, y₁, ε₀, L₀,
    lt_min hx₀ (by positivity), hy₀, hy₁, hε₀, fun {a θ β} ha hθ hθa hβ hβK ↦ ?_⟩
  obtain ⟨h1, H⟩ := H ha hθ (hθa.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le))
  refine ⟨?_, ?_, fun L _ hL4 hL r τ hτ ↦ ⟨?_, fun {η ψ lam p z} hG ↦ ?_⟩⟩
  · have h2 := hθa.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h2
    rw [div_div, div_lt_div_iff₀ (by positivity) hε₀]
    have h3 : 0 < fundamentalCasimir (Fin N) * y₀ * a := by positivity
    nlinarith [mul_pos hθ hε₀]
  · rw [div_le_div_iff₀ ha hθ] at h1
    rw [div_le_div_iff₀ hε₀ hy₁]
    linarith
  · exact hb.exists_isThermalFamily hT hC hb.isUnitaryLink _ _ _ r ha (inv_pos.2 hτ)
  · obtain ⟨h2, h3⟩ := H L hL4 hL r (star_staggeredHopping θ) (norm_staggeredHopping hθ.le)
      (fun _ ↦ Complex.conj_ofReal β) (fun _ ↦ by
        rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hβ]) hG
    refine ⟨fun h4 ↦ h2 ?_ (hG.isTorusReflectionPositive hb hC.le hT (fun g ↦ g.property.2) hL4
      ha.le hθ.le hβ (inv_pos.2 hτ)), fun h4 h5 ↦ h3 ?_ ?_⟩
    · rw [le_div_iff₀ hy₀] at h4
      rw [← div_eq_inv_mul, le_div_iff₀ hτ]
      linarith
    · rw [le_div_iff₀ hy₁] at h5
      rw [← div_eq_inv_mul, le_div_iff₀ hτ]
      linarith
    · rw [div_le_iff₀ hε₀] at h4
      rw [← div_eq_inv_mul, div_le_iff₀ hτ]
      linarith

end YangMills

end LGT

end

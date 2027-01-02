/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MesonLimitState
import LGTLean.Examples.QuarkFrameSpectrum

/-!
# The states of one meson on the infinite lattice

`SU(N)` with heavy quarks at half filling at strong coupling on `ℤ^D`, with plaquettes and hops of
size at most `θ ≤ x₀ a`, which may depend on the place. `LGT.YangMills.exists_meson_frame`: in the
Hilbert space of the limit state `ω` (`LGT.YangMills.exists_meson_limitState`) **the spectral
subspace of one meson is the closed span of the vectors `P h_l Ω`, one for each link `l`**, where
`h_l` is the hop of a quark along `l` plus its adjoint, `Ω` the vacuum and `P` the projection on the
subspace. These vectors are almost orthogonal and linearly independent, and the subspace has an
infinite dimension.

**Limits.** Strong coupling, heavy quarks, a fixed lattice spacing; see
`LGTLean/Examples/MesonLimitState.lean`. The hypotheses have no translation invariance. The kind of
the spectrum in the band and the dependence of the energy on the momentum are not determined here.
-/

open Matrix ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
open scoped ComplexOrder lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

open LocalNet

namespace YangMills

open RepFunctions GaugeSystem MatterSites FermionFock

/-- **The states of one meson on the infinite lattice.** Let `N ≥ 2`, `D ≥ 1` and
`(N + 1) / (4 N) < ρ < (3 / 2) C_F`. There are an orthonormal basis `b` of the functions of a link
with the electric energies `ev` and numbers `x₀, K, g > 0`, which depend on `N`, `D` and `ρ` only,
with the following property. Let `0 < a`, `0 < θ ≤ x₀ a`, let `β` and `t` be couplings of size at
most `θ` of the plaquettes and the links of `ℤ^D`, and let `ω` be the limit state of the ground
states of the tori. Let `m = (2 ρ + C_F) a` and `δ = K θ² / a`; then `16 δ < min(m, g a)`.

* The generator of the dynamics in the Hilbert space of `ω` has a closed invariant subspace `M` with
  the spectrum in `[m - δ, m + δ]`, and on the orthogonal complement the spectrum is in
  `{0} ∪ [m + g a, ∞)` (`LGT.IsBandSubspace`).
* **The vectors `P h_l Ω`, one for each link `l` of `ℤ^D`, span `M`**, where `P` is the projection
  on `M`, and they are linearly independent.
* `|‖Σ c_l P h_l Ω‖² - z Σ |c_l|²| ≤ (N / 6) Σ |c_l|²` for all finite sums, with one number `z`,
  `N / 4 ≤ z ≤ N`.
* **The space `M` has an infinite dimension.** -/
theorem exists_meson_frame {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}
    (hT : IsColourBasis T) {D : ℕ} (hD : 1 ≤ D) {ρ : ℝ} (hρ : (N + 1 : ℝ) / (4 * N) < ρ)
    (hρ' : ρ < 3 / 2 * fundamentalCasimir (Fin N)) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ)
      (f : κ → ℕ), IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧ ∀ {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a →
        16 * (K * (θ ^ 2 / a)) < min ((2 * ρ + fundamentalCasimir (Fin N)) * a) (g * a) ∧
        ∃ H : IsQuarkSector b D f o (fun k ↦ a * ev k) (ρ * a) (a * idleNumber N ρ) θ
          ((2 * ρ + fundamentalCasimir (Fin N)) * a - K * (θ ^ 2 / a)),
        ∀ (c : ZMod 2) {r : (Fin D → ZMod 0) ↪ ℕ}
          (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w) {β : PlaquetteIndex 0 D → ℂ}
          {t : (Fin D → ZMod 0) × Fin D → ℂ} (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ),
          (∃! ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ,
            H.IsLimitState c hr ω hβ ht) ∧
          ∀ ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ, H.IsLimitState c hr ω hβ ht →
            H.HasFrame c hr hβ ht ω ((2 * ρ + fundamentalCasimir (Fin N)) * a)
              (K * (θ ^ 2 / a)) ((2 * ρ + fundamentalCasimir (Fin N)) * a + g * a) (N / 6) := by
  obtain ⟨κ, b, ev, o, u₀, f, hl⟩ := exists_isMesonLink μ hN hT
  obtain ⟨x₀, K, g, hx₀, hK, hg, H⟩ := hl.exists_isQuarkSector hN hT hD hρ hρ'
  have : Countable κ := countable_of_finite_levels hl.basis.finite
  have : NeZero N := ⟨by omega⟩
  have : Nonempty (Fin N) := ⟨0⟩
  refine ⟨κ, b, ev, o, f, hl.basis, x₀, K, g, hx₀, hK, hg, fun {a θ} ha hθ hle ↦ ?_⟩
  obtain ⟨-, h2, h3, -, h4, C, hC, hF⟩ := H ha hθ hle
  have hδ : 0 < K * (θ ^ 2 / a) := by positivity
  have hga : 0 < g * a := by positivity
  have hη : 0 < K * (θ / a) := by positivity
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hS := IsQuarkSector.linkMass_nonneg D
  have hηS : K * (θ / a) * IsQuarkSector.linkMass D ≤ 1 / 10 := by linarith
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
  have hs1 : (7 / 5 : ℝ) ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have h7 : 16 * (K * (θ ^ 2 / a)) < min ((2 * ρ + fundamentalCasimir (Fin N)) * a) (g * a) :=
    lt_of_le_of_lt (by nlinarith) h2
  refine ⟨h7, h3, fun c _ hr _ _ hβ ht ↦ ⟨h3.existsUnique_limitState c hr hD hβ ht, fun ω hω ↦ ?_⟩⟩
  have h8 := hω.hasFrameSpectrum c hr hD hF hC le_rfl hδ.le
    (by rw [add_sub_cancel_left]; linarith) (by linarith) hη.le
      (by positivity) (by rw [Fintype.card_fin]; linarith)
  rw [Fintype.card_fin] at h8
  refine h8.hasFrame c hr (by rw [IsQuarkSector.hopOverlap]; positivity) hD ?_
    (by rw [Fintype.card_fin]; linarith)
  rw [IsQuarkSector.hopOverlap]
  have h9 : (2 * Real.sqrt N + K * (θ / a) * IsQuarkSector.linkMass D) *
      (K * (θ / a) * IsQuarkSector.linkMass D) ≤ (2 * Real.sqrt N + 1 / 10) * (1 / 10) := by
    gcongr
  nlinarith

end YangMills

end LGT

end

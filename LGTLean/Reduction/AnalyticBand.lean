/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AnalyticLevel
import LGTLean.Reduction.QuadraticBand
import LGTLean.Reduction.BlochRepresentative
import LGTLean.Reduction.BlochMatrixLimit

/-!
# Analyticity of the lowest level where it is simple

Let `M k` be a family of matrices, and let `N` be an analytic periodic family that is Hermitian at
real momenta and has there the characteristic polynomials of `M` (`IsBlochRepresentative M N`,
`LGTLean/Reduction/BlochRepresentative.lean`). Let `E k` be the least eigenvalue of `M k` for real
`k`. Then `E` is continuous on `ℝ^D`, and it is real analytic at every `k` where it is a simple root
of the characteristic polynomial. For a family with a quadratic band edge
(`IsQuadraticBand M E w η`), the lowest level is simple, hence analytic, if
`(1 + η) Δ(k) < (1 - η) D` with `Δ(k) = ∑_μ (2 - 2 cos k_μ)`, in particular near zero.

## Main results

* `LGT.IsBlochRepresentative.continuous_lowest`, `LGT.IsBlochRepresentative.analytic_lowest`.
* `LGT.IsQuadraticBand.analytic`, `LGT.IsQuadraticBand.analytic_zero`.
-/

open Matrix Filter Finset

noncomputable section

namespace LGT

open scoped Topology

variable {D : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
  {M N : (Fin D → ℂ) → Matrix I I ℂ} {E : (Fin D → ℝ) → ℝ} {w η : ℝ}

namespace IsBlochRepresentative

/-- The entries of the representative `N` are real analytic functions of the real momenta. -/
theorem analytic_real (h : IsBlochRepresentative M N) (i j : I) (k : Fin D → ℝ) :
    AnalyticAt ℝ (fun x : Fin D → ℝ ↦ N (fun μ ↦ x μ) i j) k := by
  let f (x : Fin D → ℝ) (μ : Fin D) := (x μ : ℂ)
  have hf : AnalyticAt ℝ f k := by
    refine analyticAt_pi_iff.mpr fun μ ↦ ?_
    exact (Complex.ofRealCLM.analyticAt _).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D ↦ ℝ) μ).analyticAt k)
  have hk : f k ∈ momentumStrip (1 / 4) := by simp [f, momentumStrip]
  exact AnalyticAt.comp (g := fun y ↦ N y i j) ((h.analytic i j _ hk).restrictScalars) hf

/-- At real momenta the matrices `N k` and `M k` have the same spectrum. -/
theorem spectrum_eq (h : IsBlochRepresentative M N) (k : Fin D → ℝ) :
    spectrum ℂ (N fun μ ↦ k μ) = spectrum ℂ (M fun μ ↦ k μ) :=
  spectrum_eq_of_charpoly_eq (h.charpoly k)

/-- The least eigenvalue is a continuous function of the real momenta, also where levels cross. -/
theorem continuous_lowest (h : IsBlochRepresentative M N)
    (he : ∀ k, (E k : ℂ) ∈ spectrum ℂ (M fun μ ↦ k μ))
    (hl : ∀ k, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), E k ≤ z.re) : Continuous E := by
  refine continuous_iff_continuousAt.mpr fun k ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let n := (Fintype.card I : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let δ := ε / (n + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have h1 : ∀ᶠ k' : Fin D → ℝ in 𝓝 k, ∀ i j,
      ‖(N (fun μ ↦ k' μ) - N fun μ ↦ k μ) i j‖ ≤ δ := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp (h.analytic_real i j k).continuousAt δ hd] with u hu
    rw [dist_eq_norm] at hu
    exact hu.le
  filter_upwards [h1] with u hu
  have h2 := MatchesSpectrum.of_close (h.charpoly u) (h.hermitian u) (h.hermitian k) hd.le hu
    (le_refl (n * δ))
  obtain ⟨x, hx, hx'⟩ := h2.exact_near ((h.spectrum_eq k).symm ▸ he k)
  obtain ⟨y, hy, hy'⟩ := h2.model_near (he u)
  rw [h.spectrum_eq k] at hy
  have h3 := hl u _ hx
  have h4 := hl k _ hy
  simp only [Complex.ofReal_re] at h3 h4 hx' hy'
  have ht : n * δ < ε := by
    have h5 : (n + 1) * δ = ε := mul_div_cancel₀ _ (by positivity)
    linarith
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith [(abs_le.mp hy').1], by linarith [(abs_le.mp hx').2]⟩

/-- The least eigenvalue is real analytic at every momentum where it is a simple root of the
characteristic polynomial. -/
theorem analytic_lowest (h : IsBlochRepresentative M N)
    (he : ∀ k, (E k : ℂ) ∈ spectrum ℂ (M fun μ ↦ k μ))
    (hl : ∀ k, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), E k ≤ z.re) (k : Fin D → ℝ)
    (hs : (M fun μ ↦ k μ).charpoly.rootMultiplicity (E k : ℂ) = 1) :
    AnalyticAt ℝ E k := by
  refine analyticAt_simple_eigenvalue (A := fun x : Fin D → ℝ ↦ N fun μ ↦ x μ)
    (fun i j ↦ h.analytic_real i j k) (h.continuous_lowest he hl).continuousAt
    (.of_forall fun x ↦ ?_) ?_
  · rw [h.spectrum_eq]
    exact he x
  · rw [h.charpoly]
    exact hs

end IsBlochRepresentative

namespace IsQuadraticBand

/-- The lowest level of a quadratic band edge is real analytic where `(1 + η) Δ(k) < (1 - η) D`,
with `Δ(k) = ∑_μ (2 - 2 cos k_μ)`. -/
theorem analytic (h : IsQuadraticBand M E w η) (hN : IsBlochRepresentative M N)
    (k : Fin D → ℝ) (hk : (1 + η) * laplaceWave k < (1 - η) * D) :
    AnalyticAt ℝ E k :=
  hN.analytic_lowest h.mem h.least k (h.simple_of_small k hk).simple

/-- The lowest level of a quadratic band edge is real analytic at zero momentum. -/
theorem analytic_zero (h : IsQuadraticBand M E w η) (hN : IsBlochRepresentative M N) :
    AnalyticAt ℝ E 0 := by
  have hd : 0 < D := by have := h.dim; omega
  exact h.analytic hN 0 (by
    rw [laplaceWave_zero, mul_zero]
    exact mul_pos (sub_pos.mpr h.small) (by positivity))

end IsQuadraticBand

end LGT

end

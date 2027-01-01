/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Hamiltonian.GroundSpace
import QICLean.Spectral.Eigenvalue.GlobalGap
import QICLean.Spectral.Gap.CodimensionOneGap

/-!
# A gapped ground state from a trial state

Let `H` be a Hermitian matrix and `φ` a unit vector with `‖H φ - E₀ φ‖ ≤ r`, such that every
vector `v` orthogonal to `φ` has energy at least `E₀ + Δ`, with `r < Δ`. Then `H` has a unique
ground state `Ω`, of energy at most `E₀ + r` and with a gap of at least `Δ - r`, and for a suitable
phase of `Ω` one has `‖φ - Ω‖ ≤ √2 r / Δ`
(`ManyBody.exists_isGapped_of_trial_state`).

The gap is the min–max principle on two-dimensional subspaces and the distance is the estimate of
the residual; both are taken from QICLean's module `QICLean.Spectral.Gap.CodimensionOneGap`, where
they are stated for positive operators and energies without the predicate `ManyBody.IsGapped`. The
statement mentions no gauge theory. It is used for the truncation of a Hamiltonian with infinitely
many levels on each link, where `φ` is the normalized restriction of the exact ground state to the
box of small fluxes, and moves to QICLean once its interface is settled.
-/

open Matrix
open scoped InnerProductSpace ComplexOrder

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A gapped ground state from a trial state.** Let `φ` be a unit vector with
`‖H φ - E₀ φ‖ ≤ r`, and suppose that every vector orthogonal to `φ` has energy at least `E₀ + Δ`,
where `r < Δ`. Then the Hermitian matrix `H` has a unique ground state `Ω`, of energy at most
`E₀ + r`, the gap above it is at least `Δ - r`, and `‖φ - Ω‖ ≤ √2 r / Δ` for a suitable phase
of `Ω`. -/
theorem exists_isGapped_of_trial_state {H : Matrix n n ℂ} (hH : H.IsHermitian) {E₀ Δ r : ℝ}
    (hr : r < Δ) {φ : EuclideanSpace ℂ n} (hφ : ‖φ‖ = 1)
    (hres : ‖toEuclideanLin H φ - (E₀ : ℂ) • φ‖ ≤ r)
    (horth : ∀ v : EuclideanSpace ℂ n, ⟪φ, v⟫_ℂ = 0 →
      (E₀ + Δ) * ‖v‖ ^ 2 ≤ (⟪v, toEuclideanLin H v⟫_ℂ).re) :
    ∃ (E : ℝ) (Ω : EuclideanSpace ℂ n), E ≤ E₀ + r ∧ ‖Ω‖ = 1 ∧ IsGapped H E (Δ - r) ∧
      groundSpace H E = Submodule.span ℂ {Ω} ∧ ‖φ - Ω‖ ≤ √2 * r / Δ := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hres
  have hΔ : 0 < Δ := hr0.trans_lt hr
  obtain ⟨a, ha⟩ := (Set.finite_range hH.eigenvalues).bddBelow
  have hpsd : (H - (a : ℂ) • 1).PosSemidef :=
    hH.posSemidef_sub_smul_one_of_le_eigenvalues fun i ↦ ha ⟨i, rfl⟩
  set K : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
    toEuclideanCLM (n := n) (𝕜 := ℂ) (H - (a : ℂ) • 1) with hK
  have hKpos : K.IsPositive := (ContinuousLinearMap.isPositive_toLinearMap_iff _).1
    (isPositive_toEuclideanLin_iff.2 hpsd)
  have hKx (x : EuclideanSpace ℂ n) : K x = toEuclideanLin H x - (a : ℂ) • x := by
    change toEuclideanLin (H - (a : ℂ) • 1) x = _
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toLpLin_one,
      LinearMap.id_apply]
  have hre (x : EuclideanSpace ℂ n) :
      (⟪x, K x⟫_ℂ).re = (⟪x, toEuclideanLin H x⟫_ℂ).re - a * ‖x‖ ^ 2 := by
    rw [hKx, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul,
      inner_self_eq_norm_sq_to_K]
    norm_num [← Complex.ofReal_pow]
  have hresK : ‖K φ - ((E₀ - a : ℝ) : ℂ) • φ‖ ≤ r := by
    refine le_of_eq_of_le ?_ hres
    rw [hKx]
    push_cast
    congr 1
    module
  have htest : (⟪φ, K φ⟫_ℂ).re ≤ E₀ + r - a := by
    have h1 : (⟪φ, toEuclideanLin H φ - (E₀ : ℂ) • φ⟫_ℂ).re ≤ r := by
      refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [hφ, one_mul]
      exact hres
    rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul,
      inner_self_eq_norm_sq_to_K, hφ] at h1
    rw [hre, hφ]
    norm_num at h1 ⊢
    linarith
  have horthK (x : EuclideanSpace ℂ n) (hx : ⟪φ, x⟫_ℂ = 0) :
      (E₀ + Δ - a) * ‖x‖ ^ 2 ≤ (⟪x, K x⟫_ℂ).re := by
    rw [hre]
    nlinarith [horth x hx]
  obtain ⟨e, Ω, hΩ, heig, -, hle, hgap, hΩorth⟩ :=
    ContinuousLinearMap.exists_ground_gap_of_orthogonal_lower K hKpos φ hφ (E₀ + r - a)
      (E₀ + Δ - a) (by linarith) htest horthK
  obtain ⟨θ, hθ⟩ := ContinuousLinearMap.exists_phase_sq_distance_le_residual K
    hKpos.isSymmetric Ω φ hΩ hφ e (E₀ - a) (E₀ + Δ - a) heig (by linarith) hΩorth φ
  set u : ℂ := Complex.exp (θ * Complex.I) with hu
  have hun : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have huΩ : ‖u • Ω‖ = 1 := by rw [norm_smul, hun, hΩ, one_mul]
  have hinner (x : EuclideanSpace ℂ n) : ‖⟪u • Ω, x⟫_ℂ‖ = ‖⟪Ω, x⟫_ℂ‖ := by
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, hun, one_mul]
  have key := (isGapped_and_groundSpace_eq_span_iff (H := H) (E₀ := e + a) (Δ := Δ - r)
    (sub_pos.2 hr) (u • Ω)).1 ⟨huΩ, ?_, ?_⟩
  · refine ⟨e + a, u • Ω, by linarith, huΩ, key.2.2.1, key.2.2.2, ?_⟩
    have hd : E₀ + Δ - a - (E₀ - a) = Δ := by ring
    rw [hd, sub_self, norm_zero, add_zero] at hθ
    have h2 : ‖φ - u • Ω‖ ^ 2 ≤ (√2 * r / Δ) ^ 2 := by
      refine hθ.trans ?_
      rw [mul_div_assoc, mul_pow, Real.sq_sqrt zero_le_two]
      gcongr
    exact le_of_sq_le_sq h2 (by positivity)
  · have h3 : toEuclideanLin H Ω = ((e + a : ℝ) : ℂ) • Ω := by
      have := heig
      rw [hKx, sub_eq_iff_eq_add] at this
      rw [this]
      push_cast
      module
    change toEuclideanLin H (u • Ω) = _
    rw [map_smul, h3, smul_comm]
  · refine (hH.posSemidef_gap_iff (e + a) (Δ - r) (u • Ω)).2 fun ψ ↦ ?_
    have h4 := hgap ψ
    rw [hre] at h4
    rw [hinner]
    have h5 : ‖⟪Ω, ψ⟫_ℂ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      simpa [hΩ] using norm_inner_le_norm (𝕜 := ℂ) Ω ψ
    nlinarith

end ManyBody

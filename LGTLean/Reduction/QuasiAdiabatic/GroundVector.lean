/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.QuasiAdiabatic.Flow
import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# The quasi-adiabatic flow of the ground vectors

The flow of `LGTLean/Reduction/QuasiAdiabatic/Flow.lean` for a path of Hermitian matrices `H(s)`
with a gap `Δ`, in terms of ground vectors. Let `U` be the propagator of the generators with a
filter of width `σ`, and `‖H'(s)‖ ≤ v`.

* `ManyBody.IsUniformlyGappedPath.exists_mem_groundSpace_norm_sub_le` — a unit ground vector of `H(0)` goes
  to within `s (v/Δ) e^{-Δ² σ² / 2}` of a unit ground vector of `H(s)`, also for degenerate ground
  spaces.
* `ManyBody.IsUniformlyGappedPath.exists_phase_norm_sub_le` — for a unique ground vector `Ω` of `H(s)` the
  image is close to `z Ω` with a phase `z`.
* `ManyBody.IsUniformlyGappedPath.norm_expectation_sub_le` — the expectation values in `Ω` are those of
  `U* A U` in the ground vector of `H(0)`, up to `2 ‖A‖` times this error.

The statements mention no gauge theory; the file moves to QICLean with `ManyBody.LocalNet`.
-/

open Matrix Set
open scoped NNReal InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A Hermitian matrix with a gap above its ground energy in the sense of `ManyBody.IsGapped` has a
gap above the least point of its spectrum. -/
theorem IsGapped.hasGapAbove {H : Matrix n n ℂ} {E Δ : ℝ} (h : IsGapped H E Δ)
    (hH : H.IsHermitian) (hΔ : 0 < Δ) : HasGapAbove H E Δ := by
  obtain ⟨h1, h2⟩ := (isGapped_iff_eigenvalues hH).1 h
  refine ⟨hH, hΔ, ?_, fun x hx ↦ ?_⟩
  · have h3 : Module.End.HasEigenvalue (toEuclideanLin H) (E : ℂ) := h1
    obtain ⟨k, hk⟩ := hH.hasEigenvalue_toEuclideanLin_iff.1 h3
    rw [hH.spectrum_real_eq_range_eigenvalues]
    exact ⟨k, (Complex.ofReal_injective hk).symm⟩
  · rw [hH.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨k, rfl⟩ := hx
    exact h2 k

variable {H : Matrix n n ℂ} {E Δ : ℝ}

/-- The projection leaves the ground vectors unchanged. -/
theorem gapProjection_apply_of_mem {ψ : EuclideanSpace ℂ n} (hψ : ψ ∈ groundSpace H E) :
    toEuclideanLin (gapProjection H E) ψ = ψ := by
  have h1 : toEuclideanLin (H - (E : ℂ) • 1) ψ = 0 := by
    rw [mem_groundSpace_iff] at hψ
    rw [map_sub, LinearMap.sub_apply, hψ, map_smul, LinearMap.smul_apply]
    simp
  have h2 : toEuclideanLin (reducedResolvent H E * (H - (E : ℂ) • 1)) ψ =
      toEuclideanLin (reducedResolvent H E) (toEuclideanLin (H - (E : ℂ) • 1) ψ) := by
    simp [toLpLin_apply]
  rw [gapProjection, map_sub, LinearMap.sub_apply, h2, h1, map_zero, sub_zero]
  simp

/-- The projection has its values in the ground space. -/
theorem HasGapAbove.gapProjection_apply_mem (h : HasGapAbove H E Δ) (ψ : EuclideanSpace ℂ n) :
    toEuclideanLin (gapProjection H E) ψ ∈ groundSpace H E := by
  rw [mem_groundSpace_iff]
  have h1 := congrArg (fun A ↦ toEuclideanLin A ψ) h.mul_gapProjection
  simpa [toLpLin_apply, mulVec_mulVec, smul_mulVec] using h1

theorem norm_toEuclideanLin_le (A : Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) :
    ‖toEuclideanLin A ψ‖ ≤ ‖A‖ * ‖ψ‖ :=
  l2_opNorm_mulVec A ψ

theorem toEuclideanLin_mul_apply (A B : Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) :
    toEuclideanLin (A * B) ψ = toEuclideanLin A (toEuclideanLin B ψ) := by
  simp [toLpLin_apply]

theorem inner_toEuclideanLin_eq (A : Matrix n n ℂ) (φ ψ : EuclideanSpace ℂ n) :
    ⟪toEuclideanLin A φ, ψ⟫_ℂ = ⟪φ, toEuclideanLin Aᴴ ψ⟫_ℂ := by
  rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

theorem norm_toEuclideanLin_of_mem_unitary {W : Matrix n n ℂ} (hW : W ∈ unitary (Matrix n n ℂ))
    (ψ : EuclideanSpace ℂ n) : ‖toEuclideanLin W ψ‖ = ‖ψ‖ := by
  have h1 : Wᴴ * W = 1 := (Unitary.mem_iff.1 hW).1
  have h2 : ⟪toEuclideanLin W ψ, toEuclideanLin W ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
    rw [inner_toEuclideanLin_eq, ← toEuclideanLin_mul_apply, h1]
    simp
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
  have h3 : ‖toEuclideanLin W ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by exact_mod_cast h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3

/-- The expectation values in two vectors of norm at most one at the distance `ε` differ by at most
`2 ε ‖A‖`. -/
theorem norm_inner_toEuclideanLin_sub_le (A : Matrix n n ℂ) {φ ψ : EuclideanSpace ℂ n} {ε : ℝ}
    (hφ : ‖φ‖ ≤ 1) (hψ : ‖ψ‖ ≤ 1) (h : ‖φ - ψ‖ ≤ ε) :
    ‖⟪φ, toEuclideanLin A φ⟫_ℂ - ⟪ψ, toEuclideanLin A ψ⟫_ℂ‖ ≤ 2 * ε * ‖A‖ := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans h
  have h1 : ⟪φ, toEuclideanLin A φ⟫_ℂ - ⟪ψ, toEuclideanLin A ψ⟫_ℂ =
      ⟪φ - ψ, toEuclideanLin A φ⟫_ℂ + ⟪ψ, toEuclideanLin A (φ - ψ)⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  have h2 : ‖⟪φ - ψ, toEuclideanLin A φ⟫_ℂ‖ ≤ ε * (‖A‖ * 1) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul h ((norm_toEuclideanLin_le A φ).trans
      (mul_le_mul_of_nonneg_left hφ (norm_nonneg _))) (norm_nonneg _) hε)
  have h3 : ‖⟪ψ, toEuclideanLin A (φ - ψ)⟫_ℂ‖ ≤ 1 * (‖A‖ * ε) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hψ ((norm_toEuclideanLin_le A _).trans
      (mul_le_mul_of_nonneg_left h (norm_nonneg _))) (norm_nonneg _) zero_le_one)
  rw [h1]
  linarith [norm_add_le ⟪φ - ψ, toEuclideanLin A φ⟫_ℂ ⟪ψ, toEuclideanLin A (φ - ψ)⟫_ℂ]

/-- Two unit vectors on a line differ by a phase. -/
theorem exists_norm_eq_one_smul_eq {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔]
    {φ ψ : 𝓔} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) (h : φ ∈ Submodule.span ℂ {ψ}) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ φ = z • ψ := by
  obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1 h
  rw [norm_smul, hψ, mul_one] at hφ
  exact ⟨z, hφ, rfl⟩

/-- **Ground vectors under an approximate intertwiner.** Let the unitary `Y` carry the spectral
subspace of `H₀` at `E₀` into the one of `H₁` at `E₁`, and let `C` agree with `Y` on the first of
them up to `ε`. Then `C` carries every unit ground vector of `H₀` to within `ε` of a unit ground
vector of `H₁`. -/
theorem HasGapAbove.exists_mem_groundSpace_norm_sub_le {H₀ H₁ Y C : Matrix n n ℂ} {E₀ E₁ ε : ℝ}
    (h : HasGapAbove H₁ E₁ Δ) (hY : Y ∈ unitary (Matrix n n ℂ))
    (hYP : Y * gapProjection H₀ E₀ = gapProjection H₁ E₁ * Y)
    (hC : ‖(C - Y) * gapProjection H₀ E₀‖ ≤ ε) {Ω₀ : EuclideanSpace ℂ n}
    (hΩ₀ : Ω₀ ∈ groundSpace H₀ E₀) (h1 : ‖Ω₀‖ = 1) :
    ∃ Ω ∈ groundSpace H₁ E₁, ‖Ω‖ = 1 ∧ ‖toEuclideanLin C Ω₀ - Ω‖ ≤ ε := by
  have h2 := gapProjection_apply_of_mem hΩ₀
  refine ⟨toEuclideanLin Y Ω₀, ?_, by rw [norm_toEuclideanLin_of_mem_unitary hY, h1], ?_⟩
  · rw [← h2, ← toEuclideanLin_mul_apply, hYP, toEuclideanLin_mul_apply]
    exact h.gapProjection_apply_mem _
  · have h3 := norm_toEuclideanLin_le ((C - Y) * gapProjection H₀ E₀) Ω₀
    rw [toEuclideanLin_mul_apply, h2, map_sub, LinearMap.sub_apply, h1, mul_one] at h3
    exact h3.trans hC

/-- The same for a unique ground vector `Ω` of `H₁`: `‖C Ω₀ - z Ω‖ ≤ ε` with a phase `z`. -/
theorem HasGapAbove.exists_phase_norm_sub_le {H₀ H₁ Y C : Matrix n n ℂ} {E₀ E₁ ε : ℝ}
    (h : HasGapAbove H₁ E₁ Δ) (hY : Y ∈ unitary (Matrix n n ℂ))
    (hYP : Y * gapProjection H₀ E₀ = gapProjection H₁ E₁ * Y)
    (hC : ‖(C - Y) * gapProjection H₀ E₀‖ ≤ ε) {Ω₀ Ω : EuclideanSpace ℂ n}
    (hΩ₀ : Ω₀ ∈ groundSpace H₀ E₀) (h1 : ‖Ω₀‖ = 1) (hΩ : ‖Ω‖ = 1)
    (hspan : groundSpace H₁ E₁ = Submodule.span ℂ {Ω}) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖toEuclideanLin C Ω₀ - z • Ω‖ ≤ ε := by
  obtain ⟨Ω', h2, h3, h4⟩ := h.exists_mem_groundSpace_norm_sub_le hY hYP hC hΩ₀ h1
  rw [hspan] at h2
  obtain ⟨z, hz, rfl⟩ := exists_norm_eq_one_smul_eq h3 hΩ h2
  exact ⟨z, hz, h4⟩

/-- **Expectation values of a vector prepared by a unitary**: for `‖C Ω₀ - z Ω‖ ≤ ε`, `C` unitary
and `z` a phase, `|⟨Ω, A Ω⟩ - ⟨Ω₀, C* A C Ω₀⟩| ≤ 2 ε ‖A‖`. -/
theorem norm_expectation_sub_le_of_phase {C : Matrix n n ℂ} (hC : C ∈ unitary (Matrix n n ℂ))
    {Ω₀ Ω : EuclideanSpace ℂ n} (h1 : ‖Ω₀‖ = 1) (hΩ : ‖Ω‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) {ε : ℝ}
    (h : ‖toEuclideanLin C Ω₀ - z • Ω‖ ≤ ε) (A : Matrix n n ℂ) :
    ‖⟪Ω, toEuclideanLin A Ω⟫_ℂ - ⟪Ω₀, toEuclideanLin (Cᴴ * A * C) Ω₀⟫_ℂ‖ ≤ 2 * ε * ‖A‖ := by
  rw [norm_sub_rev] at h
  have h4 := norm_inner_toEuclideanLin_sub_le A (by rw [norm_smul, hz, hΩ, one_mul])
    (by rw [norm_toEuclideanLin_of_mem_unitary hC, h1]) h
  have h5 : ⟪z • Ω, toEuclideanLin A (z • Ω)⟫_ℂ = ⟪Ω, toEuclideanLin A Ω⟫_ℂ := by
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, hz]
    simp
  rwa [h5, inner_toEuclideanLin_eq, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply] at h4

/-- The ground energy of a gapped Hamiltonian is unique. -/
theorem HasGapAbove.eq {E' Δ' : ℝ} (h : HasGapAbove H E Δ) (h' : HasGapAbove H E' Δ') : E = E' := by
  have h1 := h.pos
  have h2 := h'.pos
  rcases h.eq_or_le E' h'.mem_spectrum with h3 | h3
  · exact h3.symm
  · rcases h'.eq_or_le E h.mem_spectrum with h4 | h4
    · exact h4
    · linarith

namespace IsUniformlyGappedPath

variable {H V U : ℝ → Matrix n n ℂ} {E : ℝ → ℝ} {Δ v : ℝ} {σ : ℝ≥0}

/-- **The flow of a ground vector.** The propagator `U` of the quasi-adiabatic generators carries
every unit ground vector `Ω₀` of `H(0)` to within `s (v/Δ) e^{-Δ² σ² / 2}` of a unit ground vector
of `H(s)`. The ground spaces may be degenerate. -/
theorem exists_mem_groundSpace_norm_sub_le (h : IsUniformlyGappedPath H V E Δ)
    (hU : IsPropagator (fun s ↦ quasiAdiabaticGenerator σ (H s) (V s)) U)
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, ‖V s‖ ≤ v) {Ω₀ : EuclideanSpace ℂ n}
    (hΩ₀ : Ω₀ ∈ groundSpace (H 0) (E 0)) (h1 : ‖Ω₀‖ = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ Ω ∈ groundSpace (H s) (E s), ‖Ω‖ = 1 ∧
      ‖toEuclideanLin (U s) Ω₀ - Ω‖ ≤ v / Δ * Real.exp (-(Δ * σ) ^ 2 / 2) * s := by
  obtain ⟨W, hW, hWP, hWU⟩ := h.exists_unitary_intertwining hU hv hs
  exact (h.hasGapAbove s hs).exists_mem_groundSpace_norm_sub_le hW hWP hWU hΩ₀ h1

/-- **The flow of a unique ground vector**: if the ground space of `H(s)` is spanned by the unit
vector `Ω`, then `‖U(s) Ω₀ - z Ω‖ ≤ s (v/Δ) e^{-Δ² σ² / 2}` with a phase `z`. -/
theorem exists_phase_norm_sub_le (h : IsUniformlyGappedPath H V E Δ)
    (hU : IsPropagator (fun s ↦ quasiAdiabaticGenerator σ (H s) (V s)) U)
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, ‖V s‖ ≤ v) {Ω₀ : EuclideanSpace ℂ n}
    (hΩ₀ : Ω₀ ∈ groundSpace (H 0) (E 0)) (h1 : ‖Ω₀‖ = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {Ω : EuclideanSpace ℂ n} (hΩ : ‖Ω‖ = 1)
    (hspan : groundSpace (H s) (E s) = Submodule.span ℂ {Ω}) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖toEuclideanLin (U s) Ω₀ - z • Ω‖ ≤ v / Δ * Real.exp (-(Δ * σ) ^ 2 / 2) * s := by
  obtain ⟨W, hW, hWP, hWU⟩ := h.exists_unitary_intertwining hU hv hs
  exact (h.hasGapAbove s hs).exists_phase_norm_sub_le hW hWP hWU hΩ₀ h1 hΩ hspan

/-- **The expectation values along the flow**:
`|⟨Ω, A Ω⟩ - ⟨Ω₀, U* A U Ω₀⟩| ≤ 2 s (v/Δ) e^{-Δ² σ² / 2} ‖A‖` for every observable `A`. -/
theorem norm_expectation_sub_le (h : IsUniformlyGappedPath H V E Δ)
    (hU : IsPropagator (fun s ↦ quasiAdiabaticGenerator σ (H s) (V s)) U)
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, ‖V s‖ ≤ v) {Ω₀ : EuclideanSpace ℂ n}
    (hΩ₀ : Ω₀ ∈ groundSpace (H 0) (E 0)) (h1 : ‖Ω₀‖ = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {Ω : EuclideanSpace ℂ n} (hΩ : ‖Ω‖ = 1)
    (hspan : groundSpace (H s) (E s) = Submodule.span ℂ {Ω}) (A : Matrix n n ℂ) :
    ‖⟪Ω, toEuclideanLin A Ω⟫_ℂ - ⟪Ω₀, toEuclideanLin ((U s)ᴴ * A * U s) Ω₀⟫_ℂ‖ ≤
      2 * (v / Δ * Real.exp (-(Δ * σ) ^ 2 / 2) * s) * ‖A‖ := by
  obtain ⟨z, hz, h2⟩ := h.exists_phase_norm_sub_le hU hv hΩ₀ h1 hs hΩ hspan
  exact norm_expectation_sub_le_of_phase
    (hU.mem_unitary (h.continuousOn_generator σ) (h.isSelfAdjoint_generator σ) hs) h1 hΩ hz h2 A

end IsUniformlyGappedPath

end ManyBody

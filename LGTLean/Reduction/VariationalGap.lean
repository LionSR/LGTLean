/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductGroundGap
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The gap as a bound of the energy of a trial state

Let a symmetric operator `H` on a finite-dimensional inner product space preserve the subspace `K`
and have a unique ground state in `K` with the gap `δ` (`ManyBody.HasGroundStateGap`). Then a unit
vector `φ ∈ K` whose energy exceeds the least one by at most `η` has the overlap
`δ (1 - |⟨Ω, φ⟩|²) ≤ η` with the ground state
(`ManyBody.HasGroundStateGap.exists_groundVector`).

The file mentions no gauge theory and belongs in QICLean.
-/

open scoped InnerProductSpace

namespace ManyBody

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]

/-- A symmetric operator that preserves `K` and whose eigenvalues with eigenvectors in `K` are at
least `r` has the mean value at least `r ‖y‖²` in `K`. -/
theorem mul_norm_sq_le_re_inner_of_eigenvalues {H : Module.End ℂ M} (hH : H.IsSymmetric)
    {K : Submodule ℂ M} (hK : ∀ x ∈ K, H x ∈ K) {r : ℝ}
    (hr : ∀ x ∈ K, x ≠ 0 → ∀ μ : ℝ, H x = (μ : ℂ) • x → r ≤ μ) {y : M} (hy : y ∈ K) :
    r * ‖y‖ ^ 2 ≤ (⟪y, H y⟫_ℂ).re := by
  have hS := hH.restrict_invariant hK
  set S := H.restrict hK with hSdef
  set b := hS.eigenvectorBasis rfl
  have h1 (i) : r ≤ hS.eigenvalues rfl i := by
    refine hr _ (b i).property (fun h ↦ b.orthonormal.ne_zero i (Subtype.ext h)) _ ?_
    exact congrArg Subtype.val (hS.apply_eigenvectorBasis rfl i)
  set x : K := ⟨y, hy⟩
  have h3 : ‖y‖ ^ 2 = ∑ i, ‖⟪b i, x⟫_ℂ‖ ^ 2 := (b.sum_sq_norm_inner_right x).symm
  have h4 : ⟪y, H y⟫_ℂ = ∑ i, ((hS.eigenvalues rfl i * ‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪x, S x⟫_ℂ = _
    rw [← b.sum_inner_mul_inner x (S x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hS (b i) x, hS.apply_eigenvectorBasis rfl i, inner_smul_left, ← inner_conj_symm x (b i)]
    have h5 := RCLike.conj_mul (⟪b i, x⟫_ℂ)
    have h6 : (starRingEnd ℂ) ((hS.eigenvalues rfl i : ℝ) : ℂ) = (hS.eigenvalues rfl i : ℝ) :=
      Complex.conj_ofReal _
    rw [Complex.ofReal_mul, Complex.ofReal_pow]
    refine (?_ : _ = ((hS.eigenvalues rfl i : ℝ) : ℂ) * _).trans (congrArg _ h5)
    change (starRingEnd ℂ) ⟪b i, x⟫_ℂ * ((starRingEnd ℂ) ((hS.eigenvalues rfl i : ℝ) : ℂ) *
      ⟪b i, x⟫_ℂ) = _
    rw [h6]
    ring
  rw [h3, h4, ← Complex.ofReal_sum, Complex.ofReal_re, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (h1 i) (sq_nonneg _)

/-- **The ground state and the energy of a trial state.** Let the symmetric operator `H` preserve
`K` and have a unique ground state in `K` with the gap `δ`. There is a unit vector `Ω ∈ K` with
`H Ω = E₀ Ω`, unique up to a phase, such that every unit vector `φ ∈ K` with
`⟨φ, H φ⟩ ≤ E₀ + η` satisfies `δ (1 - |⟨Ω, φ⟩|²) ≤ η`. -/
theorem HasGroundStateGap.exists_groundVector {H : Module.End ℂ M} (hH : H.IsSymmetric)
    {K : Submodule ℂ M} (hK : ∀ x ∈ K, H x ∈ K) {δ : ℝ}
    (h : HasGroundStateGap H K δ) :
    ∃ (E₀ : ℝ) (Ω : M), Ω ∈ K ∧ ‖Ω‖ = 1 ∧ H Ω = (E₀ : ℂ) • Ω ∧
      ∀ φ ∈ K, ‖φ‖ = 1 → ∀ η : ℝ, (⟪φ, H φ⟫_ℂ).re ≤ E₀ + η →
        δ * (1 - ‖⟪Ω, φ⟫_ℂ‖ ^ 2) ≤ η := by
  obtain ⟨E₀, Ω', hΩ', hΩ0, hE, hgap⟩ := h
  have hn : (‖Ω'‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hΩ0
  set Ω := (‖Ω'‖ : ℂ)⁻¹ • Ω' with hΩdef
  have hΩ1 : ‖Ω‖ = 1 := norm_smul_inv_norm hΩ0
  have hΩK : Ω ∈ K := K.smul_mem _ hΩ'
  have hEΩ : H Ω = (E₀ : ℂ) • Ω := by rw [hΩdef, map_smul, hE, smul_comm]
  have hin : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΩ1]; simp
  have hmul (c : ℂ) : c • Ω' = (c * ‖Ω'‖) • Ω := by
    rw [hΩdef, smul_smul, mul_assoc, mul_inv_cancel₀ hn, mul_one]
  refine ⟨E₀, Ω, hΩK, hΩ1, hEΩ, fun φ hφ hφ1 η hη ↦ ?_⟩
  clear_value Ω
  -- the part of the trial state orthogonal to the ground state
  set a := ⟪Ω, φ⟫_ℂ with ha
  set y := φ - a • Ω with hy
  have hyΩ : ⟪Ω, y⟫_ℂ = 0 := by rw [hy, inner_sub_right, inner_smul_right, hin, mul_one, sub_self]
  have hyΩ' : ⟪y, Ω⟫_ℂ = 0 := by rw [← inner_conj_symm, hyΩ, map_zero]
  have hyK : y ∈ K := K.sub_mem hφ (K.smul_mem _ hΩK)
  have hφy : φ = a • Ω + y := by rw [hy]; abel
  set K' := K ⊓ (ℂ ∙ Ω)ᗮ with hK'
  have hmem {x : M} : x ∈ K' ↔ x ∈ K ∧ ⟪Ω, x⟫_ℂ = 0 := by
    rw [hK', Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_right]
  have h1 := mul_norm_sq_le_re_inner_of_eigenvalues hH (K := K') (r := E₀ + δ) (y := y)
    (fun x hx ↦ by
      obtain ⟨h2, h3⟩ := hmem.1 hx
      refine hmem.2 ⟨hK x h2, ?_⟩
      rw [← hH Ω x, hEΩ, inner_smul_left, h3, mul_zero])
    (fun x hx hx0 μ hμ ↦ by
      obtain ⟨h2, h3⟩ := hmem.1 hx
      rcases hgap x h2 hx0 μ hμ with ⟨⟨c, hc⟩, -⟩ | ⟨s, hs, h4⟩
      · refine absurd ?_ hx0
        have h5 : x = (c * ‖Ω'‖) • Ω := hc.trans (hmul c)
        rw [h5, inner_smul_right, hin, mul_one] at h3
        rw [h5, h3, zero_smul]
      · rwa [Complex.ofReal_inj.1 hs])
    (hmem.2 ⟨hyK, hyΩ⟩)
  have hnorm : ‖a‖ ^ 2 + ‖y‖ ^ 2 = 1 := by
    have h2 : ⟪φ, φ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hφ1]; simp
    rw [hφy, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, hin, hyΩ, hyΩ', mul_zero, mul_zero, mul_one, zero_add,
      add_zero, inner_self_eq_norm_sq_to_K, RCLike.conj_mul] at h2
    have h3 := congrArg Complex.re h2
    rw [← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← RCLike.ofReal_add] at h3
    exact h3
  have hen : (⟪φ, H φ⟫_ℂ).re = E₀ * ‖a‖ ^ 2 + (⟪y, H y⟫_ℂ).re := by
    have h2 : ⟪Ω, H y⟫_ℂ = 0 := by rw [← hH Ω y, hEΩ, inner_smul_left, hyΩ, mul_zero]
    have h3 : (starRingEnd ℂ) a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]; exact RCLike.conj_mul a
    have h4 : ⟪φ, H φ⟫_ℂ = ((E₀ * ‖a‖ ^ 2 : ℝ) : ℂ) + ⟪y, H y⟫_ℂ := by
      rw [hφy, map_add, map_smul, hEΩ]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h2, hin, hyΩ']
      rw [Complex.ofReal_mul, ← h3]
      ring
    rw [h4, Complex.add_re, Complex.ofReal_re]
  rw [hen] at hη
  have h5 : ‖y‖ ^ 2 = 1 - ‖a‖ ^ 2 := by linarith
  rw [h5] at h1
  linarith

end ManyBody

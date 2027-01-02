/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Complex.Basic

/-!
# One level below an energy means a gap

`LGT.le_inner_of_finrank_le_one`: let `T` be a symmetric operator with an eigenvector `f` for the
lowest eigenvalue `E₀`, and let every space of vectors with a mean energy below `E₀ + g` have
dimension at most one. Then every vector orthogonal to `f` has at least the mean energy `E₀ + g`.
-/

open scoped InnerProductSpace

namespace LGT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **One level means a gap.** -/
theorem le_inner_of_finrank_le_one {T : H →ₗ[ℂ] H} (hT : T.IsSymmetric) {E₀ g : ℝ} (hg : 0 < g)
    {f : H} (hf0 : f ≠ 0) (hf : T f = (E₀ : ℂ) • f)
    (h : ∀ W : Submodule ℂ H, (∀ x ∈ W, x ≠ 0 → RCLike.re ⟪x, T x⟫_ℂ < (E₀ + g) * ‖x‖ ^ 2) →
      Module.finrank ℂ W ≤ 1) {f' : H} (hort : ⟪f, f'⟫_ℂ = 0) :
    (E₀ + g) * ‖f'‖ ^ 2 ≤ RCLike.re ⟪f', T f'⟫_ℂ := by
  by_contra! hlt
  have hf' : f' ≠ 0 := fun h0 ↦ by
    rw [h0] at hlt
    simp at hlt
  have hort' : ⟪f', f⟫_ℂ = 0 := inner_eq_zero_symm.1 hort
  have h1 : ⟪f, T f⟫_ℂ = ((E₀ * ‖f‖ ^ 2 : ℝ) : ℂ) := by
    rw [hf, inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have h2 : ⟪f', T f⟫_ℂ = 0 := by rw [hf, inner_smul_right, hort', mul_zero]
  have h3 : ⟪f, T f'⟫_ℂ = 0 := by
    rw [← hT f f']
    exact inner_eq_zero_symm.1 h2
  have hind : LinearIndependent ℂ ![f, f'] := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℂ) (fun i ↦ ?_) fun i j hij ↦ ?_
    · fin_cases i
      exacts [hf0, hf']
    · fin_cases i <;> fin_cases j
      exacts [(hij rfl).elim, hort, hort', (hij rfl).elim]
  have h4 := finrank_span_eq_card hind
  have h5 := h (Submodule.span ℂ (Set.range ![f, f'])) fun x hx hx0 ↦ ?_
  · rw [h4] at h5
    simp at h5
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union] at hx
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 hx
  have hn : ∀ z : ℂ, z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [RCLike.mul_conj]
    push_cast
    rfl
  have h6 : RCLike.re ⟪c • f + d • f', T (c • f + d • f')⟫_ℂ =
      ‖c‖ ^ 2 * (E₀ * ‖f‖ ^ 2) + ‖d‖ ^ 2 * RCLike.re ⟪f', T f'⟫_ℂ := by
    rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, h1, h2, h3, mul_zero, add_zero, zero_add]
    rw [← mul_assoc, ← mul_assoc, hn, hn, ← Complex.ofReal_mul, map_add]
    exact congrArg₂ (· + ·) (Complex.ofReal_re _) (Complex.re_ofReal_mul _ _)
  have h7 : ‖c • f + d • f'‖ ^ 2 = ‖c‖ ^ 2 * ‖f‖ ^ 2 + ‖d‖ ^ 2 * ‖f'‖ ^ 2 := by
    have h8 := norm_add_sq (𝕜 := ℂ) (c • f) (d • f')
    rw [inner_smul_left, inner_smul_right, hort, mul_zero, mul_zero, map_zero, mul_zero, add_zero,
      norm_smul, norm_smul, mul_pow, mul_pow] at h8
    exact h8
  rw [h6, h7]
  have hfn : 0 < ‖f‖ ^ 2 := by have := norm_pos_iff.2 hf0; positivity
  by_cases hd : d = 0
  · have hc : 0 < ‖c‖ ^ 2 := by
      have : c ≠ 0 := fun hc ↦ hx0 (by rw [hc, hd, zero_smul, zero_smul, add_zero])
      have := norm_pos_iff.2 this
      positivity
    rw [hd, norm_zero]
    have := mul_pos hc hfn
    nlinarith
  · have hd' : 0 < ‖d‖ ^ 2 := by have := norm_pos_iff.2 hd; positivity
    have h9 := mul_lt_mul_of_pos_left hlt hd'
    have h10 : 0 ≤ ‖c‖ ^ 2 * ‖f‖ ^ 2 := by positivity
    nlinarith

end LGT

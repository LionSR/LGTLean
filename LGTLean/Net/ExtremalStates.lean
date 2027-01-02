/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.State
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Complex.Order

/-!
# Invariant states with decaying correlations are extremal

Let `τ_i`, `i ∈ ι`, be maps of a normed star algebra into itself, for example the translations of a
lattice, and `ω` a state with `ω(τ_i(X)) = ω(X)`.

* `ManyBody.IsState.norm_apply_sq_le`: `|ω(D)|² ≤ ω(D* D)`.
* `ManyBody.IsState.norm_sub_sq_le`: let `t ω'(Y* Y) ≤ ω(Y* Y)` for all `Y`. If
  `x_0, x_1, …` have the means of `X` in both states and covariances in `ω` of at most `ε`,
  and of at most `M` on the diagonal, then `t |ω'(X) - ω(X)|² ≤ M / N + ε` for every `N ≥ 1`.
* `ManyBody.IsState.mem_extremePoints`: **if for every `X` in a dense set some images of `X` under
  the `τ_i` have covariances that are as small as desired, then `ω` is an extreme point of the set
  of the invariant states**: it is not a mixture of two other ones.

The proof is the standard one: the mean of many images of `X` has small fluctuations in `ω`, hence
also in every state that is a part of `ω`.
-/

open Filter Topology Finset
open scoped ComplexOrder ComplexConjugate

noncomputable section

namespace ManyBody

variable {𝒬 : Type*} [NormedRing 𝒬] [NormedAlgebra ℂ 𝒬] [StarRing 𝒬] [StarModule ℂ 𝒬]
  {ω ω' : 𝒬 →L[ℂ] ℂ}

/-- The value of a state on `(D + c)* (D + c)`. -/
theorem IsState.apply_star_add_mul (h : IsState ω) (D : 𝒬) (c : ℂ) :
    ω (star (D + c • 1) * (D + c • 1)) =
      ω (star D * D) + c * ω (star D) + conj c * ω D + conj c * c := by
  have h1 : star (D + c • 1) * (D + c • 1) =
      star D * D + c • star D + conj c • D + (conj c * c) • (1 : 𝒬) := by
    simp only [star_add, star_smul, star_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, smul_add, smul_smul, starRingEnd_apply]
    rw [mul_comm c (star c)]
    abel
  rw [h1]
  simp only [map_add, map_smul, smul_eq_mul, h.map_one, mul_one]

/-- A state is hermitian. -/
theorem IsState.map_star (h : IsState ω) (D : 𝒬) : ω (star D) = conj (ω D) := by
  have h0 := (Complex.le_def.1 (h.nonneg D)).2
  have h1 := (Complex.le_def.1 (h.nonneg (D + (1 : ℂ) • 1))).2
  have h2 := (Complex.le_def.1 (h.nonneg (D + Complex.I • 1))).2
  rw [h.apply_star_add_mul] at h1 h2
  simp at h0 h1 h2
  apply Complex.ext
  · simp
    linarith
  · simp
    linarith

/-- **The square of the mean is at most the mean of the square.** -/
theorem IsState.norm_apply_sq_le (h : IsState ω) (D : 𝒬) :
    ‖ω D‖ ^ 2 ≤ (ω (star D * D)).re := by
  have h1 := (Complex.le_def.1 (h.nonneg (D + (-ω D) • 1))).1
  rw [h.apply_star_add_mul, h.map_star] at h1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp at h1
  linarith

/-- **The variance of a mean of `N` elements.** -/
theorem IsState.norm_sub_sq_le (h : IsState ω) (h' : IsState ω') {t : ℝ} (ht : 0 ≤ t)
    (hle : ∀ Y, t * (ω' (star Y * Y)).re ≤ (ω (star Y * Y)).re) {X : 𝒬} {x : ℕ → 𝒬}
    (h1 : ∀ n, ω (x n) = ω X) (h2 : ∀ n, ω' (x n) = ω' X) {M ε : ℝ} (hε : 0 ≤ ε)
    (hM : ∀ n, ‖ω (star (x n) * x n) - conj (ω X) * ω X‖ ≤ M)
    (hc : ∀ m n, m ≠ n → ‖ω (star (x m) * x n) - conj (ω X) * ω X‖ ≤ ε) {N : ℕ} (hN : 0 < N) :
    t * ‖ω' X - ω X‖ ^ 2 ≤ M / N + ε := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set D : 𝒬 := ∑ n ∈ range N, (x n - ω X • 1) with hD
  have hD' : ω' D = N * (ω' X - ω X) := by
    rw [hD, map_sum, sum_congr rfl fun n _ ↦ show ω' (x n - ω X • 1) = ω' X - ω X by
      rw [map_sub, map_smul, h2, h'.map_one, smul_eq_mul, mul_one], sum_const, card_range,
      nsmul_eq_mul]
  have hcov : ∀ m n, ω (star (x m - ω X • 1) * (x n - ω X • 1)) =
      ω (star (x m) * x n) - conj (ω X) * ω X := fun m n ↦ by
    have h3 : star (x m - ω X • 1) * (x n - ω X • 1) = star (x m) * x n - ω X • star (x m) -
        conj (ω X) • x n + (conj (ω X) * ω X) • (1 : 𝒬) := by
      simp only [star_sub, star_smul, star_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
        one_mul, mul_one, smul_sub, smul_smul, starRingEnd_apply]
      rw [mul_comm (ω X) (star (ω X))]
      abel
    rw [h3]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, h.map_one, h.map_star, h1]
    ring
  have hωD : (ω (star D * D)).re ≤ N * M + N ^ 2 * ε := by
    have h3 : ω (star D * D) = ∑ m ∈ range N, ∑ n ∈ range N,
        (ω (star (x m) * x n) - conj (ω X) * ω X) := by
      rw [hD, star_sum, sum_mul_sum, map_sum]
      exact sum_congr rfl fun m _ ↦ by rw [map_sum]; exact sum_congr rfl fun n _ ↦ hcov m n
    rw [h3]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have h4 : ∀ m ∈ range N, ‖∑ n ∈ range N, (ω (star (x m) * x n) - conj (ω X) * ω X)‖ ≤
        M + N * ε := fun m hm ↦ by
      rw [← add_sum_erase _ _ hm]
      refine (norm_add_le _ _).trans (add_le_add (hM m) ((norm_sum_le _ _).trans ?_))
      refine (sum_le_sum fun n hn ↦ hc m n (ne_of_mem_erase hn).symm).trans ?_
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hε
      exact_mod_cast (card_erase_le).trans (card_range N).le
    refine (sum_le_sum h4).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    ring
  have h5 := (mul_le_mul_of_nonneg_left (h'.norm_apply_sq_le D) ht).trans ((hle D).trans hωD)
  rw [hD', norm_mul, Complex.norm_natCast, mul_pow] at h5
  have h6 : (M / N + ε) * (N : ℝ) ^ 2 = N * M + N ^ 2 * ε := by
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hN' 2)
  rw [h6]
  linarith

/-- **Decaying correlations make an invariant state extremal.** -/
theorem IsState.mem_extremePoints {ι : Type*} {τ : ι → 𝒬 → 𝒬} (h : IsState ω)
    (hinv : ∀ i X, ω (τ i X) = ω X) {S : Set 𝒬} (hS : Dense S)
    (hmix : ∀ X ∈ S, ∃ M : ℝ, ∀ ε > 0, ∃ i : ℕ → ι,
      (∀ n, ‖ω (star (τ (i n) X) * τ (i n) X) - conj (ω X) * ω X‖ ≤ M) ∧
      ∀ m n, m ≠ n → ‖ω (star (τ (i m) X) * τ (i n) X) - conj (ω X) * ω X‖ ≤ ε) :
    ω ∈ Set.extremePoints ℝ {ρ : 𝒬 →L[ℂ] ℂ | IsState ρ ∧ ∀ i X, ρ (τ i X) = ρ X} := by
  refine mem_extremePoints_iff_left.2 ⟨⟨h, hinv⟩, fun ω₁ h₁ ω₂ h₂ hseg ↦ ?_⟩
  obtain ⟨t, s, ht, hs, -, hts⟩ := hseg
  have hle : ∀ Y, t * (ω₁ (star Y * Y)).re ≤ (ω (star Y * Y)).re := fun Y ↦ by
    have h3 := (Complex.le_def.1 (h₂.1.nonneg Y)).1
    rw [← hts]
    simp only [add_apply, smul_apply, Complex.add_re,
      Complex.smul_re, smul_eq_mul]
    have := mul_nonneg hs.le h3
    linarith
  refine ContinuousLinearMap.ext fun X ↦ congrFun (Continuous.ext_on hS ω₁.continuous ω.continuous
    fun X hX ↦ ?_) X
  obtain ⟨M, hM⟩ := hmix X hX
  have h3 : t * ‖ω₁ X - ω X‖ ^ 2 ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨i, hi1, hi2⟩ := hM ε hε
    refine ge_of_tendsto (x := atTop) (f := fun N : ℕ ↦ M / N + ε)
      ((tendsto_const_div_atTop_nhds_zero_nat M).add_const ε) ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact h.norm_sub_sq_le h₁.1 ht.le hle (fun n ↦ hinv _ X) (fun n ↦ h₁.2 _ X) hε.le hi1 hi2 hN
  have h4 : ‖ω₁ X - ω X‖ ^ 2 ≤ 0 := by
    by_contra h5
    exact absurd h3 (not_le.2 (mul_pos ht (not_le.1 h5)))
  have h5 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h4 (sq_nonneg _))
  exact sub_eq_zero.1 (norm_eq_zero.1 h5)

end ManyBody

end

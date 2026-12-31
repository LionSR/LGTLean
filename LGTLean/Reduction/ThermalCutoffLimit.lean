/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThermalCompression
import LGTLean.Reduction.BoxCompression

/-!
# Positivity of Gibbs states from truncated Hamiltonians

Let `ρ` be the Gibbs state of `H = u + T` on a closed subspace of `ℓ²(Z)`, `u ≥ 0` a function and
`T` bounded and self-adjoint (`LGT.IsThermalFamily`). For a finite set `A` of basis states let `H_A`
and `O_A` be the matrices of `H` and `O` between them, and `P_A` the projection onto the vectors of
the subspace with support in `A`.

If `tr (P_A e^{-β H_A} O_A) ≥ 0` for finite sets `A` that contain any given finite set, then
`tr (ρ O) ≥ 0` (`LGT.IsThermalFamily.nonneg_of_cutoffs`). This is a consequence of the bound
`LGT.IsThermalFamily.norm_expectation_sub_trace_le`. It is used to prove reflection positivity,
which holds for finite matrices, for links with infinitely many states.

This file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody Matrix Filter Topology
open scoped InnerProductSpace lp ComplexOrder

noncomputable section

universe w

namespace LGT

namespace IsThermalFamily

variable {Z η : Type*} {u : Z → ℝ} {T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {β : ℝ} {ψ : η → ℓ²(Z, ℂ)}
  {lam p : η → ℝ} {z : ℝ}

/-- **A Gibbs state has little weight outside a large finite set of basis states.** -/
theorem exists_finset_weight_le (h : IsThermalFamily u T β ψ lam p z) {t : ℝ} (ht : 0 < t) :
    ∃ F : Finset Z, ∀ {A : Type*} [Fintype A] (j : A ↪ Z), (∀ x ∈ F, (∃ k, ψ k x ≠ 0) →
      x ∈ Set.range j) → ∑' k, p k * (1 - ∑ a, ‖ψ k (j a)‖ ^ 2) ≤ t := by
  classical
  set s := min t 1 / 2 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 / 2 := by
    have := min_le_right t 1
    linarith
  have hst : 2 * s ≤ t := by
    have := min_le_left t 1
    linarith
  have h1 : ∀ k, HasSum (fun x ↦ ‖ψ k x‖ ^ 2) 1 := fun k ↦ by
    have h2 := LGT.FluxTail.hasSum_norm_sq (ψ k)
    rwa [h.orthonormal.1 k, one_pow] at h2
  have h2 : ∀ k, ∃ F : Finset Z, 1 - s ≤ ∑ x ∈ F, ‖ψ k x‖ ^ 2 := fun k ↦
    ((h1 k).eventually (eventually_ge_nhds (by linarith : 1 - s < 1))).exists
  choose Fk hFk using h2
  obtain ⟨K, hK⟩ := (h.hasSum.eventually (eventually_ge_nhds (by linarith : 1 - s < 1))).exists
  refine ⟨K.biUnion Fk, fun {A} _ j hj ↦ ?_⟩
  have hle : ∀ k, ∑ a, ‖ψ k (j a)‖ ^ 2 ≤ 1 := fun k ↦ by
    have h3 := sum_le_hasSum (Finset.univ.map j) (fun x _ ↦ by positivity) (h1 k)
    rwa [Finset.sum_map] at h3
  have hge : ∀ k ∈ K, 1 - s ≤ ∑ a, ‖ψ k (j a)‖ ^ 2 := fun k hk ↦ by
    refine (hFk k).trans ?_
    rw [← Finset.sum_map Finset.univ j fun x ↦ ‖ψ k x‖ ^ 2]
    refine (Finset.sum_filter_ne_zero _).symm.le.trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun _ _ _ ↦ by positivity)
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    obtain ⟨a, ha⟩ := hj x (Finset.mem_biUnion.2 ⟨k, hk, hx1⟩) ⟨k, fun h0 ↦ hx2 (by simp [h0])⟩
    exact Finset.mem_map.2 ⟨a, Finset.mem_univ a, ha⟩
  have h3 : HasSum (fun k ↦ p k - if k ∈ K then p k * (1 - s) else 0)
      (1 - ∑ k ∈ K, p k * (1 - s)) := by
    refine h.hasSum.sub ?_
    have h4 : HasSum (fun k ↦ if k ∈ K then p k * (1 - s) else 0)
        (∑ k ∈ K, if k ∈ K then p k * (1 - s) else 0) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ ite_eq_right hk
    rwa [Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk] at h4
  have h4 : ∀ k, p k * (1 - ∑ a, ‖ψ k (j a)‖ ^ 2) ≤
      p k - if k ∈ K then p k * (1 - s) else 0 := fun k ↦ by
    have hp := (h.weight_pos k).le
    split_ifs with hk
    · nlinarith [mul_le_mul_of_nonneg_left (hge k hk) hp]
    · have : 0 ≤ ∑ a, ‖ψ k (j a)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ by positivity
      nlinarith [mul_nonneg hp this]
  have h5 : Summable fun k ↦ p k * (1 - ∑ a, ‖ψ k (j a)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (h.weight_pos k).le (sub_nonneg.2 (hle k))) h4
      h3.summable
  refine (h5.tsum_le_tsum h4 h3.summable).trans ?_
  rw [h3.tsum_eq, ← Finset.sum_mul]
  nlinarith

/-- **Positivity from truncated Hamiltonians.** -/
theorem nonneg_of_cutoffs (h : IsThermalFamily u T β ψ lam p z) (hu : ∀ x, 0 ≤ u x)
    (hT : IsSelfAdjoint T) (hβ : 0 < β) {O : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}
    (hA : ∀ F : Finset Z, ∃ (A : Type w) (_ : Fintype A) (_ : DecidableEq A) (j : A ↪ Z)
      (P : Matrix A A ℂ), (∀ x ∈ F, (∃ k, ψ k x ≠ 0) → x ∈ Set.range j) ∧ P.IsHermitian ∧
        P * P = P ∧ Commute P (diagonal (fun a ↦ (u (j a) : ℂ)) + compressMatrix j T) ∧
        (∀ k, P *ᵥ (fun a ↦ ψ k (j a)) = fun a ↦ ψ k (j a)) ∧
        (∀ g : A → ℂ, P *ᵥ g = g →
          HasSum (fun k ↦ ‖⟪ψ k, finiteL2 j g⟫_ℂ‖ ^ 2) (‖finiteL2 j g‖ ^ 2)) ∧
        0 ≤ (P * NormedSpace.exp (-(β • (diagonal (fun a ↦ (u (j a) : ℂ)) + compressMatrix j T))) *
          compressMatrix j O).trace) {x : ℂ}
    (hx : HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, O (ψ k)⟫_ℂ) x) : 0 ≤ x := by
  classical
  -- approximation by nonnegative numbers
  have key : ∀ t : ℝ, 0 < t → t < 1 → ∃ y : ℂ, 0 ≤ y ∧
      ‖x - y‖ ≤ 2 * ‖O‖ * √(2 * t + β * ‖T‖ * √t) := fun t ht ht1 ↦ by
    obtain ⟨F, hF⟩ := h.exists_finset_weight_le ht
    obtain ⟨A, _, _, j, P, hj, hP, hP2, hPH, hPψ, hPφ, hpos⟩ := hA F
    set H := diagonal (fun a ↦ (u (j a) : ℂ)) + compressMatrix j T with hH
    have hHh : H.IsHermitian := by
      refine IsHermitian.add ?_ ?_
      · rw [IsHermitian, diagonal_conjTranspose]
        congr 1
        funext a
        simp
      · rw [IsHermitian, conjTranspose_compressMatrix, hT.adjoint_eq]
    obtain ⟨h1, h2⟩ := h.norm_expectation_sub_trace_le hu hT hβ j hH hHh hP hP2 hPH hPψ hPφ ht ht1
      (hF j hj)
    refine ⟨_, ?_, h2 O hx⟩
    have h3 : (P * NormedSpace.exp (-(β • H))).IsHermitian := by
      have h4 : (NormedSpace.exp (-(β • H))).IsHermitian := by
        refine IsHermitian.exp ?_
        rw [IsHermitian, conjTranspose_neg, conjTranspose_smul, hHh.eq]
        simp
      have h5 : Commute P (NormedSpace.exp (-(β • H))) :=
        ((hPH.smul_right β).neg_right).exp_right
      rw [IsHermitian, conjTranspose_mul, h4.eq, hP.eq, h5.eq]
    have h4 : 0 ≤ (P * NormedSpace.exp (-(β • H))).trace := by
      rw [Complex.le_def]
      refine ⟨h1.le, ?_⟩
      have h5 := congrArg Complex.im (trace_conjTranspose (P * NormedSpace.exp (-(β • H))))
      rw [h3.eq] at h5
      simp only [Complex.star_def, Complex.conj_im] at h5
      simp only [Complex.zero_im]
      linarith
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 h4) hpos
  -- the limit
  have hlim : Tendsto (fun n : ℕ ↦ 2 * ‖O‖ * √(2 * (1 / ((n : ℝ) + 2)) +
      β * ‖T‖ * √(1 / ((n : ℝ) + 2)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h2.congr fun n ↦ ?_
      simp only [Function.comp_apply]
      push_cast
      ring
    have h2 := (((h1.const_mul 2).add ((h1.sqrt).const_mul (β * ‖T‖))).sqrt).const_mul (2 * ‖O‖)
    simpa using h2
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 2) := fun n ↦ by positivity
  have hlt : ∀ n : ℕ, 1 / ((n : ℝ) + 2) < 1 := fun n ↦ by
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  choose y hy0 hy using fun n : ℕ ↦ key _ (hpos n) (hlt n)
  have hy1 : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
    rw [norm_sub_rev]
    exact hy n
  exact ge_of_tendsto' hy1 hy0

end IsThermalFamily

end LGT

end

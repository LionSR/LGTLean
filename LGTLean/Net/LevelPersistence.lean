/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A state near two close levels does not move

Let `T` be a symmetric operator on a finite-dimensional Hilbert space, with the lowest mean `E₀`.

* `LGT.LevelPersistence.exists_near_levels`: if a plane of states has means at most `E₀ + δ`, at
  most two levels are below `E₀ + g`, `δ < g`, and `f` is normalized with the mean at most `E₀ + ε`,
  then `f` is at the distance at most `√(ε/g)` from a vector `u` with `‖T u - E₀ u‖ ≤ δ ‖u‖`.
* `LGT.LevelPersistence.norm_solution_sub_le`: a solution of `ψ' = - i T_t ψ`, with symmetric
  operators `T_t`, moves away from `e^{-i E₀ t} u` at most with the speed `‖T_t u - E₀ u‖`.
* `LGT.LevelPersistence.norm_persist_le`: **the two together**: if `T_t - T` has the norm at most
  `r t` on all vectors, then `‖ψ t - e^{-i E₀ t} f‖ ≤ 2 √(ε/g) + δ t + ∫ r`.
-/

open Finset MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace LGT.LevelPersistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Two levels -/

section Levels

variable [FiniteDimensional ℂ H] {T : H →ₗ[ℂ] H} (hT : T.IsSymmetric)

/-- The mean in terms of the eigenvalues. -/
theorem mean_eq {n : ℕ} (hn : Module.finrank ℂ H = n) (f : H) : RCLike.re ⟪f, T f⟫_ℂ =
    ∑ i, hT.eigenvalues hn i * ‖⟪hT.eigenvectorBasis hn i, f⟫_ℂ‖ ^ 2 := by
  have h1 := (hT.eigenvectorBasis hn).sum_inner_mul_inner f (T f)
  rw [← h1, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← hT, hT.apply_eigenvectorBasis, inner_smul_left, ← inner_conj_symm f]
  have h2 : ∀ (c : ℝ) (z : ℂ), RCLike.re
      ((starRingEnd ℂ) z * ((starRingEnd ℂ) ((c : ℝ) : ℂ) * z)) = c * ‖z‖ ^ 2 := fun c z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  exact h2 _ _

theorem sum_sq_eq {n : ℕ} (hn : Module.finrank ℂ H = n) (f : H) :
    ∑ i, ‖⟪hT.eigenvectorBasis hn i, f⟫_ℂ‖ ^ 2 = ‖f‖ ^ 2 :=
  (hT.eigenvectorBasis hn).sum_sq_norm_inner_right f

include hT in
/-- **Only two eigenvalues are low, and they are near `E₀`.** -/
theorem eigenvalue_le_of_plane {n : ℕ} (hn : Module.finrank ℂ H = n) {E₀ δ g : ℝ}
    (hδ : δ < g) {W : Submodule ℂ H} (hW : Module.finrank ℂ W = 2)
    (hWl : ∀ f ∈ W, RCLike.re ⟪f, T f⟫_ℂ ≤ (E₀ + δ) * ‖f‖ ^ 2)
    (htwo : ∀ W : Submodule ℂ H, (∀ f ∈ W, f ≠ 0 →
      RCLike.re ⟪f, T f⟫_ℂ < (E₀ + g) * ‖f‖ ^ 2) → Module.finrank ℂ W ≤ 2)
    {i₀ : Fin n} (hi : hT.eigenvalues hn i₀ < E₀ + g) :
    hT.eigenvalues hn i₀ ≤ E₀ + δ := by
  classical
  set b := hT.eigenvectorBasis hn with hb
  set μ := hT.eigenvalues hn with hμ
  set I : Finset (Fin n) := univ.filter fun i ↦ μ i < E₀ + g with hI
  set K : Finset (Fin n) := univ.filter fun i ↦ μ i ≤ E₀ + δ with hK
  -- at most two eigenvalues are below `E₀ + g`
  have hI2 : #I ≤ 2 := by
    have hind : LinearIndependent ℂ fun i : I ↦ b i :=
      b.orthonormal.linearIndependent.comp _ Subtype.val_injective
    have h1 := finrank_span_eq_card hind
    rw [Fintype.card_coe] at h1
    rw [← h1]
    refine htwo _ fun x hx hx0 ↦ ?_
    have h2 : ∀ j ∉ I, ⟪b j, x⟫_ℂ = 0 := fun j hj ↦ by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact b.orthonormal.2 fun h ↦ hj (h ▸ i.property)
      | zero => simp
      | add x y _ _ hx hy =>
        rw [inner_add_right]
        by_cases h3 : x = 0
        · by_cases h4 : y = 0
          · simp [h3, h4]
          · simp [h3, hy h4]
        · by_cases h4 : y = 0
          · simp [h4, hx h3]
          · simp [hx h3, hy h4]
      | smul c x _ hx =>
        rw [inner_smul_right]
        by_cases h3 : x = 0
        · simp [h3]
        · rw [hx h3, mul_zero]
    rw [mean_eq hT hn, ← sum_sq_eq hT hn x, mul_sum]
    obtain ⟨j, hj⟩ : ∃ j, ⟪b j, x⟫_ℂ ≠ 0 := by
      by_contra! h3
      refine hx0 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_))
      rw [← sum_sq_eq hT hn x]
      exact sum_eq_zero fun i _ ↦ by rw [← hb, h3 i]; simp
    refine sum_lt_sum (fun i _ ↦ ?_) ⟨j, mem_univ j, ?_⟩
    · by_cases h3 : i ∈ I
      · exact mul_le_mul_of_nonneg_right (mem_filter.1 h3).2.le (sq_nonneg _)
      · rw [← hb, h2 i h3]
        simp
    · have h3 : j ∈ I := by_contra fun h3 ↦ hj (h2 j h3)
      exact mul_lt_mul_of_pos_right (mem_filter.1 h3).2 (by
        have := norm_pos_iff.2 hj
        exact pow_pos this 2)
  -- two eigenvalues are at most `E₀ + δ`
  have hK2 : 2 ≤ #K := by
    by_contra! h1
    set A : W →ₗ[ℂ] (K → ℂ) := LinearMap.pi fun i ↦ (innerₛₗ ℂ (b i)).comp W.subtype with hA
    have h2 : LinearMap.ker A ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
      rw [hW, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
      exact h1)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
    have h3 : ∀ i ∈ K, ⟪b i, (x : H)⟫_ℂ = 0 := fun i hi ↦
      congrFun (LinearMap.mem_ker.1 hx) ⟨i, hi⟩
    have h4 := hWl x x.property
    have hx0' : (x : H) ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
    rw [mean_eq hT hn, ← sum_sq_eq hT hn (x : H), mul_sum] at h4
    obtain ⟨j, hj⟩ : ∃ j, ⟪b j, (x : H)⟫_ℂ ≠ 0 := by
      by_contra! h3
      refine hx0' (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_))
      rw [← sum_sq_eq hT hn (x : H)]
      exact sum_eq_zero fun i _ ↦ by rw [← hb, h3 i]; simp
    refine h4.not_gt (sum_lt_sum (fun i _ ↦ ?_) ⟨j, mem_univ j, ?_⟩)
    · by_cases h5 : i ∈ K
      · rw [← hb, h3 i h5]
        simp
      · have h6 : ¬ μ i ≤ E₀ + δ := fun h ↦ h5 (mem_filter.2 ⟨mem_univ _, h⟩)
        exact mul_le_mul_of_nonneg_right (not_le.1 h6).le (sq_nonneg _)
    · have h5 : j ∉ K := fun h ↦ hj (h3 j h)
      have h6 : ¬ μ j ≤ E₀ + δ := fun h ↦ h5 (mem_filter.2 ⟨mem_univ _, h⟩)
      exact mul_lt_mul_of_pos_right (not_le.1 h6) (pow_pos (norm_pos_iff.2 hj) 2)
  have hKI : K = I := by
    refine eq_of_subset_of_card_le (fun i hi ↦ ?_) (hI2.trans hK2)
    have h1 := (mem_filter.1 hi).2
    exact mem_filter.2 ⟨mem_univ _, by linarith⟩
  have h1 : i₀ ∈ I := mem_filter.2 ⟨mem_univ _, hi⟩
  rw [← hKI] at h1
  exact (mem_filter.1 h1).2

include hT in
/-- **A state of low energy is near two levels that are close to each other.** -/
theorem exists_near_levels {E₀ δ ε g : ℝ} (hlow : ∀ f, E₀ * ‖f‖ ^ 2 ≤ RCLike.re ⟪f, T f⟫_ℂ)
    (hδ : δ < g) (hδ0 : 0 ≤ δ) {W : Submodule ℂ H} (hW : Module.finrank ℂ W = 2)
    (hWl : ∀ f ∈ W, RCLike.re ⟪f, T f⟫_ℂ ≤ (E₀ + δ) * ‖f‖ ^ 2)
    (htwo : ∀ W : Submodule ℂ H, (∀ f ∈ W, f ≠ 0 →
      RCLike.re ⟪f, T f⟫_ℂ < (E₀ + g) * ‖f‖ ^ 2) → Module.finrank ℂ W ≤ 2)
    {f : H} (hf : ‖f‖ = 1) (hε : RCLike.re ⟪f, T f⟫_ℂ ≤ E₀ + ε) :
    ∃ u : H, ‖f - u‖ ≤ √(ε / g) ∧ ‖u‖ ≤ 1 ∧ ‖T u - (E₀ : ℂ) • u‖ ≤ δ * ‖u‖ := by
  classical
  have hg : 0 < g := hδ0.trans_lt hδ
  set n := Module.finrank ℂ H with hn
  set b := hT.eigenvectorBasis hn.symm with hb
  set μ := hT.eigenvalues hn.symm with hμ
  have hTb : ∀ i, T (b i) = (μ i : ℂ) • b i := hT.apply_eigenvectorBasis hn.symm
  have hμ0 : ∀ i, E₀ ≤ μ i := fun i ↦ by
    have h1 := hlow (b i)
    rw [hTb, inner_smul_right, inner_self_eq_norm_sq_to_K, b.norm_eq_one] at h1
    simpa using h1
  set I : Finset (Fin n) := univ.filter fun i ↦ μ i < E₀ + g with hI
  have hKI : ∀ i ∈ I, μ i ≤ E₀ + δ := fun i hi ↦
    eigenvalue_le_of_plane hT hn.symm hδ hW hWl htwo (mem_filter.1 hi).2
  -- the part of `f` in these levels
  set u : H := ∑ i ∈ I, ⟪b i, f⟫_ℂ • b i with hu
  have hbu : ∀ i, ⟪b i, u⟫_ℂ = if i ∈ I then ⟪b i, f⟫_ℂ else 0 := fun i ↦ by
    simp [hu, inner_sum, inner_smul_right, b.inner_eq_ite]
  refine ⟨u, ?_, ?_, ?_⟩
  · rw [← Real.sqrt_sq (norm_nonneg (f - u))]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hg, ← sum_sq_eq hT hn.symm (f - u), sum_mul]
    have h1 := sum_sq_eq hT hn.symm f
    rw [hf, one_pow] at h1
    rw [mean_eq hT hn.symm] at hε
    have h2 : ∑ i, (μ i - E₀) * ‖⟪b i, f⟫_ℂ‖ ^ 2 ≤ ε := by
      simp only [sub_mul, sum_sub_distrib, ← mul_sum]
      rw [← hb] at h1 hε
      rw [h1]
      linarith
    refine le_trans (sum_le_sum fun i _ ↦ ?_) h2
    rw [← hb, inner_sub_right, hbu]
    by_cases h3 : i ∈ I
    · rw [ite_eq_left h3, sub_self, norm_zero]
      have := mul_nonneg (sub_nonneg.2 (hμ0 i)) (sq_nonneg ‖⟪b i, f⟫_ℂ‖)
      simpa using this
    · rw [ite_eq_right h3, sub_zero, mul_comm]
      have h4 : ¬ μ i < E₀ + g := fun h ↦ h3 (mem_filter.2 ⟨mem_univ _, h⟩)
      exact mul_le_mul_of_nonneg_right (by linarith [not_lt.1 h4]) (sq_nonneg _)
  · rw [← abs_of_nonneg (norm_nonneg u), ← sq_le_one_iff_abs_le_one, ← sum_sq_eq hT hn.symm u,
      ← one_pow 2, ← hf, ← sum_sq_eq hT hn.symm f]
    refine sum_le_sum fun i _ ↦ ?_
    rw [← hb, hbu]
    split_ifs
    · exact le_rfl
    · simp
  · refine le_of_sq_le_sq ?_ (mul_nonneg hδ0 (norm_nonneg u))
    rw [mul_pow, ← sum_sq_eq hT hn.symm (T u - (E₀ : ℂ) • u), ← sum_sq_eq hT hn.symm u, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    have h1 : ⟪b i, T u - (E₀ : ℂ) • u⟫_ℂ = ((μ i - E₀ : ℝ) : ℂ) * ⟪b i, u⟫_ℂ := by
      rw [inner_sub_right, ← hT, hTb, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      push_cast
      ring
    rw [← hb, h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    by_cases h3 : i ∈ I
    · have h4 := hKI i h3
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.2 (hμ0 i)) ?_ 2) (sq_nonneg _)
      linarith
    · rw [hbu, ite_eq_right h3]
      simp

end Levels

/-! ### Solutions -/

/-- **A solution moves away from a nearly stationary state slowly.** -/
theorem norm_solution_sub_le {A : ℝ → H →ₗ[ℂ] H} (hA : ∀ t, (A t).IsSymmetric) {ψ : ℝ → H}
    (hψ : ∀ t, HasDerivAt ψ (-Complex.I • A t (ψ t)) t) {E₀ : ℝ} {u : H} {r R : ℝ → ℝ}
    (hr : ∀ t, ‖A t u - (E₀ : ℂ) • u‖ ≤ r t) (hR : ∀ t, HasDerivAt R (r t) t) {t : ℝ} (ht : 0 ≤ t) :
    ‖ψ t - Complex.exp (-(Complex.I * E₀ * t)) • u‖ ≤ ‖ψ 0 - u‖ + (R t - R 0) := by
  set c : ℝ → ℂ := fun t ↦ Complex.exp (-(Complex.I * E₀ * t)) with hc
  have hcn : ∀ t, ‖c t‖ = 1 := fun t ↦ by
    have h1 : -(Complex.I * E₀ * t) = ((-(E₀ * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hc]
    simp only
    rw [h1, Complex.norm_exp_ofReal_mul_I]
  have hcd : ∀ t, HasDerivAt c (-(Complex.I * E₀) * c t) t := fun t ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(Complex.I * E₀ * t)) (-(Complex.I * E₀)) t := by
      have h2 := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(Complex.I * E₀))
      simpa using h2
    exact (h1.cexp).congr_deriv (mul_comm _ _)
  set D : ℝ → H := fun t ↦ ψ t - c t • u with hD
  have hDd : ∀ t, HasDerivAt D
      (-Complex.I • A t (D t) - Complex.I • (c t • (A t u - (E₀ : ℂ) • u))) t := fun t ↦ by
    refine ((hψ t).sub ((hcd t).smul_const u)).congr_deriv ?_
    simp only [hD, map_sub, map_smul, smul_sub, smul_smul, neg_smul, neg_mul]
    rw [show c t * (E₀ : ℂ) = E₀ * c t from mul_comm _ _, ← mul_assoc]
    abel
  -- the real part of the derivative
  have hre : ∀ t, RCLike.re ⟪D t, -Complex.I • A t (D t) -
      Complex.I • (c t • (A t u - (E₀ : ℂ) • u))⟫_ℂ ≤ ‖D t‖ * r t := fun t ↦ by
    have h1 : RCLike.re ⟪D t, -Complex.I • A t (D t)⟫_ℂ = 0 := by
      have h2 : (starRingEnd ℂ) ⟪D t, A t (D t)⟫_ℂ = ⟪D t, A t (D t)⟫_ℂ := by
        rw [inner_conj_symm, hA t]
      have h3 := Complex.conj_eq_iff_im.1 h2
      rw [inner_smul_right]
      change ((-Complex.I) * _ : ℂ).re = 0
      simp [h3]
    rw [inner_sub_right, map_sub, h1, zero_sub]
    refine (neg_le_abs _).trans ((RCLike.abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans ?_))
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_smul, norm_smul, Complex.norm_I, hcn, one_mul, one_mul]
    exact hr t
  have hr0 : ∀ t, 0 ≤ r t := fun t ↦ (norm_nonneg _).trans (hr t)
  -- a smooth version of the norm
  have key : ∀ η : ℝ, 0 < η → ‖D t‖ ≤ ‖D 0‖ + η + (R t - R 0) := fun η hη ↦ by
    set F : ℝ → ℝ := fun t ↦ √(‖D t‖ ^ 2 + η ^ 2) with hF
    have hpos : ∀ t, 0 < ‖D t‖ ^ 2 + η ^ 2 := fun t ↦ by positivity
    have hsq : ∀ t, HasDerivAt (fun t ↦ ‖D t‖ ^ 2) (2 * RCLike.re ⟪D t, -Complex.I • A t (D t) -
        Complex.I • (c t • (A t u - (E₀ : ℂ) • u))⟫_ℂ) t := fun t ↦ by
      let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
      exact (hDd t).norm_sq
    have hFd : ∀ t, HasDerivAt F ((2 * RCLike.re ⟪D t, -Complex.I • A t (D t) -
        Complex.I • (c t • (A t u - (E₀ : ℂ) • u))⟫_ℂ) / (2 * F t)) t := fun t ↦
      ((hsq t).add_const _).sqrt (hpos t).ne'
    have hFD : ∀ t, ‖D t‖ ≤ F t := fun t ↦ Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg η])
    have hF0 : ∀ t, 0 < F t := fun t ↦ Real.sqrt_pos.2 (hpos t)
    have hanti : Antitone fun t ↦ F t - R t := antitone_of_hasDerivAt_nonpos
      (fun t ↦ (hFd t).sub (hR t)) fun t ↦ by
        change _ - r t ≤ 0
        rw [sub_nonpos, div_le_iff₀ (by have := hF0 t; positivity)]
        have h1 := hre t
        have h2 := mul_le_mul_of_nonneg_right (hFD t) (hr0 t)
        linarith
    have h1 := hanti ht
    have h2 : F 0 ≤ ‖D 0‖ + η := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [norm_nonneg (D 0), mul_nonneg (norm_nonneg (D 0)) hη.le]
    have h3 := hFD t
    simp only at h1
    linarith
  have h1 : D 0 = ψ 0 - u := by simp [hD, hc]
  rw [← h1]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have := key η hη
  linarith

/-- **Persistence.** -/
theorem norm_persist_le [FiniteDimensional ℂ H] {T : H →ₗ[ℂ] H} (hT : T.IsSymmetric)
    {E₀ δ ε g : ℝ} (hlow : ∀ f, E₀ * ‖f‖ ^ 2 ≤ RCLike.re ⟪f, T f⟫_ℂ) (hδ : δ < g) (hδ0 : 0 ≤ δ)
    {W : Submodule ℂ H} (hW : Module.finrank ℂ W = 2)
    (hWl : ∀ f ∈ W, RCLike.re ⟪f, T f⟫_ℂ ≤ (E₀ + δ) * ‖f‖ ^ 2)
    (htwo : ∀ W : Submodule ℂ H, (∀ f ∈ W, f ≠ 0 →
      RCLike.re ⟪f, T f⟫_ℂ < (E₀ + g) * ‖f‖ ^ 2) → Module.finrank ℂ W ≤ 2)
    {f : H} (hf : ‖f‖ = 1) (hε : RCLike.re ⟪f, T f⟫_ℂ ≤ E₀ + ε) {A : ℝ → H →ₗ[ℂ] H}
    (hA : ∀ t, (A t).IsSymmetric) {r : ℝ → ℝ} (hr : Continuous r)
    (hAT : ∀ t x, ‖A t x - T x‖ ≤ r t * ‖x‖) (hr0 : ∀ t, 0 ≤ r t) {ψ : ℝ → H}
    (hψ : ∀ t, HasDerivAt ψ (-Complex.I • A t (ψ t)) t) (h0 : ψ 0 = f) {t : ℝ} (ht : 0 ≤ t) :
    ‖ψ t - Complex.exp (-(Complex.I * E₀ * t)) • f‖ ≤
      2 * √(ε / g) + δ * t + ∫ x in (0 : ℝ)..t, r x := by
  obtain ⟨u, h1, h2, h3⟩ := exists_near_levels hT hlow hδ hδ0 hW hWl htwo hf hε
  have h4 := norm_solution_sub_le hA hψ (E₀ := E₀) (u := u) (r := fun t ↦ r t + δ)
    (R := fun t ↦ (∫ x in (0 : ℝ)..t, r x) + δ * t) (fun t ↦ by
      calc _ = ‖(A t u - T u) + (T u - (E₀ : ℂ) • u)‖ := by rw [sub_add_sub_cancel]
        _ ≤ r t * ‖u‖ + δ * ‖u‖ := (norm_add_le _ _).trans (add_le_add (hAT t u) h3)
        _ ≤ _ := add_le_add (mul_le_of_le_one_right (hr0 t) h2) (mul_le_of_le_one_right hδ0 h2))
    (fun t ↦ (hr.integral_hasStrictDerivAt 0 t).hasDerivAt.add
      (((hasDerivAt_id t).const_mul δ).congr_deriv (mul_one δ))) ht
  rw [h0] at h4
  simp only [intervalIntegral.integral_same, mul_zero, add_zero, sub_zero] at h4
  have h5 : ‖Complex.exp (-(Complex.I * E₀ * t)) • (u - f)‖ ≤ √(ε / g) := by
    have h6 : -(Complex.I * E₀ * t) = ((-(E₀ * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_smul, h6, Complex.norm_exp_ofReal_mul_I, one_mul, norm_sub_rev]
    exact h1
  calc _ = ‖(ψ t - Complex.exp (-(Complex.I * E₀ * t)) • u) +
        Complex.exp (-(Complex.I * E₀ * t)) • (u - f)‖ := by rw [smul_sub, sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

end LGT.LevelPersistence

end

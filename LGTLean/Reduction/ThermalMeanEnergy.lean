/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SiteRelabelling
import LGTLean.Reduction.SiteEnergyEntropy

/-!
# The mean energy of a Gibbs state and its symmetries

Let `ρ` be the Gibbs state of `H = u + T` at the inverse temperature `β` on a closed subspace `𝓥`,
with a function `u ≥ 0` that is not bounded and a bounded operator `T`
(`LGT.IsThermalFamily`).

* **The mean energy** (`LGT.IsThermalFamily.mean_potential_le`). If `𝓥` contains a unit vector `χ`
  with `⟨χ, u χ⟩ = c`, and `∑_x e^{-β u(x)/2} ≤ Z`, `Z ≥ 1`, then
  `tr(ρ u) ≤ (2/β) log Z + 2 c + 4 ‖T‖`.
* **Uniqueness** (`LGT.IsThermalFamily.mean_eq_of_complete`). Two orthonormal bases of `𝓥` of
  eigenvectors with their Gibbs weights give the same mean of every function `w ≥ 0`. So **the Gibbs
  state is invariant under the symmetries of `H`** (`LGT.IsThermalFamily.mean_comp_eq`).

*Proof of the first bound.* The entropy of `ρ` is `β tr(ρ H) + log z`, and at most
`(β/2) tr(ρ u) + log Z`; and `-log z ≤ β ⟨χ, H χ⟩`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody
open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace LGT

namespace IsThermalFamily

variable {Z η η' : Type*} {u : Z → ℝ} {T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {β : ℝ} {ψ : η → ℓ²(Z, ℂ)}
  {lam p : η → ℝ} {z : ℝ} {ψ' : η' → ℓ²(Z, ℂ)} {lam' p' : η' → ℝ}

variable (ψ p) in
/-- The vectors `√p_k ψ_k`, with the Gibbs state as their density operator. -/
def gibbsFamily (k : η) : ℓ²(Z, ℂ) := ((√(p k) : ℝ) : ℂ) • ψ k

theorem norm_sq_gibbsFamily (hp : ∀ k, 0 ≤ p k) (k : η) (x : Z) :
    ‖gibbsFamily ψ p k x‖ ^ 2 = p k * ‖ψ k x‖ ^ 2 := by
  change ‖((√(p k) : ℝ) : ℂ) * ψ k x‖ ^ 2 = _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hp _)]

/-- The mean of a function in the Gibbs state. -/
theorem tsum_gibbsFamily (hp : ∀ k, 0 ≤ p k) {w : Z → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∑' x, ENNReal.ofReal (w x) * ∑' k, ENNReal.ofReal (‖gibbsFamily ψ p k x‖ ^ 2) =
      ∑' k, ENNReal.ofReal (p k) * potentialEnergy w (ψ k) := by
  simp only [potentialEnergy, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun k ↦ tsum_congr fun x ↦ ?_
  rw [norm_sq_gibbsFamily hp, ENNReal.ofReal_mul (hp k), ENNReal.ofReal_mul (hw x)]
  ring

variable (h : IsThermalFamily u T β ψ lam p z)

include h

theorem hasSum_gibbsFamily : HasSum (fun k ↦ ‖gibbsFamily ψ p k‖ ^ 2) 1 := by
  refine h.hasSum.congr_fun fun k ↦ ?_
  rw [gibbsFamily, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (h.weight_pos k).le, h.orthonormal.1, one_pow, mul_one]

/-- The Gibbs state applied to a vector. -/
theorem hasSum_densityOperator_apply (y : ℓ²(Z, ℂ)) :
    HasSum (fun k ↦ (p k : ℂ) • ⟪ψ k, y⟫_ℂ • ψ k) (densityOperator (gibbsFamily ψ p) y) := by
  refine ((hasSum_densityOperator h.hasSum_gibbsFamily.summable).mapL
    (ContinuousLinearMap.apply ℂ _ y)).congr_fun fun k ↦ ?_
  rw [ContinuousLinearMap.apply_apply, InnerProductSpace.rankOne_apply, gibbsFamily,
    inner_smul_left, Complex.conj_ofReal, smul_smul, smul_smul, mul_right_comm,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (h.weight_pos k).le]

/-- **The Gibbs state has the eigenvectors `ψ_k` and the eigenvalues `p_k`.** -/
theorem isEigenfamily : IsEigenfamily (gibbsFamily ψ p) ψ p := by
  classical
  refine ⟨h.orthonormal, h.weight_pos, fun k ↦ ?_, fun x hx ↦ ?_⟩
  · refine (h.hasSum_densityOperator_apply (ψ k)).unique ?_
    refine (hasSum_ite_eq k ((p k : ℂ) • ψ k)).congr_fun fun j ↦ ?_
    rw [orthonormal_iff_ite.1 h.orthonormal]
    by_cases hj : j = k
    · subst hj
      simp
    · simp [hj]
  · exact (h.hasSum_densityOperator_apply x).unique (hasSum_zero.congr_fun fun k ↦ by simp [hx k])

/-- **The mean energy of a Gibbs state**, from one vector of the subspace with a finite energy. -/
theorem mean_potential_le (hu : ∀ x, 0 ≤ u x) (hT : IsSelfAdjoint T) (hβ : 0 < β)
    (hs : Summable fun x ↦ Real.exp (-(β / 2 * u x))) {Z₀ : ℝ}
    (hZ : ∑' x, Real.exp (-(β / 2 * u x)) ≤ Z₀) (hZ1 : 1 ≤ Z₀) {χ : ℓ²(Z, ℂ)} (hχ1 : ‖χ‖ = 1)
    (hχ : HasSum (fun k ↦ ‖⟪ψ k, χ⟫_ℂ‖ ^ 2) 1) {c : ℝ}
    (hc : HasSum (fun x ↦ u x * ‖χ x‖ ^ 2) c) :
    ∑' k, ENNReal.ofReal (p k) * potentialEnergy u (ψ k) ≤
      ENNReal.ofReal (2 / β * Real.log Z₀ + 2 * c + 4 * ‖T‖) := by
  have hp0 := fun k ↦ (h.weight_pos k).le
  obtain ⟨t, ht, ht1⟩ := exists_hasSum_inner_le T hp0 h.hasSum h.orthonormal.1
  have ht' : HasSum (fun k ↦ p k * (⟪ψ k, T (ψ k)⟫_ℂ).re) t.re :=
    (Complex.hasSum_re ht).congr_fun fun k ↦ (Complex.re_ofReal_mul _ _).symm
  obtain ⟨U, hU0, hU, hS⟩ := h.hasSum_energy_of_ne_top hu hβ (h.entropy_ne_top hu hβ hs) ht'
  have h1 := entanglementEntropy_le_of_energy h.hasSum_gibbsFamily (w := fun x ↦ β / 2 * u x)
    (fun x ↦ mul_nonneg (by positivity) (hu x)) hs hZ hZ1
  rw [h.isEigenfamily.entanglementEntropy_eq h.hasSum_gibbsFamily, hS] at h1
  have h2 : ∑' x, ENNReal.ofReal (β / 2 * u x) *
      ∑' q, ENNReal.ofReal (‖gibbsFamily ψ p q x‖ ^ 2) = ENNReal.ofReal (β / 2 * U) := by
    simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ β / 2), mul_assoc]
    rw [ENNReal.tsum_mul_left, tsum_gibbsFamily hp0 hu, hU]
  rw [h2, ← ENNReal.ofReal_add (by positivity) (Real.log_nonneg hZ1),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (by positivity) (Real.log_nonneg hZ1))] at h1
  -- the partition function from below
  obtain ⟨h3, h4⟩ := h.summable_and_tsum_le hu hT hχ hχ1 hc
  have h5 : -Real.log z ≤ β * ∑' k, ‖⟪ψ k, χ⟫_ℂ‖ ^ 2 * lam k := by
    have h6 : ∀ k, ‖⟪ψ k, χ⟫_ℂ‖ ^ 2 * -Real.log z ≤ β * (‖⟪ψ k, χ⟫_ℂ‖ ^ 2 * lam k) := fun k ↦ by
      have h7 := Real.log_nonpos (hp0 k) (h.weight_le_one k)
      rw [h.log_weight] at h7
      nlinarith [sq_nonneg ‖⟪ψ k, χ⟫_ℂ‖]
    have h8 := hasSum_le h6 (hχ.mul_right (-Real.log z)) (h3.hasSum.mul_left β)
    rwa [one_mul] at h8
  have h6 := abs_re_inner_le T χ
  rw [hχ1, one_pow, mul_one] at h6
  have h7 := (abs_le.1 h6).2
  have h8 := (abs_le.1 ht1).1
  have h9 : β / 2 * U ≤ Real.log Z₀ + β * c + 2 * β * ‖T‖ := by nlinarith
  rw [hU]
  refine ENNReal.ofReal_le_ofReal ?_
  have h10 : U = 2 / β * (β / 2 * U) := by field_simp
  rw [h10]
  calc 2 / β * (β / 2 * U) ≤ 2 / β * (Real.log Z₀ + β * c + 2 * β * ‖T‖) := by gcongr
    _ = _ := by field_simp; ring

omit h

/-- A vector with full components is the sum of its components. -/
theorem _root_.Orthonormal.hasSum_smul_of_hasSum_sq {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] {v : η → 𝓗} (hv : Orthonormal ℂ v) {y : 𝓗}
    (hy : HasSum (fun k ↦ ‖⟪v k, y⟫_ℂ‖ ^ 2) (‖y‖ ^ 2)) : HasSum (fun k ↦ ⟪v k, y⟫_ℂ • v k) y := by
  classical
  have h1 : ∀ F : Finset η, ‖y - ∑ k ∈ F, ⟪v k, y⟫_ℂ • v k‖ ^ 2 =
      ‖y‖ ^ 2 - ∑ k ∈ F, ‖⟪v k, y⟫_ℂ‖ ^ 2 := fun F ↦ by
    have h2 : ⟪y, ∑ k ∈ F, ⟪v k, y⟫_ℂ • v k⟫_ℂ = ((∑ k ∈ F, ‖⟪v k, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right, ← inner_conj_symm y, Complex.mul_conj', Complex.ofReal_pow]
    have h3 : ‖∑ k ∈ F, ⟪v k, y⟫_ℂ • v k‖ ^ 2 = ∑ k ∈ F, ‖⟪v k, y⟫_ℂ‖ ^ 2 := by
      have h4 := hv.inner_sum (fun k ↦ ⟪v k, y⟫_ℂ) (fun k ↦ ⟪v k, y⟫_ℂ) F
      rw [inner_self_eq_norm_sq_to_K] at h4
      have h5 : ∑ k ∈ F, (starRingEnd ℂ) ⟪v k, y⟫_ℂ * ⟪v k, y⟫_ℂ =
          ((∑ k ∈ F, ‖⟪v k, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.conj_mul', Complex.ofReal_pow]
      rw [h5] at h4
      exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h4)
    rw [@norm_sub_sq ℂ, h2, h3]
    change ‖y‖ ^ 2 - 2 * (((∑ k ∈ F, ‖⟪v k, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ)).re + _ = _
    rw [Complex.ofReal_re]
    ring
  have h2 : Filter.Tendsto (fun F : Finset η ↦ ‖y - ∑ k ∈ F, ⟪v k, y⟫_ℂ • v k‖ ^ 2) Filter.atTop
      (nhds 0) := by
    simp only [h1]
    have h3 : Filter.Tendsto (fun F : Finset η ↦ ∑ k ∈ F, ‖⟪v k, y⟫_ℂ‖ ^ 2) Filter.atTop
      (nhds (‖y‖ ^ 2)) := hy
    have h4 := h3.const_sub (‖y‖ ^ 2)
    rwa [sub_self] at h4
  have h3 := h2.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h3
  have h4 := tendsto_zero_iff_norm_tendsto_zero.2 h3
  have h5 := h4.const_sub y
  simp only [sub_sub_cancel, sub_zero] at h5
  exact h5

/-- Eigenvectors of `u + T` with different eigenvalues are orthogonal. -/
theorem inner_eq_zero_of_ne (h : IsThermalFamily u T β ψ lam p z)
    (h' : IsThermalFamily u T β ψ' lam' p' z) (hT : IsSelfAdjoint T) {k : η} {j : η'}
    (hkj : lam k ≠ lam' j) : ⟪ψ k, ψ' j⟫_ℂ = 0 := by
  have h1 : ⟪(lam k : ℂ) • ψ k - T (ψ k), ψ' j⟫_ℂ =
      ⟪ψ k, (lam' j : ℂ) • ψ' j - T (ψ' j)⟫_ℂ := by
    refine (lp.hasSum_inner (𝕜 := ℂ) _ _).unique
      ((lp.hasSum_inner (𝕜 := ℂ) (ψ k) ((lam' j : ℂ) • ψ' j - T (ψ' j))).congr_fun fun x ↦ ?_)
    have h2 : ((lam k : ℂ) • ψ k - T (ψ k)) x = u x * ψ k x := by
      change (lam k : ℂ) * ψ k x - T (ψ k) x = _
      linear_combination -h.eigen k x
    have h3 : ((lam' j : ℂ) • ψ' j - T (ψ' j)) x = u x * ψ' j x := by
      change (lam' j : ℂ) * ψ' j x - T (ψ' j) x = _
      linear_combination -h'.eigen j x
    rw [h2, h3, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  have h2 : ⟪T (ψ k), ψ' j⟫_ℂ = ⟪ψ k, T (ψ' j)⟫_ℂ := hT.isSymmetric _ _
  rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h2, Complex.conj_ofReal,
    sub_left_inj] at h1
  by_contra h0
  exact hkj (by exact_mod_cast mul_right_cancel₀ h0 h1)

/-- **The Gibbs state is unique**: two bases of eigenvectors of the same subspace with their Gibbs
weights give the same mean of every nonnegative function. -/
theorem mean_eq_of_complete (h : IsThermalFamily u T β ψ lam p z)
    (h' : IsThermalFamily u T β ψ' lam' p' z) (hT : IsSelfAdjoint T)
    (h1 : ∀ j, HasSum (fun k ↦ ‖⟪ψ k, ψ' j⟫_ℂ‖ ^ 2) 1)
    (h2 : ∀ k, HasSum (fun j ↦ ‖⟪ψ' j, ψ k⟫_ℂ‖ ^ 2) 1) {w : Z → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∑' j, ENNReal.ofReal (p' j) * potentialEnergy w (ψ' j) =
      ∑' k, ENNReal.ofReal (p k) * potentialEnergy w (ψ k) := by
  have h3 : IsEigenfamily (gibbsFamily ψ p) ψ' p' := by
    refine ⟨h'.orthonormal, h'.weight_pos, fun j ↦ ?_, fun x hx ↦ ?_⟩
    · have h4 := h.orthonormal.hasSum_smul_of_hasSum_sq (y := ψ' j)
        (by rw [h'.orthonormal.1, one_pow]; exact h1 j)
      refine (h.hasSum_densityOperator_apply (ψ' j)).unique
        ((h4.const_smul (p' j : ℂ)).congr_fun fun k ↦ ?_)
      by_cases hkj : lam k = lam' j
      · rw [h.weight_eq, h'.weight_eq, hkj]
      · rw [h.inner_eq_zero_of_ne h' hT hkj, zero_smul, smul_zero, smul_zero]
    · refine (h.hasSum_densityOperator_apply x).unique (hasSum_zero.congr_fun fun k ↦ ?_)
      have h4 := h'.orthonormal.hasSum_smul_of_hasSum_sq (y := ψ k)
        (by rw [h.orthonormal.1, one_pow]; exact h2 k)
      have h5 : ⟪x, ψ k⟫_ℂ = 0 := by
        refine (h4.mapL (innerSL ℂ x)).unique (hasSum_zero.congr_fun fun j ↦ ?_)
        rw [innerSL_apply_apply, inner_smul_right, ← inner_conj_symm x, hx j, map_zero, mul_zero]
      rw [← inner_conj_symm, h5, map_zero, zero_smul, smul_zero]
  rw [h3.tsum_potential h.hasSum_gibbsFamily.summable hw,
    tsum_gibbsFamily (fun k ↦ (h.weight_pos k).le) hw]

/-- **The Gibbs state is invariant under the symmetries.** Let `𝓥` be the subspace with the basis
`ψ_k`, let `U` be an isometry that preserves `𝓥` and commutes with `T`, and let the probabilities of
`U ψ` be those of `ψ` after a permutation `π` that preserves `u`. Then a function `w` and `w ∘ π⁻¹`
have the same mean. -/
theorem mean_comp_eq (h : IsThermalFamily u T β ψ lam p z) (hT : IsSelfAdjoint T)
    {𝓥 : Submodule ℂ ℓ²(Z, ℂ)} (hψ𝓥 : ∀ k, ψ k ∈ 𝓥)
    (hψ : ∀ x ∈ 𝓥, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    {U U' : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} (hU : ∀ x y, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hU' : ∀ x, U (U' x) = x) (hU𝓥 : ∀ x ∈ 𝓥, U x ∈ 𝓥) (hU𝓥' : ∀ x ∈ 𝓥, U' x ∈ 𝓥)
    (hUT : ∀ x, U (T x) = T (U x)) {π : Equiv.Perm Z} {s : Z → ℂ}
    (hUπ : ∀ x k, U x k = s k * x (π k)) (hs : ∀ k, ‖s k‖ = 1) (hπ : ∀ k, u (π k) = u k)
    {w : Z → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∑' k, ENNReal.ofReal (p k) * potentialEnergy (fun x ↦ w (π.symm x)) (ψ k) =
      ∑' k, ENNReal.ofReal (p k) * potentialEnergy w (ψ k) := by
  have h' : IsThermalFamily u T β (fun k ↦ U (ψ k)) lam p z := by
    refine ⟨?_, fun k x ↦ ?_, h.pos, h.weight_eq, h.hasSum⟩
    · classical
      have h1 := h.orthonormal
      rw [orthonormal_iff_ite] at h1 ⊢
      intro i j
      rw [hU, h1]
    · rw [← hUT, hUπ, hUπ, ← hπ]
      linear_combination s x * h.eigen k (π x)
  have h1 : ∀ x, ‖U x‖ = ‖x‖ := fun x ↦ by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, hU]
  rw [← h.mean_eq_of_complete h' hT (fun j ↦ ?_) (fun k ↦ ?_) hw]
  · refine tsum_congr fun k ↦ congrArg _ ?_
    rw [potentialEnergy, potentialEnergy, ← π.tsum_eq]
    refine tsum_congr fun x ↦ ?_
    rw [π.symm_apply_apply, hUπ, norm_mul, hs, one_mul]
  · have h2 := hψ _ (hU𝓥 _ (hψ𝓥 j))
    rwa [h1, h.orthonormal.1, one_pow] at h2
  · have h2 := hψ _ (hU𝓥' _ (hψ𝓥 k))
    have h3 : ‖U' (ψ k)‖ = 1 := by rw [← h1, hU', h.orthonormal.1]
    rw [h3, one_pow] at h2
    refine h2.congr_fun fun j ↦ ?_
    rw [← hU (ψ j) (U' (ψ k)), hU']

end IsThermalFamily

end LGT

end

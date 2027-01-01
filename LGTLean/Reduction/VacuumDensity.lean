/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FluxWalls
import LGTLean.Reduction.PatternBasis

/-!
# A local density in the original frame

Let `U₁` and `U₂` be the unitary operators of two successive block-diagonalizations: `U₁` is nearly
local (`LGT.PatternGap.IsNearlyLocal`), and `U₂` is quasi-local relative to energies `h_b`
(`LGT.PatternGap.IsQuasiLocal`). Let `g` be a function of the configuration near one site with
values in `[0, 1]`, for example a density that vanishes on a vacuum.

`LGT.PatternGap.tsum_density_le`: **if the energy `H₀ = ∑_b h_b` in the state `U₂ χ` is at most `D`,
and `H₀ ≥ Δ₀` wherever `g` does not vanish, then the mean of `g` in the state `U₁* χ` is at most
`D / Δ₀` up to the sizes of the two transformations.** The bound does not depend on the volume.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

/-- The mean of a diagonal operator. -/
theorem hasSum_diagonal_inner {X : Type*} {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {g : X → ℝ}
    (hA : ∀ ψ x, A ψ x = (g x : ℂ) * ψ x) (ψ : ℓ²(X, ℂ)) :
    HasSum (fun x ↦ g x * ‖ψ x‖ ^ 2) (⟪ψ, A ψ⟫_ℂ).re := by
  refine (Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) ψ _)).congr_fun fun x ↦ ?_
  rw [hA, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The mean of a function with values in `[0, 1]` that vanishes unless the energy is at least
`Δ₀`. -/
theorem tsum_mul_le_div {X : Type*} {φ : ℓ²(X, ℂ)} {w g : X → ℝ} {D Δ₀ : ℝ}
    (hsum : Summable fun x ↦ w x * ‖φ x‖ ^ 2) (hD : ∑' x, w x * ‖φ x‖ ^ 2 ≤ D) (hΔ₀ : 0 < Δ₀)
    (hw : ∀ x, 0 ≤ w x) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hgap : ∀ x, φ x ≠ 0 → g x = 0 ∨ Δ₀ ≤ w x) : ∑' x, g x * ‖φ x‖ ^ 2 ≤ D / Δ₀ := by
  have h1 : ∀ x, g x * ‖φ x‖ ^ 2 ≤ w x * ‖φ x‖ ^ 2 / Δ₀ := fun x ↦ by
    by_cases h0 : φ x = 0
    · simp [h0]
    rcases hgap x h0 with h8 | h8
    · rw [h8, zero_mul]
      exact div_nonneg (mul_nonneg (hw x) (sq_nonneg _)) hΔ₀.le
    · rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right ((hg1 x).trans ((one_le_div hΔ₀).2 h8)) (sq_nonneg _)
  exact (Summable.tsum_le_tsum h1 (Summable.of_nonneg_of_le
    (fun x ↦ mul_nonneg (hg0 x) (sq_nonneg _)) h1 (hsum.div_const Δ₀))
      (hsum.div_const Δ₀)).trans (tsum_div_const.trans_le (div_le_div_of_nonneg_right hD hΔ₀.le))

/-- **A vector that avoids all but one of the configurations.** In the span of the orthonormal `Ψ_i`
there is a unit vector `w` such that `U w` vanishes on all `p_i`, `i ≠ i₀`. -/
theorem exists_unit_mem_span {X ι : Type*} [Fintype ι] [DecidableEq ι] {Ψ : ι → ℓ²(X, ℂ)}
    (hΨ : Orthonormal ℂ Ψ) (U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (p : ι → X) (i₀ : ι) :
    ∃ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 ∧ ∀ i ≠ i₀, U w (p i) = 0 := by
  let L : (ι → ℂ) →ₗ[ℂ] ({i // i ≠ i₀} → ℂ) :=
    { toFun := fun c i ↦ ∑ k, c k * U (Ψ k) (p i)
      map_add' := fun c c' ↦ funext fun i ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun z c ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have h1 : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    exact Fintype.card_subtype_lt (x := i₀) fun h ↦ h rfl)
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  set y := ∑ k, c k • Ψ k with hy
  have hyS : y ∈ Submodule.span ℂ (Set.range Ψ) := Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hy0 : y ≠ 0 := fun h ↦ hc0 (funext fun k ↦
    Fintype.linearIndependent_iff.1 hΨ.linearIndependent c h k)
  refine ⟨((‖y‖⁻¹ : ℝ) : ℂ) • y, Submodule.smul_mem _ _ hyS, ?_, fun i hi ↦ ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)]
  · rw [map_smul]
    change _ * U y (p i) = 0
    have h2 : U y (p i) = L c ⟨i, hi⟩ := by
      rw [hy, map_sum, lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul]
      rfl
    rw [h2, LinearMap.mem_ker.1 hc]
    exact mul_zero _

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {𝒞 𝒞₁ : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}

/-- **The mean of a local density** in the state `U₁* χ`, from its mean in the state `U₂ χ` and
the mean of every single energy there. -/
theorem tsum_density_le_of_local {U₁ U₂ A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {c c' r s q D M₀ : ℝ} {k : ℕ}
    (hJ : 0 < J) (hpos : ∀ b x, 0 ≤ h b x) (hc : 0 ≤ c) (hc' : 0 < c') (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hq0 : 0 ≤ q)
    (hq : ∀ X : Finset 𝔼, ((Finset.univ.filter fun b ↦ I b ⊆ X).card : ℝ) ≤ q * X.card)
    (hU₂ : U₂ ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (hQ : IsQuasiLocal h I J 𝒞 c c' r U₂)
    (hU₁ : U₁ ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (hN : IsNearlyLocal 𝒞₁ s U₁)
    {g : (𝔼 → κ) → ℝ} (hA : ∀ ψ x, A ψ x = (g x : ℂ) * ψ x) (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∀ x, g x ≤ 1) {X₀ : Finset 𝔼} (hX₀ : X₀.Nonempty) (hk : X₀.card ≤ k) (hAm : A ∈ 𝒞 X₀)
    {e : 𝔼} (hAe : ∀ X, e ∉ X → ∀ T ∈ 𝒞₁ X, Commute T A) {χ : ConfigL2 𝔼 κ} (hχ : ‖χ‖ = 1)
    (hD0 : 0 ≤ D) (hbs : ∀ b, Summable fun x ↦ h b x * ‖U₂ χ x‖ ^ 2)
    (hD : ∀ b, ∑' x, h b x * ‖U₂ χ x‖ ^ 2 ≤ D) (hM : ∑' x, g x * ‖U₂ χ x‖ ^ 2 ≤ M₀) :
    ∑' x, g x * ‖star U₁ χ x‖ ^ 2 ≤
      M₀ + r * Real.exp (c * k) * (q * D / (c' * J) + 1) + s := by
  have hU2 : ∀ ψ, star U₂ (U₂ ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU₂).1
  have hφ : ‖U₂ χ‖ = 1 := by
    rw [← hχ, @norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ,
      ← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun z ↦ √(RCLike.re ⟪χ, z⟫_ℂ)) (hU2 χ)
  have hA1 : ‖A‖ ≤ 1 := by
    refine A.opNorm_le_bound zero_le_one fun ψ ↦ ?_
    rw [one_mul]
    refine lp.norm_mono two_ne_zero fun x ↦ ?_
    rw [hA, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg0 x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hg1 x)
  have hAs : IsSelfAdjoint A := by
    refine ext_ketL2_apply fun x y ↦ ?_
    rw [star_ketL2_apply, hA, hA, ketL2_apply, ketL2_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]
  have hAcol : HasEnergyColumn h I J X₀ A (1 / J) :=
    hasEnergyColumn_of_const hJ zero_le_one (hasColumn_of_diagonal hA hA1)
  -- the frame of `U₁`
  have h1 := hN.norm_inner_sub_le hU₁ (X₀ := {e}) (A := A)
    (fun X hX ↦ hAe X fun h0 ↦ hX ⟨e, Finset.mem_inter.2 ⟨h0, Finset.mem_singleton_self e⟩⟩)
    (x := χ) (y := χ) (φ := star U₁ χ) (φ' := star U₁ χ) (ε := 0) hχ hχ (by
      have h2 : ∀ ψ, U₁ (star U₁ ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU₁).2
      rw [← hχ, @norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ]
      refine congrArg (fun z ↦ √(RCLike.re z)) ?_
      exact (ContinuousLinearMap.adjoint_inner_left U₁ _ χ).trans (by rw [h2]))
    (by rw [sub_self, norm_zero]) (by rw [sub_self, norm_zero])
  rw [Finset.card_singleton, Nat.cast_one, mul_one, mul_zero, add_zero] at h1
  have h2 := (Complex.abs_re_le_norm _).trans (h1.trans (mul_le_of_le_one_right hs hA1))
  rw [Complex.sub_re] at h2
  -- the frame of `U₂`
  have hbD : ∀ b, ∑' x, h b x * ‖U₂ χ x‖ ^ 2 ≤ D * ‖U₂ χ‖ ^ 2 := fun b ↦ by
    rw [hφ, one_pow, mul_one]
    exact hD b
  have h3 := hQ.abs_inner_sub_le hJ hpos hc' hq hX₀ hAm hAs (by positivity) hAcol hD0 hbs hbD
  rw [hU2, hφ, one_pow, mul_one] at h3
  have h4 : r * (1 / J) * Real.exp (c * X₀.card) * (q * D / c' + J) ≤
      r * Real.exp (c * k) * (q * D / (c' * J) + 1) := by
    have h5 : r * (1 / J) * Real.exp (c * X₀.card) * (q * D / c' + J) =
        r * Real.exp (c * X₀.card) * (q * D / (c' * J) + 1) := by field_simp
    rw [h5]
    have h6 : (X₀.card : ℝ) ≤ k := by exact_mod_cast hk
    gcongr
  rw [(hasSum_diagonal_inner hA (U₂ χ)).tsum_eq] at hM
  rw [(hasSum_diagonal_inner hA (star U₁ χ)).tsum_eq]
  linarith [(abs_le.1 h2).2, (abs_le.1 h3).2]

/-- **The mean of a local density** in the state `U₁* χ`. -/
theorem tsum_density_le {U₁ U₂ A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {c c' r s q D Δ₀ : ℝ} {k : ℕ}
    (hJ : 0 < J) (hpos : ∀ b x, 0 ≤ h b x) (hc : 0 ≤ c) (hc' : 0 < c') (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hq0 : 0 ≤ q)
    (hq : ∀ X : Finset 𝔼, ((Finset.univ.filter fun b ↦ I b ⊆ X).card : ℝ) ≤ q * X.card)
    (hU₂ : U₂ ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (hQ : IsQuasiLocal h I J 𝒞 c c' r U₂)
    (hU₁ : U₁ ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (hN : IsNearlyLocal 𝒞₁ s U₁)
    {g : (𝔼 → κ) → ℝ} (hA : ∀ ψ x, A ψ x = (g x : ℂ) * ψ x) (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∀ x, g x ≤ 1) {X₀ : Finset 𝔼} (hX₀ : X₀.Nonempty) (hk : X₀.card ≤ k) (hAm : A ∈ 𝒞 X₀)
    {e : 𝔼} (hAe : ∀ X, e ∉ X → ∀ T ∈ 𝒞₁ X, Commute T A) {χ : ConfigL2 𝔼 κ} (hχ : ‖χ‖ = 1)
    (hsum : Summable fun x ↦ (∑ b, h b x) * ‖U₂ χ x‖ ^ 2)
    (hD : ∑' x, (∑ b, h b x) * ‖U₂ χ x‖ ^ 2 ≤ D) (hΔ₀ : 0 < Δ₀)
    (hgap : ∀ x, U₂ χ x ≠ 0 → g x = 0 ∨ Δ₀ ≤ ∑ b, h b x) :
    ∑' x, g x * ‖star U₁ χ x‖ ^ 2 ≤
      D / Δ₀ + r * Real.exp (c * k) * (q * D / (c' * J) + 1) + s := by
  have hE0 : ∀ x, 0 ≤ ∑ b, h b x := fun x ↦ Finset.sum_nonneg fun b _ ↦ hpos b x
  have hD0 : 0 ≤ D := (tsum_nonneg fun x ↦ mul_nonneg (hE0 x) (sq_nonneg _)).trans hD
  have hle : ∀ b x, h b x * ‖U₂ χ x‖ ^ 2 ≤ (∑ b, h b x) * ‖U₂ χ x‖ ^ 2 := fun b x ↦
    mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun b _ ↦ hpos b x) (Finset.mem_univ b))
      (sq_nonneg _)
  have hbs : ∀ b, Summable fun x ↦ h b x * ‖U₂ χ x‖ ^ 2 := fun b ↦
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hpos b x) (sq_nonneg _)) (hle b) hsum
  exact tsum_density_le_of_local hJ hpos hc hc' hr hs hq0 hq hU₂ hQ hU₁ hN hA hg0 hg1 hX₀ hk hAm
    hAe hχ hD0 hbs (fun b ↦ ((hbs b).tsum_le_tsum (hle b) hsum).trans hD)
      (tsum_mul_le_div hsum hD hΔ₀ hE0 hg0 hg1 hgap)

end PatternGap

end LGT

end

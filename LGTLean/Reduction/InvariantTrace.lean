/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.TwistedPartition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral

/-!
# The trace over the invariant vectors as an average of twisted traces

Let a compact group `K` with an invariant probability measure act on `ℓ²(Z)` by isometries `A(g)`
with continuous matrix elements, and let `H = u + T` have a complete orthonormal family of
eigenvectors with a finite partition function. If `φ_j` is an orthonormal basis of the vectors fixed
by all `A(g)` that consists of eigenvectors of `H` with the eigenvalues `μ_j`, then

`Σ_j e^{-β μ_j} = ∫ Tr (e^{-β H} A(g)) dg`

(`LGT.IsThermalFamily.hasSum_exp_fixed`). That `A(g)` commutes with `H` is not assumed; it is
implicit in the existence of the family `φ_j`.

*Proof.* `∫ ⟨f, A(g) f⟩ dg = ‖P f‖²` with the projection `P` onto the fixed vectors, since
`∫ A(g) f dg` is fixed (`LGT.hasSum_norm_sq_inner_fixed`). So the right side is
`Σ_k Σ_j e^{-β λ_k} |⟨φ_j, ψ_k⟩|²`. Only terms with `λ_k = μ_j` contribute, and the sum over `k` is
one for every `j`.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody MeasureTheory
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

section Average

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] {ν : Measure K} [IsProbabilityMeasure ν]
  [ν.IsMulLeftInvariant] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {A : K → H →L[ℂ] H} {ι : Type*} {φ : ι → H}

omit [Group K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [IsTopologicalGroup K]
  [CompleteSpace H] in
/-- A weakly continuous family of isometries is strongly continuous. -/
theorem continuous_apply_of_weak (hA : ∀ g f, ‖A g f‖ = ‖f‖)
    (hc : ∀ f f', Continuous fun g ↦ ⟪f, A g f'⟫_ℂ) (f : H) : Continuous fun g ↦ A g f := by
  refine continuous_iff_continuousAt.2 fun g₀ ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : ∀ g, ‖A g f - A g₀ f‖ = √(2 * ‖f‖ ^ 2 - 2 * (⟪A g₀ f, A g f⟫_ℂ).re) := fun g ↦ by
    have h2 := norm_sub_sq (𝕜 := ℂ) (A g₀ f) (A g f)
    rw [hA, hA] at h2
    rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg (A g₀ f - A g f)), h2]
    congr 1
    change _ - 2 * (⟪A g₀ f, A g f⟫_ℂ).re + _ = _
    ring
  have h3 : Continuous fun g ↦ √(2 * ‖f‖ ^ 2 - 2 * (⟪A g₀ f, A g f⟫_ℂ).re) :=
    (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp (hc _ _)))).sqrt
  have h4 := h3.tendsto g₀
  have h5 : (⟪A g₀ f, A g₀ f⟫_ℂ).re = ‖f‖ ^ 2 := by
    have h6 : RCLike.re ⟪A g₀ f, A g₀ f⟫_ℂ = ‖A g₀ f‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hA] at h6
    exact h6
  rw [h5, sub_self, Real.sqrt_zero] at h4
  simpa only [h1] using h4

/-- **The mean of `⟨f, A(g) f⟩` over a compact group** is the squared norm of the projection of `f`
onto the fixed vectors, in an orthonormal basis `φ_j` of them. -/
theorem hasSum_norm_sq_inner_fixed (hA : ∀ g f, ‖A g f‖ = ‖f‖)
    (hmul : ∀ g h f, A (g * h) f = A g (A h f))
    (hc : ∀ f f', Continuous fun g ↦ ⟪f, A g f'⟫_ℂ) (hφ : ∀ j g, A g (φ j) = φ j)
    (hφc : ∀ f, (∀ g, A g f = f) → HasSum (fun j ↦ ‖⟪φ j, f⟫_ℂ‖ ^ 2) (‖f‖ ^ 2)) (f : H) :
    HasSum (fun j ↦ ((‖⟪φ j, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) (∫ g, ⟪f, A g f⟫_ℂ ∂ν) := by
  have hcont := continuous_apply_of_weak hA hc f
  have hint : Integrable (fun g ↦ A g f) ν :=
    hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  set v := ∫ g, A g f ∂ν with hv
  have hfix : ∀ g, A g v = v := fun g ↦ by
    rw [hv, ← ContinuousLinearMap.integral_comp_comm _ hint]
    simp only [← hmul]
    exact integral_mul_left_eq_self (fun h ↦ A h f) g
  have hin : ∀ f', ⟪f', v⟫_ℂ = ∫ g, ⟪f', A g f⟫_ℂ ∂ν := fun f' ↦ (integral_inner hint f').symm
  have hisom : ∀ g f f', ⟪A g f, A g f'⟫_ℂ = ⟪f, f'⟫_ℂ := fun g f f' ↦
    LinearIsometry.inner_map_map (⟨(A g).toLinearMap, hA g⟩ : H →ₗᵢ[ℂ] H) f f'
  have hproj : ∀ f', (∀ g, A g f' = f') → ⟪f', v⟫_ℂ = ⟪f', f⟫_ℂ := fun f' hf' ↦ by
    rw [hin]
    have h1 : ∀ g, ⟪f', A g f⟫_ℂ = ⟪f', f⟫_ℂ := fun g ↦ by
      conv_lhs => rw [← hf' g]
      exact hisom g f' f
    simp [h1]
  have h2 := hφc v hfix
  simp only [hproj _ (hφ _)] at h2
  have h3 : ((‖v‖ ^ 2 : ℝ) : ℂ) = ∫ g, ⟪f, A g f⟫_ℂ ∂ν := by
    rw [← hin, ← inner_conj_symm, ← hproj v hfix, inner_self_eq_norm_sq_to_K]
    simp
  rw [← h3]
  exact Complex.hasSum_ofReal.2 h2

end Average

namespace IsThermalFamily

variable {Z η ι : Type*} {u : Z → ℝ} {T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {β : ℝ} {ψ : η → ℓ²(Z, ℂ)}
  {lam p : η → ℝ} {z : ℝ} {φ : ι → ℓ²(Z, ℂ)} {ω : ι → ℝ}

/-- Eigenvectors of `u + T` with different eigenvalues are orthogonal. -/
theorem inner_eigenvector_eq_zero (h : IsThermalFamily u T β ψ lam p z) (hT : IsSelfAdjoint T)
    (hφ : ∀ j x, u x * φ j x + T (φ j) x = ω j * φ j x) {k : η} {j : ι} (hkj : lam k ≠ ω j) :
    ⟪ψ k, φ j⟫_ℂ = 0 := by
  have h1 : ⟪(lam k : ℂ) • ψ k - T (ψ k), φ j⟫_ℂ = ⟪ψ k, (ω j : ℂ) • φ j - T (φ j)⟫_ℂ := by
    refine (lp.hasSum_inner (𝕜 := ℂ) _ _).unique
      ((lp.hasSum_inner (𝕜 := ℂ) (ψ k) ((ω j : ℂ) • φ j - T (φ j))).congr_fun fun x ↦ ?_)
    have h2 : ((lam k : ℂ) • ψ k - T (ψ k)) x = u x * ψ k x := by
      change (lam k : ℂ) * ψ k x - T (ψ k) x = _
      linear_combination -h.eigen k x
    have h3 : ((ω j : ℂ) • φ j - T (φ j)) x = u x * φ j x := by
      change (ω j : ℂ) * φ j x - T (φ j) x = _
      linear_combination -hφ j x
    rw [h2, h3, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  have h2 : ⟪T (ψ k), φ j⟫_ℂ = ⟪ψ k, T (φ j)⟫_ℂ := hT.isSymmetric _ _
  rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h2,
    Complex.conj_ofReal, sub_left_inj] at h1
  by_contra h0
  exact hkj (by exact_mod_cast mul_right_cancel₀ h0 h1)

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] {ν : Measure K} [IsProbabilityMeasure ν]
  [ν.IsMulLeftInvariant] {A : K → ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}

/-- **The trace over the fixed vectors of a compact group** is the average of the twisted traces. -/
theorem hasSum_exp_fixed (h : IsThermalFamily u T β ψ lam p z) (hT : IsSelfAdjoint T)
    (hψ : ∀ x, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    (hA : ∀ g f, ‖A g f‖ = ‖f‖) (hmul : ∀ g h f, A (g * h) f = A g (A h f))
    (hc : ∀ f f', Continuous fun g ↦ ⟪f, A g f'⟫_ℂ)
    (hφ1 : ∀ j, ‖φ j‖ = 1) (hφe : ∀ j x, u x * φ j x + T (φ j) x = ω j * φ j x)
    (hφ : ∀ j g, A g (φ j) = φ j)
    (hφc : ∀ f, (∀ g, A g f = f) → HasSum (fun j ↦ ‖⟪φ j, f⟫_ℂ‖ ^ 2) (‖f‖ ^ 2)) :
    HasSum (fun j ↦ (Real.exp (-(β * ω j)) : ℂ)) (∫ g, twistedPartition β ψ lam (A g) ∂ν) := by
  have hcount : Countable η := by
    have h1 := h.hasSum.summable.countable_support
    have h2 : Function.support p = Set.univ := Set.eq_univ_of_forall fun k ↦ (h.weight_pos k).ne'
    rw [h2] at h1
    exact Set.countable_univ_iff.1 h1
  have hb1 : ∀ g k, ‖(Real.exp (-(β * lam k)) : ℂ) * ⟪ψ k, A g (ψ k)⟫_ℂ‖ ≤
      Real.exp (-(β * lam k)) := fun g k ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_of_le_one_right (Real.exp_pos _).le ((norm_inner_le_norm _ _).trans ?_)
    rw [hA, h.orthonormal.1, one_mul]
  have hcont : ∀ k, Continuous fun g ↦ (Real.exp (-(β * lam k)) : ℂ) * ⟪ψ k, A g (ψ k)⟫_ℂ :=
    fun k ↦ continuous_const.mul (hc _ _)
  -- the sum over the eigenvectors
  have h1 : HasSum (fun k ↦ (Real.exp (-(β * lam k)) : ℂ) * ∫ g, ⟪ψ k, A g (ψ k)⟫_ℂ ∂ν)
      (∫ g, twistedPartition β ψ lam (A g) ∂ν) := by
    have h2 := hasSum_integral_of_summable_integral_norm (μ := ν)
      (F := fun k g ↦ (Real.exp (-(β * lam k)) : ℂ) * ⟪ψ k, A g (ψ k)⟫_ℂ)
      (fun k ↦ (hcont k).integrable_of_hasCompactSupport (.of_compactSpace _))
      (Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun g ↦ norm_nonneg _) (fun k ↦ by
        have h3 := integral_mono (μ := ν)
          ((hcont k).norm.integrable_of_hasCompactSupport (.of_compactSpace _))
          (integrable_const _) fun g ↦ hb1 g k
        simpa using h3) h.summable_exp)
    simp only [integral_const_mul] at h2
    exact h2
  -- the double sum
  set F : η × ι → ℝ := fun q ↦ Real.exp (-(β * lam q.1)) * ‖⟪φ q.2, ψ q.1⟫_ℂ‖ ^ 2 with hF
  have hF0 : ∀ q, 0 ≤ F q := fun q ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hrow : ∀ k, HasSum (fun j ↦ ((F (k, j) : ℝ) : ℂ))
      ((Real.exp (-(β * lam k)) : ℂ) * ∫ g, ⟪ψ k, A g (ψ k)⟫_ℂ ∂ν) := fun k ↦ by
    have h2 := (hasSum_norm_sq_inner_fixed (ν := ν) hA hmul hc hφ hφc (ψ k)).mul_left
      (Real.exp (-(β * lam k)) : ℂ)
    refine h2.congr_fun fun j ↦ ?_
    rw [hF]
    push_cast
    rfl
  have hcol : ∀ j, HasSum (fun k ↦ ((F (k, j) : ℝ) : ℂ)) (Real.exp (-(β * ω j)) : ℂ) := fun j ↦ by
    have h2 := (Complex.hasSum_ofReal.2 (hψ (φ j))).mul_left (Real.exp (-(β * ω j)) : ℂ)
    rw [hφ1, one_pow, Complex.ofReal_one, mul_one] at h2
    refine h2.congr_fun fun k ↦ ?_
    rw [hF]
    by_cases hkj : lam k = ω j
    · simp only [hkj]
      rw [norm_inner_symm]
      push_cast
      rfl
    · have h3 := h.inner_eigenvector_eq_zero hT hφe hkj
      simp only
      rw [norm_inner_symm, h3]
      simp
  have hFs : Summable F := by
    refine (summable_prod_of_nonneg hF0).2 ⟨fun k ↦ Complex.summable_ofReal.1 (hrow k).summable, ?_⟩
    refine Complex.summable_ofReal.1 (h1.summable.congr fun k ↦ ?_)
    rw [← (hrow k).tsum_eq, Complex.ofReal_tsum]
  have h2 := (Complex.hasSum_ofReal.2 hFs.hasSum)
  have h3 := h2.prod_fiberwise hrow
  have h4 := (((Equiv.prodComm ι η).hasSum_iff).2 h2).prod_fiberwise hcol
  rwa [h3.unique h1] at h4

end IsThermalFamily

end LGT

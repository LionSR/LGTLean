/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.InvariantTrace

/-!
# Expectation values over the invariant vectors as averages of twisted traces

Let a compact group `K` with an invariant probability measure act on `ℓ²(Z)` by isometries `A(g)`
with continuous matrix elements, and let `H = u + T` have a complete orthonormal family of
eigenvectors with a finite partition function. If `φ_j` is an orthonormal basis of the vectors fixed
by all `A(g)` that consists of eigenvectors of `H` with the eigenvalues `ω_j`, then for every
bounded operator `O`

`Σ_j e^{-β ω_j} ⟨φ_j, O φ_j⟩ = ∫ Tr (e^{-β H} A(g) O) dg`

(`LGT.IsThermalFamily.hasSum_exp_inner_fixed`). For `O = 1` this is
`LGT.IsThermalFamily.hasSum_exp_fixed`.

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

/-- **The mean of `⟨f, A(g) f'⟩` over a compact group** in an orthonormal basis `φ_j` of the fixed
vectors. -/
theorem hasSum_inner_mul_inner_fixed (hA : ∀ g f, ‖A g f‖ = ‖f‖)
    (hmul : ∀ g h f, A (g * h) f = A g (A h f))
    (hc : ∀ f f', Continuous fun g ↦ ⟪f, A g f'⟫_ℂ) (hφ : ∀ j g, A g (φ j) = φ j)
    (hφc : ∀ f, (∀ g, A g f = f) → HasSum (fun j ↦ ‖⟪φ j, f⟫_ℂ‖ ^ 2) (‖f‖ ^ 2)) (f f' : H) :
    HasSum (fun j ↦ ⟪f, φ j⟫_ℂ * ⟪φ j, f'⟫_ℂ) (∫ g, ⟪f, A g f'⟫_ℂ ∂ν) := by
  have h0 := fun f ↦ hasSum_norm_sq_inner_fixed (ν := ν) hA hmul hc hφ hφc f
  have hint : ∀ f f', Integrable (fun g ↦ ⟪f, A g f'⟫_ℂ) ν := fun f f' ↦
    (hc f f').integrable_of_hasCompactSupport (.of_compactSpace _)
  -- polarization
  have key : ∀ r : ℂ, HasSum
      (fun j ↦ (‖⟪φ j, f + r • f'⟫_ℂ‖ ^ 2 : ℂ)) (∫ g, ⟪f, A g f⟫_ℂ ∂ν +
        r * ∫ g, ⟪f, A g f'⟫_ℂ ∂ν + (starRingEnd ℂ r * ∫ g, ⟪f', A g f⟫_ℂ ∂ν +
          starRingEnd ℂ r * r * ∫ g, ⟪f', A g f'⟫_ℂ ∂ν)) := fun r ↦ by
    have h1 := h0 (f + r • f')
    have h2 : ∫ g, ⟪f + r • f', A g (f + r • f')⟫_ℂ ∂ν = ∫ g, ⟪f, A g f⟫_ℂ ∂ν +
        r * ∫ g, ⟪f, A g f'⟫_ℂ ∂ν + (starRingEnd ℂ r * ∫ g, ⟪f', A g f⟫_ℂ ∂ν +
          starRingEnd ℂ r * r * ∫ g, ⟪f', A g f'⟫_ℂ ∂ν) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint _ _) ((hint _ _).const_mul _),
        ← integral_add ((hint _ _).const_mul _) ((hint _ _).const_mul _),
        ← integral_add (f := fun g ↦ ⟪f, A g f⟫_ℂ + r * ⟪f, A g f'⟫_ℂ)
          (g := fun g ↦ starRingEnd ℂ r * ⟪f', A g f⟫_ℂ + starRingEnd ℂ r * r * ⟪f', A g f'⟫_ℂ)
          ((hint _ _).add ((hint _ _).const_mul _))
          (((hint _ _).const_mul _).add ((hint _ _).const_mul _))]
      refine integral_congr_ae (.of_forall fun g ↦ ?_)
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right]
      ring
    rw [h2] at h1
    refine h1.congr_fun fun j ↦ ?_
    push_cast
    rfl
  have h1 := (key 1).sub (key (-1))
  have h2 := ((key Complex.I).sub (key (-Complex.I))).mul_left (-Complex.I)
  have h3 := (h1.add h2).mul_left (1 / 4 : ℂ)
  have hsq : ∀ w : ℂ, (‖w‖ ^ 2 : ℂ) = starRingEnd ℂ w * w := fun w ↦ (Complex.conj_mul' w).symm
  convert h3 using 1
  · funext j
    have h4 : ⟪f, φ j⟫_ℂ = starRingEnd ℂ ⟪φ j, f⟫_ℂ := (inner_conj_symm f (φ j)).symm
    simp only [hsq, inner_add_right, inner_smul_right, map_add, map_mul, map_neg, map_one, h4,
      Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring
  · simp only [map_neg, map_one, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring

end Average

/-- A double series with summable weights and bounded rows. -/
theorem summable_mul_of_tsum_le {η ι : Type*} {w : η → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hw : Summable w)
    {G : η × ι → ℝ} (hG0 : ∀ q, 0 ≤ G q) (hG : ∀ k, Summable fun j ↦ G (k, j)) {C : ℝ}
    (hC : ∀ k, ∑' j, G (k, j) ≤ C) : Summable fun q ↦ w q.1 * G q := by
  refine (summable_prod_of_nonneg fun q ↦ mul_nonneg (hw0 _) (hG0 _)).2
    ⟨fun k ↦ (hG k).mul_left (w k), ?_⟩
  refine Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun j ↦ mul_nonneg (hw0 _) (hG0 _))
    (fun k ↦ ?_) (hw.mul_right C)
  exact (tsum_mul_left (a := w k) (f := fun j ↦ G (k, j))).trans_le
    (mul_le_mul_of_nonneg_left (hC k) (hw0 k))

namespace IsThermalFamily

variable {Z η ι : Type*} {u : Z → ℝ} {T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {β : ℝ} {ψ : η → ℓ²(Z, ℂ)}
  {lam p : η → ℝ} {z : ℝ} {φ : ι → ℓ²(Z, ℂ)} {ω : ι → ℝ}
  {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] {ν : Measure K} [IsProbabilityMeasure ν]
  [ν.IsMulLeftInvariant] {A : K → ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}

/-- **The expectation value over the fixed vectors of a compact group** as an average of twisted
traces. -/
theorem hasSum_exp_inner_fixed (h : IsThermalFamily u T β ψ lam p z) (hT : IsSelfAdjoint T)
    {v : HilbertBasis η ℂ ℓ²(Z, ℂ)} (hv : ⇑v = ψ)
    (hA : ∀ g f, ‖A g f‖ = ‖f‖) (hmul : ∀ g h f, A (g * h) f = A g (A h f))
    (hc : ∀ f f', Continuous fun g ↦ ⟪f, A g f'⟫_ℂ)
    (hφ1 : Orthonormal ℂ φ) (hφe : ∀ j x, u x * φ j x + T (φ j) x = ω j * φ j x)
    (hφ : ∀ j g, A g (φ j) = φ j)
    (hφc : ∀ f, (∀ g, A g f = f) → HasSum (fun j ↦ ‖⟪φ j, f⟫_ℂ‖ ^ 2) (‖f‖ ^ 2))
    (O : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) :
    HasSum (fun j ↦ (Real.exp (-(β * ω j)) : ℂ) * ⟪φ j, O (φ j)⟫_ℂ)
      (∫ g, twistedPartition β ψ lam (A g * O) ∂ν) := by
  have hcount : Countable η := by
    have h1 := h.hasSum.summable.countable_support
    have h2 : Function.support p = Set.univ := Set.eq_univ_of_forall fun k ↦ (h.weight_pos k).ne'
    rw [h2] at h1
    exact Set.countable_univ_iff.1 h1
  have hO : ∀ k, ‖O (ψ k)‖ ≤ ‖O‖ := fun k ↦
    (O.le_opNorm _).trans_eq (by rw [h.orthonormal.1, mul_one])
  have hb1 : ∀ g k, ‖(Real.exp (-(β * lam k)) : ℂ) * ⟪ψ k, A g (O (ψ k))⟫_ℂ‖ ≤
      Real.exp (-(β * lam k)) * ‖O‖ := fun g k ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (Real.exp_pos _).le
    rw [hA, h.orthonormal.1, one_mul]
    exact hO k
  have hcont : ∀ k, Continuous fun g ↦ (Real.exp (-(β * lam k)) : ℂ) * ⟪ψ k, A g (O (ψ k))⟫_ℂ :=
    fun k ↦ continuous_const.mul (hc _ _)
  -- the sum over the eigenvectors
  have h1 : HasSum (fun k ↦ (Real.exp (-(β * lam k)) : ℂ) * ∫ g, ⟪ψ k, A g (O (ψ k))⟫_ℂ ∂ν)
      (∫ g, twistedPartition β ψ lam (A g * O) ∂ν) := by
    have h2 := hasSum_integral_of_summable_integral_norm (μ := ν)
      (F := fun k g ↦ (Real.exp (-(β * lam k)) : ℂ) * ⟪ψ k, A g (O (ψ k))⟫_ℂ)
      (fun k ↦ (hcont k).integrable_of_hasCompactSupport (.of_compactSpace _))
      (Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun g ↦ norm_nonneg _) (fun k ↦ by
        have h3 := integral_mono (μ := ν)
          ((hcont k).norm.integrable_of_hasCompactSupport (.of_compactSpace _))
          (integrable_const _) fun g ↦ hb1 g k
        simpa using h3) (h.summable_exp.mul_right ‖O‖))
    simp only [integral_const_mul] at h2
    exact h2
  -- the double sum
  set F : η × ι → ℂ := fun q ↦ (Real.exp (-(β * lam q.1)) : ℂ) *
    (⟪ψ q.1, φ q.2⟫_ℂ * ⟪φ q.2, O (ψ q.1)⟫_ℂ) with hF
  have hrow : ∀ k, HasSum (fun j ↦ F (k, j))
      ((Real.exp (-(β * lam k)) : ℂ) * ∫ g, ⟪ψ k, A g (O (ψ k))⟫_ℂ ∂ν) := fun k ↦
    (hasSum_inner_mul_inner_fixed (ν := ν) hA hmul hc hφ hφc (ψ k) (O (ψ k))).mul_left
      (Real.exp (-(β * lam k)) : ℂ)
  have hcol : ∀ j, HasSum (fun k ↦ F (k, j))
      ((Real.exp (-(β * ω j)) : ℂ) * ⟪φ j, O (φ j)⟫_ℂ) := fun j ↦ by
    have h2 := v.hasSum_inner_mul_inner (ContinuousLinearMap.adjoint O (φ j)) (φ j)
    rw [ContinuousLinearMap.adjoint_inner_left] at h2
    refine (h2.mul_left (Real.exp (-(β * ω j)) : ℂ)).congr_fun fun k ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, hv, hF]
    by_cases hkj : lam k = ω j
    · simp only [hkj]
      ring
    · have h3 := h.inner_eigenvector_eq_zero hT hφe hkj
      simp only
      rw [h3]
      ring
  have hs : Summable F := by
    have hbes : ∀ f : ℓ²(Z, ℂ), Summable (fun j ↦ ‖⟪φ j, f⟫_ℂ‖ ^ 2) ∧
        ∑' j, ‖⟪φ j, f⟫_ℂ‖ ^ 2 ≤ ‖f‖ ^ 2 := fun f ↦
      ⟨hφ1.inner_products_summable f, hφ1.tsum_inner_products_le f⟩
    have hGs := summable_mul_of_tsum_le (fun k ↦ (Real.exp_pos (-(β * lam k))).le) h.summable_exp
      (G := fun q : η × ι ↦ ‖⟪φ q.2, ψ q.1⟫_ℂ‖ ^ 2 + ‖⟪φ q.2, O (ψ q.1)⟫_ℂ‖ ^ 2)
      (fun q ↦ by positivity) (fun k ↦ (hbes (ψ k)).1.add (hbes (O (ψ k))).1) (C := 1 + ‖O‖ ^ 2)
      fun k ↦ by
        have h3 := (hbes (ψ k)).1.tsum_add (hbes (O (ψ k))).1
        have h4 := (hbes (ψ k)).2
        have h5 := (hbes (O (ψ k))).2.trans (pow_le_pow_left₀ (norm_nonneg _) (hO k) 2)
        rw [h.orthonormal.1, one_pow] at h4
        exact h3.trans_le (add_le_add h4 h5)
    refine Summable.of_norm_bounded hGs fun q ↦ ?_
    have h6 : ‖F q‖ = Real.exp (-(β * lam q.1)) *
        (‖⟪φ q.2, ψ q.1⟫_ℂ‖ * ‖⟪φ q.2, O (ψ q.1)⟫_ℂ‖) := by
      rw [hF, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        norm_inner_symm (ψ q.1)]
    rw [h6]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    nlinarith [sq_nonneg (‖⟪φ q.2, ψ q.1⟫_ℂ‖ - ‖⟪φ q.2, O (ψ q.1)⟫_ℂ‖),
      norm_nonneg ⟪φ q.2, ψ q.1⟫_ℂ, norm_nonneg ⟪φ q.2, O (ψ q.1)⟫_ℂ]
  have h2 : ∑' q, F q = ∫ g, twistedPartition β ψ lam (A g * O) ∂ν :=
    (hs.hasSum.prod_fiberwise hrow).unique h1
  have h3 := ((Equiv.prodComm ι η).hasSum_iff.2 hs.hasSum).prod_fiberwise hcol
  rwa [h2] at h3

end IsThermalFamily

end LGT

end

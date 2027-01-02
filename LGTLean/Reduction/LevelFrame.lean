/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PolarBand
import LGTLean.Reduction.DiagonalPenalty
import LGTLean.Reduction.PatternBasis
import LGTLean.Reduction.SectorLevels

/-!
# Resolving a growing band by diagonal observables

In the two-sided form estimate of `LGT.PatternGap.IsTransform`, let the first level of
the diagonal energy on the allowed configurations be `m₁`, with the rest at least `m₂`.
An energy excess `δ` above the lower bound controls the probability of leaving the first
level by `δ / ((1-r)(m₂-m₁))`. The bound applies to each superposition in the low band.
-/

open Filter ManyBody LGT.FluxTail LGT.LocalCutoff
open scoped lp InnerProductSpace

noncomputable section

namespace LGT.PatternGap

variable {𝔼 κ B ι : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B]
  {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {κ₀ η r E : ℝ}
  {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {F : Submodule ℂ (ConfigL2 𝔼 κ)}

/-- The missing probability for a diagonal model. No domain condition on the projection
is needed. The bound involves only the form at the given vector. -/
theorem norm_sq_outside_of_diagonal {X : Type*} [Finite ι] (d : X → ℝ) (p : ι → X)
    {m₁ m₂ : ℝ} (hm₁ : ∀ i, d (p i) = m₁) (w : ℓ²(X, ℂ))
    (hm₂ : ∀ x, w x ≠ 0 → (∀ i, p i ≠ x) → m₂ ≤ d x)
    (hs : Summable fun x ↦ d x * ‖w x‖ ^ 2)
    (K : Submodule ℂ ℓ²(X, ℂ)) [K.HasOrthogonalProjection]
    (hK : K = Submodule.span ℂ (Set.range fun i ↦ ketL2 (p i))) :
    m₁ * ‖w‖ ^ 2 + (m₂ - m₁) * ‖w - K.starProjection w‖ ^ 2 ≤ ∑' x, d x * ‖w x‖ ^ 2 := by
  classical
  let := Fintype.ofFinite ι
  let z := w - K.starProjection w
  have hp : ∀ i, z (p i) = 0 := fun i ↦ by
    rw [← inner_ketL2]
    exact (Submodule.mem_orthogonal _ _).1 (K.sub_starProjection_mem_orthogonal w) _
      (by rw [hK]; exact Submodule.subset_span ⟨i, rfl⟩)
  have he : ∀ x, (∀ i, p i ≠ x) → z x = w x := fun x hx ↦ by
    have h1 := hK.le (K.starProjection_apply_mem w)
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h1
    change (w - K.starProjection w) x = _
    rw [lp.coeFn_sub, Pi.sub_apply, ← ha, lp.coeFn_sum, Finset.sum_apply]
    have h2 : ∀ i, (a i • ketL2 (p i)) x = 0 := fun i ↦ by
      rw [lp.coeFn_smul, Pi.smul_apply, ketL2_apply, ite_eq_right (Ne.symm (hx i)), smul_zero]
    simp only [h2, Finset.sum_const_zero, sub_zero]
  have hw := (FluxTail.summable_norm_sq w).mul_left m₁
  have hz := (FluxTail.summable_norm_sq z).mul_left (m₂ - m₁)
  change m₁ * ‖w‖ ^ 2 + (m₂ - m₁) * ‖z‖ ^ 2 ≤ _
  rw [← tsum_norm_sq w, ← tsum_norm_sq z, ← tsum_mul_left, ← tsum_mul_left, ← hw.tsum_add hz]
  refine (hw.add hz).tsum_le_tsum (fun x ↦ ?_) hs
  change m₁ * ‖w x‖ ^ 2 + (m₂ - m₁) * ‖z x‖ ^ 2 ≤ _
  by_cases h : ∃ i, p i = x
  · obtain ⟨i, rfl⟩ := h
    simp [hp, hm₁]
  · have hx : ∀ i, p i ≠ x := fun i hi ↦ h ⟨i, hi⟩
    rw [he x hx]
    by_cases hw0 : w x = 0
    · simp [hw0]
    · linarith [mul_le_mul_of_nonneg_right (hm₂ x hw0 hx) (sq_nonneg ‖w x‖)]

/-- The probability of leaving a diagonal level, for every low-energy vector. -/
theorem IsTransform.leakage [Finite ι] (hT : IsTransform h I J 𝒞 V κ₀ η r U E)
    (hr : r ≤ 1) (hFc : IsClosed (F : Set (ConfigL2 𝔼 κ)))
    (hF : ∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F)
    {p : ι → 𝔼 → κ} {m₁ m₂ : ℝ} (hm₁ : ∀ i, ∑ b, h b (p i) = m₁)
    (hm₂ : ∀ χ ∈ F, ∀ x, χ x ≠ 0 → (∀ i, p i ≠ x) → m₂ ≤ ∑ b, h b x)
    {Ψ : ι → ConfigL2 𝔼 κ} {E' : ι → ℝ} {δ Δ : ℝ}
    (hΨ : IsGappedGroundSpaceOn F (fun x ↦ ∑ b, h b x) (∑ X, V X) Ψ E'
      (E + (1 - r) * m₁ - η) δ Δ)
    (K : Submodule ℂ (ConfigL2 𝔼 κ)) [K.HasOrthogonalProjection]
    (hK : K = Submodule.span ℂ (Set.range fun i ↦ ketL2 (p i)))
    {w : ConfigL2 𝔼 κ} (hw : w ∈ Submodule.span ℂ (Set.range Ψ)) :
    (1 - r) * (m₂ - m₁) * ‖U w - K.starProjection (U w)‖ ^ 2 ≤ δ * ‖w‖ ^ 2 := by
  have h1 : w ∈ F := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact hΨ.mem i) hw
  obtain ⟨z, -, hz, -, hub⟩ := hΨ.exists_energy_of_mem_span hw
  obtain ⟨hs, hform⟩ := hT.form w (z - (∑ X, V X) w) fun x ↦ by
    rw [lp.coeFn_sub, Pi.sub_apply, hz, add_sub_cancel_right]
  rw [sub_add_cancel] at hform
  have h2 := norm_sq_outside_of_diagonal (fun x ↦ ∑ b, h b x) p hm₁ (U w)
    (hm₂ _ (hT.map_mem F hFc hF w h1)) hs K hK
  have h3 : star U (U w) = w := DFunLike.congr_fun (Unitary.mem_iff.1 hT.mem_unitary).1 w
  have h4 : ‖U w‖ = ‖w‖ := by
    rw [@norm_eq_sqrt_re_inner ℂ, ← ContinuousLinearMap.adjoint_inner_right,
      show U.adjoint (U w) = w from h3, ← @norm_eq_sqrt_re_inner ℂ]
  rw [h4] at h2
  linarith [(abs_le.1 hform).1, mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hr)]

variable [Fintype ι]

/-- A basis labelled by the configurations `p i`, with error `s |S| + 3q` for every
diagonal test of norm at most one localized on `S`. The two vectors can be independent
superpositions. -/
structure IsDiagonalBasis (𝒟 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
    (p : ι → 𝔼 → κ) (Ψ φ : ι → ConfigL2 𝔼 κ) (s q : ℝ) : Prop where
  orthonormal : Orthonormal ℂ φ
  mem_span : ∀ i, φ i ∈ Submodule.span ℂ (Set.range Ψ)
  near : ∀ (S : Finset 𝔼) (f : (𝔼 → κ) → ℝ) (hf : ∀ x, |f x| ≤ 1),
    (∀ X, ¬(X ∩ S).Nonempty → ∀ T ∈ 𝒟 X, Commute T (mulOp f 1 hf)) →
    ∀ a b : ι → ℂ, ∑ i, ‖a i‖ ^ 2 = 1 → ∑ i, ‖b i‖ ^ 2 = 1 →
      ‖⟪∑ i, a i • φ i, mulOp f 1 hf (∑ i, b i • φ i)⟫_ℂ -
        ∑ i, starRingEnd ℂ (a i) * (b i * f (p i))‖ ≤ s * S.card + 3 * q

/-- The basis after a second, nearly local change of variables. It suffices that the two
changes together have size at most `s`, and the energy window has length at most `q`
times the lower bound on the gap. -/
theorem IsTransform.exists_diagonal_basis (hT : IsTransform h I J 𝒞 V κ₀ η r U E)
    (hr : r ≤ 1) (hFc : IsClosed (F : Set (ConfigL2 𝔼 κ)))
    (hF : ∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F)
    {p : ι → 𝔼 → κ} (hp : Function.Injective p)
    {m₁ m₂ : ℝ} (hm₁ : ∀ i, ∑ b, h b (p i) = m₁)
    (hm₂ : ∀ χ ∈ F, ∀ x, χ x ≠ 0 → (∀ i, p i ≠ x) → m₂ ≤ ∑ b, h b x)
    {Ψ : ι → ConfigL2 𝔼 κ} {E' : ι → ℝ} {δ Δ : ℝ}
    (hΨ : IsGappedGroundSpaceOn F (fun x ↦ ∑ b, h b x) (∑ X, V X) Ψ E'
      (E + (1 - r) * m₁ - η) δ Δ)
    {U₁ : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hU₁ : U₁ ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
    {𝒟 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
    {s q : ℝ} (hs : 0 ≤ s) (hN : IsNearlyLocal 𝒟 s (U * U₁))
    (hq : 0 ≤ q) (hq1 : q < 1) (hg : 0 < (1 - r) * (m₂ - m₁))
    (hδ : δ ≤ q * ((1 - r) * (m₂ - m₁))) :
    ∃ φ, IsDiagonalBasis 𝒟 p (fun i ↦ star U₁ (Ψ i)) φ s q := by
  classical
  let e := fun i ↦ ketL2 (p i)
  have he : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [e, inner_ketL2, ketL2_apply, hp.eq_iff]
  let K := Submodule.span ℂ (Set.range e)
  have : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
  have hU₁' : ∀ z, U₁ (star U₁ z) = z := DFunLike.congr_fun (Unitary.mem_iff.1 hU₁).2
  have hn : ∀ z, ‖U₁ z‖ = ‖z‖ := fun z ↦ by
    have hu : star U₁ (U₁ z) = z := DFunLike.congr_fun (Unitary.mem_iff.1 hU₁).1 z
    rw [@norm_eq_sqrt_re_inner ℂ, ← ContinuousLinearMap.adjoint_inner_right,
      show U₁.adjoint (U₁ z) = z from hu, ← @norm_eq_sqrt_re_inner ℂ]
  let ψ := fun i ↦ star U₁ (Ψ i)
  have hψ : Orthonormal ℂ ψ := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪star U₁ (Ψ i), star U₁ (Ψ j)⟫_ℂ = _
    rw [show ⟪star U₁ (Ψ i), star U₁ (Ψ j)⟫_ℂ = ⟪Ψ i, U₁ (star U₁ (Ψ j))⟫_ℂ from
      ContinuousLinearMap.adjoint_inner_left U₁ _ _, hU₁', orthonormal_iff_ite.1 hΨ.orthonormal]
  have hout : ∀ z ∈ Submodule.span ℂ (Set.range ψ),
      ‖(U * U₁) z - K.starProjection ((U * U₁) z)‖ ^ 2 ≤ q * ‖z‖ ^ 2 := fun z hz ↦ by
    have hw : U₁ z ∈ Submodule.span ℂ (Set.range Ψ) := by
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hz
      simp only [map_sum, map_smul, ψ, hU₁']
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have h1 := hT.leakage hr hFc hF hm₁ hm₂ hΨ K rfl hw
    rw [hn] at h1
    apply le_of_mul_le_mul_left _ hg
    exact h1.trans ((mul_le_mul_of_nonneg_right hδ (sq_nonneg _)).trans (le_of_eq (by ring)))
  obtain ⟨φ, ho, hm, hnear⟩ := BandComparison.exists_basis_of_leakage he hψ
    (mul_mem hT.mem_unitary hU₁) hq hq1 hout
  refine ⟨φ, ho, hm, fun S f hf hA a b ha hb ↦ ?_⟩
  have h1 := norm_mulOp_le f 1 hf zero_le_one
  have h2 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (isSelfAdjoint_mulOp f 1 hf)
  have h3 : ∀ i, mulOp f 1 hf (e i) = (f (p i) : ℂ) • e i := fun i ↦ by
    refine lp.ext (funext fun x ↦ ?_)
    by_cases h : x = p i
    · subst x
      rfl
    · rw [lp.coeFn_smul, Pi.smul_apply, mulOp_apply]
      simp [e, ketL2_apply, h]
  exact (hnear _ _ h1 (fun u v ↦ (h2 u v).symm) h3 a b ha hb).trans
    (add_le_add_left ((hN _ _ hA).trans (mul_le_of_le_one_right (by positivity) h1)) _)

end LGT.PatternGap

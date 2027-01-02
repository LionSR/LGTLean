/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ApproximateGroundStates
import LGTLean.Net.FlowComparison
import LGTLean.Net.LimitGroundState
import LGTLean.Net.StoneTheorem
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Nearly lowest vectors of finite systems give ground states of the infinite system

Let finite systems converge term by term to an infinite one (`ManyBody.ConvergesTermwise`). The
states at a site can have an infinite dimension. Let `ψ_{n,k}`, `k ∈ ν_n`, be unit vectors with
`‖H_n ψ_{n,k} - e_n ψ_{n,k}‖ ≤ δ_n`, `δ_n → 0`, where `e_n` is a lower bound of the energy on closed
subspaces that `H_n` preserves and that contain the local operators applied to `ψ_{n,k}`.

`ManyBody.ConvergesTermwise.isApproximateGroundState`: **the means over `k` of the vector states are
nearly ground states** of the dynamics of the infinite system. So their limits along ultrafilters
are ground states (`ManyBody.IsApproximateGroundState.exists_isGroundState`).

In contrast to `ManyBody.ConvergesTermwise.isGroundState` the finite systems need not have ground
states, and the states may be mixtures, for example means over translations.
-/

open Filter Topology MeasureTheory LGT PeriodicAverage
open scoped ComplexOrder InnerProductSpace lp

noncomputable section

namespace ManyBody

namespace UnitaryFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : E →L[ℂ] E}

/-- **Positive energies**: the correlation function of a vector under a nonnegative bounded
Hamiltonian has no Fourier components at negative energies. -/
theorem integral_inner_ofBounded_eq_zero (hA : IsSelfAdjoint A)
    (hA0 : ∀ x, 0 ≤ (⟪x, A x⟫_ℂ).re) {f : ℝ → ℂ} (hf : Integrable f)
    (hf0 : ∀ a : ℝ, 0 ≤ a → ∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) = 0) (x : E) :
    ∫ t, f t * ⟪x, ofBounded A hA (-t) x⟫_ℂ = 0 := by
  have hn : IsStarNormal A := hA.isStarNormal
  have hpos : 0 ≤ A := ContinuousLinearMap.nonneg_iff_isPositive.2
    ((ContinuousLinearMap.isPositive_iff_complex A).2 fun x ↦ by
      have h1 : ⟪A x, x⟫_ℂ = ⟪x, A x⟫_ℂ :=
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hA) x x
      have h2 : (starRingEnd ℂ) ⟪x, A x⟫_ℂ = ⟪x, A x⟫_ℂ := by rw [inner_conj_symm]; exact h1
      rw [h1]
      exact ⟨Complex.conj_eq_iff_re.1 h2, hA0 x⟩)
  have hspec : ∀ z ∈ spectrum ℂ A, z = (z.re : ℂ) ∧ 0 ≤ z.re := fun z hz ↦ by
    have h1 := hA.mem_spectrum_eq_re hz
    refine ⟨h1, spectrum_nonneg_of_nonneg hpos (𝕜 := ℝ) ?_⟩
    rw [h1] at hz
    exact (spectrum.algebraMap_mem_iff ℂ).1 hz
  set F : ℝ → ℂ → ℂ := fun t z ↦ f t * Complex.exp (t * Complex.I * z) with hF
  have hFb : ∀ t, ∀ z ∈ spectrum ℂ A, ‖F t z‖ ≤ ‖f t‖ := fun t z hz ↦ by
    rw [hF, norm_mul, (hspec z hz).1,
      show (t : ℂ) * Complex.I * (z.re : ℂ) = ((t * z.re : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have h3 : ∀ t : ℝ, cfc (F t) A = f t • (ofBounded A hA).toCLM (-t) := fun t ↦ by
    have e1 : cfc (F t) A = f t • cfc (fun z ↦ Complex.exp (t * Complex.I * z)) A :=
      cfc_const_mul _ _ A (by fun_prop)
    have e2 : cfc (fun z ↦ Complex.exp (t * Complex.I * z)) A =
        NormedSpace.exp ((t * Complex.I : ℂ) • A) := by
      rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ) (a := (t * Complex.I : ℂ) • A),
        ← cfc_comp_const_mul (t * Complex.I : ℂ) NormedSpace.exp A (by fun_prop)]
      simp only [Complex.exp_eq_exp_ℂ]
    rw [e1, e2]
    congr 1
    refine ContinuousLinearMap.ext fun y ↦ ?_
    change _ = ofBounded A hA (-t) y
    rw [ofBounded_apply]
    congr 3
    push_cast
    ring
  set g : ℝ → ℂ → ℂ := fun t z ↦ Complex.exp (t * Complex.I * z) with hg
  have hgc : Continuous (Function.uncurry g) := by
    change Continuous fun p : ℝ × ℂ ↦ Complex.exp (p.1 * Complex.I * p.2)
    fun_prop
  have hFc : ∀ t, ContinuousOn (F t) (spectrum ℂ A) := fun t ↦ by
    simp only [hF]
    fun_prop
  have hmk : ∀ t, ContinuousMap.mkD ((spectrum ℂ A).domRestrict (F t)) 0 =
      f t • ContinuousMap.mkD ((spectrum ℂ A).domRestrict (g t)) 0 := fun t ↦ by
    refine ContinuousMap.ext fun z ↦ ?_
    rw [smul_apply, ContinuousMap.mkD_apply_of_continuousOn (hFc t),
      ContinuousMap.mkD_apply_of_continuousOn (by simp only [hg]; fun_prop)]
    rfl
  have hint : Integrable fun t ↦ ContinuousMap.mkD ((spectrum ℂ A).domRestrict (F t)) 0 := by
    refine ⟨?_, ContinuousMap.hasFiniteIntegral_mkD_restrict_of_bound F _ (.of_forall hFc)
      (fun t ↦ ‖f t‖) hf.norm.hasFiniteIntegral (.of_forall hFb)⟩
    simp only [hmk]
    exact hf.aestronglyMeasurable.smul
      (ContinuousMap.aeStronglyMeasurable_mkD_restrict_of_uncurry _ _ hgc.continuousOn)
  have h1 := cfc_integral' F A (.of_forall hFc) hint hn
  have h2 : Integrable fun t ↦ cfc (F t) A := integrable_cfc' F A hint hn
  have h4 : cfc (fun z ↦ ∫ t, F t z) A = 0 := by
    rw [← cfc_zero ℂ A]
    refine cfc_congr fun z hz ↦ ?_
    obtain ⟨h5, h6⟩ := hspec z hz
    refine Eq.trans (integral_congr_ae (.of_forall fun t ↦ ?_)) (hf0 z.re h6)
    simp only [hF]
    conv_lhs => rw [h5]
    congr 2
    push_cast
    ring
  rw [h4] at h1
  have h5 := ((innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ E x)).integral_comp_comm h2
  rw [← h1, map_zero] at h5
  refine Eq.trans (integral_congr_ae (.of_forall fun t ↦ ?_)) h5
  change f t * ⟪x, ofBounded A hA (-t) x⟫_ℂ = ⟪x, cfc (F t) A x⟫_ℂ
  rw [h3, smul_apply, inner_smul_right]
  rfl

/-- **Positive energies on an invariant subspace**: let `e` be a lower bound of the energy on a
closed subspace `F` that `H` preserves, and `y ∈ F`. -/
theorem integral_inner_ofBounded_sub_eq_zero {H : E →L[ℂ] E} {e : ℝ}
    {F : Submodule ℂ E} [F.HasOrthogonalProjection] (hF : ∀ x ∈ F, H x ∈ F)
    (hlow : ∀ x ∈ F, e * ‖x‖ ^ 2 ≤ (⟪x, H x⟫_ℂ).re)
    (hA : IsSelfAdjoint (H - (e : ℂ) • (1 : E →L[ℂ] E))) {f : ℝ → ℂ} (hf : Integrable f)
    (hf0 : ∀ a : ℝ, 0 ≤ a → ∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) = 0) {y : E}
    (hy : y ∈ F) : ∫ t, f t * ⟪y, ofBounded _ hA (-t) y⟫_ℂ = 0 := by
  set A := H - (e : ℂ) • (1 : E →L[ℂ] E) with hAdef
  set P := F.starProjection with hP
  have hAx : ∀ x, A x = H x - (e : ℂ) • x := fun x ↦ rfl
  have hAF : ∀ x ∈ F, A x ∈ F := fun x hx ↦ sub_mem (hF x hx) (Submodule.smul_mem _ _ hx)
  have hsA := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hA
  have hPx : ∀ x, P x ∈ F := F.starProjection_apply_mem
  have hPF : ∀ x ∈ F, P x = x := fun x hx ↦ F.starProjection_eq_self_iff.2 hx
  -- the projection commutes with the energy
  have hcomm : ∀ x, P (A x) = A (P x) := fun x ↦ by
    refine F.eq_starProjection_of_mem_of_inner_eq_zero (hAF _ (hPx x)) fun w hw ↦ ?_
    rw [← map_sub]
    have h1 : ⟪A (x - P x), w⟫_ℂ = ⟪x - P x, A w⟫_ℂ := hsA _ _
    rw [h1]
    exact F.starProjection_inner_eq_zero x _ (hAF w hw)
  set B := A ∘L P with hB
  have hBs : IsSelfAdjoint B := by
    refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun x z ↦ ?_
    change ⟪A (P x), z⟫_ℂ = ⟪x, A (P z)⟫_ℂ
    have h1 : ⟪A (P x), z⟫_ℂ = ⟪P x, A z⟫_ℂ := hsA _ _
    rw [h1, ← hcomm, Submodule.inner_starProjection_left_eq_right]
  have hB0 : ∀ x, 0 ≤ (⟪x, B x⟫_ℂ).re := fun x ↦ by
    change 0 ≤ (⟪x, A (P x)⟫_ℂ).re
    have h1 : ⟪x, A (P x)⟫_ℂ = ⟪P x, A (P x)⟫_ℂ := by
      conv_lhs => rw [← hPF _ (hAF _ (hPx x))]
      rw [← Submodule.inner_starProjection_left_eq_right]
    have h2 := hlow _ (hPx x)
    rw [h1, hAx, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_re]
    have h3 : ((e : ℂ) * ((‖P x‖ : ℂ) ^ 2)).re = e * ‖P x‖ ^ 2 := by norm_cast
    exact sub_nonneg.2 (h3.trans_le h2)
  have hAB : Commute A B := ContinuousLinearMap.ext fun x ↦ by
    change A (A (P x)) = A (P (A x))
    rw [hcomm]
  have h1 : ∀ t, ofBounded A hA t y = ofBounded B hBs t y := fun t ↦ by
    have h2 := norm_ofBounded_sub_le hBs hA hAB.symm t y
    have h3 : A y - B y = 0 := by
      change A y - A (P y) = 0
      rw [hPF y hy, sub_self]
    rw [h3, norm_zero, mul_zero] at h2
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  refine Eq.trans (integral_congr_ae (.of_forall fun t ↦ ?_))
    (integral_inner_ofBounded_eq_zero hBs hB0 hf hf0 y)
  change f t * ⟪y, ofBounded A hA (-t) y⟫_ℂ = _
  rw [h1]

theorem isSelfAdjoint_sub_smul_one {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (e : ℝ) :
    IsSelfAdjoint (H - (e : ℂ) • (1 : E →L[ℂ] E)) :=
  hH.sub (.smul (Complex.conj_ofReal e) (.one _))

/-- A constant energy does not change the evolution of the operators. -/
theorem conj_ofBounded_sub {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (e t : ℝ) (X : E →L[ℂ] E) :
    (ofBounded _ (isSelfAdjoint_sub_smul_one hH e)).conj t X = flow H t X := by
  have h1 : ofBounded _ (isSelfAdjoint_sub_smul_one hH e) = (ofBounded H hH).rotate e := by
    let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
    refine UnitaryFlow.ext fun t x ↦ ?_
    set c : ℂ := ((e * t : ℝ) : ℂ) * Complex.I with hc
    have h2 : (-Complex.I * t) • (H - (e : ℂ) • (1 : E →L[ℂ] E)) =
        algebraMap ℂ (E →L[ℂ] E) c + (-Complex.I * t) • H := by
      rw [Algebra.algebraMap_eq_smul_one, hc, smul_sub, smul_smul, sub_eq_add_neg, add_comm,
        ← neg_smul]
      congr 2
      push_cast
      ring
    rw [rotate_apply, ofBounded_apply, ofBounded_apply, h2,
      NormedSpace.exp_add_of_commute (Algebra.commutes c _),
      ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one]
    rfl
  rw [h1, conj_rotate, conj_ofBounded]

/-- **A vector with a small energy does not move.** -/
theorem norm_ofBounded_sub_self_le (hA : IsSelfAdjoint A) (t : ℝ) (x : E) :
    ‖ofBounded A hA t x - x‖ ≤ |t| * ‖A x‖ := by
  have h1 := norm_ofBounded_sub_le (.zero _) hA (Commute.zero_left A) t x
  rw [ofBounded_apply (0 : E →L[ℂ] E), smul_zero, NormedSpace.exp_zero] at h1
  simpa using h1

/-- **The condition of a ground state for a nearly lowest vector.** -/
theorem norm_integral_inner_flow_le {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) {e δ : ℝ}
    {F : Submodule ℂ E} [F.HasOrthogonalProjection] (hF : ∀ x ∈ F, H x ∈ F)
    (hlow : ∀ x ∈ F, e * ‖x‖ ^ 2 ≤ (⟪x, H x⟫_ℂ).re) {f : ℝ → ℂ} (hf : Integrable f)
    (hf0 : ∀ a : ℝ, 0 ≤ a → ∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) = 0) {ψ : E}
    (hψ : ‖ψ‖ = 1) (hδ : ‖H ψ - (e : ℂ) • ψ‖ ≤ δ) {Y : E →L[ℂ] E} (hY : Y ψ ∈ F) :
    ‖∫ t, f t * ⟪Y ψ, flow H t Y ψ⟫_ℂ‖ ≤ ‖Y‖ ^ 2 * ∫ t, ‖f t‖ * min 2 (|t| * δ) := by
  set U := ofBounded _ (isSelfAdjoint_sub_smul_one hH e) with hU
  have hYψ : ‖Y ψ‖ ≤ ‖Y‖ := by simpa [hψ] using Y.le_opNorm ψ
  have h1 : ∀ t, ⟪Y ψ, flow H t Y ψ⟫_ℂ =
      ⟪Y ψ, U (-t) (Y ψ)⟫_ℂ + ⟪Y ψ, U (-t) (Y (U t ψ - ψ))⟫_ℂ := fun t ↦ by
    rw [← conj_ofBounded_sub hH e, conj_apply, ← inner_add_right, ← map_add, ← map_add,
      add_sub_cancel]
  have h2 : ∀ t, ‖U t ψ - ψ‖ ≤ min 2 (|t| * δ) := fun t ↦ by
    refine le_min ((norm_sub_le _ _).trans ?_)
      ((norm_ofBounded_sub_self_le _ t ψ).trans (mul_le_mul_of_nonneg_left hδ (abs_nonneg t)))
    rw [LinearIsometry.norm_map, hψ]
    norm_num
  have h3 : ∀ t, ‖f t * ⟪Y ψ, U (-t) (Y (U t ψ - ψ))⟫_ℂ‖ ≤
      ‖Y‖ ^ 2 * (‖f t‖ * min 2 (|t| * δ)) := fun t ↦ by
    rw [norm_mul]
    have h4 : ‖⟪Y ψ, U (-t) (Y (U t ψ - ψ))⟫_ℂ‖ ≤ ‖Y‖ * (‖Y‖ * min 2 (|t| * δ)) := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul hYψ ?_ (norm_nonneg _) (norm_nonneg _))
      rw [LinearIsometry.norm_map]
      exact (Y.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h2 t) (norm_nonneg _))
    calc _ ≤ ‖f t‖ * (‖Y‖ * (‖Y‖ * min 2 (|t| * δ))) :=
          mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
      _ = _ := by ring
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have i1 : Integrable fun t ↦ f t * ⟪Y ψ, U (-t) (Y ψ)⟫_ℂ :=
    hf.mul_bdd (c := ‖Y‖ * ‖Y‖) (continuous_const.inner
      ((U.continuous _).comp continuous_neg)).aestronglyMeasurable (.of_forall fun t ↦ by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [LinearIsometry.norm_map]
        exact mul_le_mul hYψ hYψ (norm_nonneg _) (norm_nonneg _))
  have i2 : Integrable fun t ↦ ‖f t‖ * min 2 (|t| * δ) :=
    hf.norm.mul_bdd (c := 2) (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (le_min zero_le_two (by positivity))]
        exact min_le_left _ _)
  have hcont : Continuous fun t ↦ ⟪Y ψ, flow H t Y ψ⟫_ℂ :=
    continuous_const.inner ((LGT.PeriodicAverage.continuous_flow H Y).clm_apply continuous_const)
  have i3 : Integrable fun t ↦ f t * ⟪Y ψ, U (-t) (Y (U t ψ - ψ))⟫_ℂ := by
    have h4 : ∀ t, ⟪Y ψ, U (-t) (Y (U t ψ - ψ))⟫_ℂ =
        ⟪Y ψ, flow H t Y ψ⟫_ℂ - ⟪Y ψ, U (-t) (Y ψ)⟫_ℂ := fun t ↦ by rw [h1]; ring
    refine (i2.const_mul (‖Y‖ ^ 2)).mono' (hf.aestronglyMeasurable.mul ?_) (.of_forall h3)
    simp only [h4]
    exact (hcont.sub (continuous_const.inner
      ((U.continuous _).comp continuous_neg))).aestronglyMeasurable
  simp only [h1, mul_add]
  rw [integral_add i1 i3, integral_inner_ofBounded_sub_eq_zero hF hlow _ hf hf0 hY, zero_add,
    ← integral_const_mul]
  exact norm_integral_le_of_norm_le (i2.const_mul _) (.of_forall h3)

/-- The same for an evolution `T t` near `e^{itH} Y e^{-itH}`. -/
theorem norm_integral_inner_le_add {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) {e δ : ℝ}
    {F : Submodule ℂ E} [F.HasOrthogonalProjection] (hF : ∀ x ∈ F, H x ∈ F)
    (hlow : ∀ x ∈ F, e * ‖x‖ ^ 2 ≤ (⟪x, H x⟫_ℂ).re) {f : ℝ → ℂ} (hf : Integrable f)
    (hf0 : ∀ a : ℝ, 0 ≤ a → ∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) = 0) {ψ : E}
    (hψ : ‖ψ‖ = 1) (hδ : ‖H ψ - (e : ℂ) • ψ‖ ≤ δ) {Y : E →L[ℂ] E} (hY : Y ψ ∈ F)
    {T : ℝ → E →L[ℂ] E} (hT : Continuous T) (hTn : ∀ t, ‖T t‖ ≤ ‖Y‖) :
    ‖∫ t, f t * ⟪Y ψ, T t ψ⟫_ℂ‖ ≤ ‖Y‖ ^ 2 * (∫ t, ‖f t‖ * min 2 (|t| * δ)) +
      ‖Y‖ * ∫ t, ‖f t‖ * ‖T t - flow H t Y‖ := by
  have hn : ∀ Z : E →L[ℂ] E, ‖Z ψ‖ ≤ ‖Z‖ := fun Z ↦ by
    have h1 := Z.le_opNorm ψ
    rwa [hψ, mul_one] at h1
  have hb : ∀ {Z : ℝ → E →L[ℂ] E}, Continuous Z → (∀ t, ‖Z t‖ ≤ ‖Y‖) →
      Integrable fun t ↦ f t * ⟪Y ψ, Z t ψ⟫_ℂ := fun hZ hc ↦ hf.mul_bdd (c := ‖Y‖ * ‖Y‖)
    (continuous_const.inner (hZ.clm_apply continuous_const)).aestronglyMeasurable
    (.of_forall fun t ↦ (norm_inner_le_norm _ _).trans
      (mul_le_mul (hn Y) ((hn _).trans (hc t)) (norm_nonneg _) (norm_nonneg _)))
  have hfc := LGT.PeriodicAverage.continuous_flow H Y
  have i1 := hb hT hTn
  have i2 := hb hfc fun t ↦ (norm_flow_eq hH t Y).le
  have h3 : ‖∫ t, (f t * ⟪Y ψ, T t ψ⟫_ℂ - f t * ⟪Y ψ, flow H t Y ψ⟫_ℂ)‖ ≤
      ‖Y‖ * ∫ t, ‖f t‖ * ‖T t - flow H t Y‖ := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hf.norm.mul_bdd (c := ‖Y‖ + ‖Y‖)
      (hT.sub hfc).norm.aestronglyMeasurable
      (.of_forall fun t ↦ ?_)).const_mul _) (.of_forall fun t ↦ ?_)
    · rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (hTn t) (norm_flow_eq hH t Y).le)
    · rw [← mul_sub, ← inner_sub_right, norm_mul]
      calc _ ≤ ‖f t‖ * (‖Y‖ * ‖T t - flow H t Y‖) :=
            mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
              (mul_le_mul (hn Y) (hn (T t - flow H t Y)) (norm_nonneg _) (norm_nonneg _)))
                (norm_nonneg _)
        _ = _ := by ring
  rw [integral_sub i1 i2] at h3
  have h2 := norm_integral_inner_flow_le hH hF hlow hf hf0 hψ hδ hY
  calc _ = ‖(∫ t, f t * ⟪Y ψ, flow H t Y ψ⟫_ℂ) +
        ((∫ t, f t * ⟪Y ψ, T t ψ⟫_ℂ) - ∫ t, f t * ⟪Y ψ, flow H t Y ψ⟫_ℂ)‖ := by
        rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h2 h3)

omit [CompleteSpace E] in
/-- The difference of two evolutions in the mean with a filter. -/
theorem tendsto_integral_norm_sub {f : ℝ → ℂ} (hf : Integrable f) {T : ℝ → E →L[ℂ] E}
    {T' : ℕ → ℝ → E →L[ℂ] E} (hT : Continuous T) (hT' : ∀ n, Continuous (T' n)) {c : ℝ}
    (hc : ∀ t, ‖T t‖ ≤ c) (hc' : ∀ n t, ‖T' n t‖ ≤ c)
    (h : ∀ t, Tendsto (fun n ↦ T' n t) atTop (𝓝 (T t))) :
    Tendsto (fun n ↦ ∫ t, ‖f t‖ * ‖T t - T' n t‖) atTop (𝓝 0) := by
  have h1 := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun n t ↦ ‖f t‖ * ‖T t - T' n t‖) (f := fun _ ↦ 0)
    (fun t ↦ ‖f t‖ * (c + c)) (fun n ↦ hf.aestronglyMeasurable.norm.mul
      (hT.sub (hT' n)).norm.aestronglyMeasurable)
    (hf.norm.mul_const _) (fun n ↦ .of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hc t) (hc' n t)))
        (norm_nonneg _))
    (.of_forall fun t ↦ by
      have h2 := ((h t).const_sub (T t)).norm
      rw [sub_self, norm_zero] at h2
      simpa using h2.const_mul ‖f t‖)
  simpa using h1

/-- **A nearly lowest vector is nearly invariant**, for an operator `T` near the evolution
`e^{itH} X e^{-itH}`. -/
theorem norm_inner_evolution_sub_le {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) {e δ : ℝ} {ψ : E}
    (hψ : ‖ψ‖ = 1) (hδ : ‖H ψ - (e : ℂ) • ψ‖ ≤ δ) (T X : E →L[ℂ] E) (t : ℝ) :
    ‖⟪ψ, T ψ⟫_ℂ - ⟪ψ, X ψ⟫_ℂ‖ ≤ ‖T - flow H t X‖ + 2 * ‖X‖ * (|t| * δ) := by
  set U := ofBounded _ (isSelfAdjoint_sub_smul_one hH e) with hU
  have hn : ∀ (Z : E →L[ℂ] E) x, ‖⟪ψ, Z x⟫_ℂ‖ ≤ ‖Z‖ * ‖x‖ := fun Z x ↦ by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hψ, one_mul]
    exact Z.le_opNorm x
  have h2 : ∀ t, ‖U t ψ - ψ‖ ≤ |t| * δ := fun t ↦
    (norm_ofBounded_sub_self_le _ t ψ).trans (mul_le_mul_of_nonneg_left hδ (abs_nonneg t))
  have h3 : ⟪ψ, flow H t X ψ⟫_ℂ = ⟪U t ψ, X (U t ψ)⟫_ℂ := by
    rw [← conj_ofBounded_sub hH e, conj_apply, ← inner_apply_left]
  have h4 : ⟪ψ, T ψ⟫_ℂ - ⟪ψ, X ψ⟫_ℂ = ⟪ψ, (T - flow H t X) ψ⟫_ℂ +
      (⟪U t ψ - ψ, X (U t ψ)⟫_ℂ + ⟪ψ, X (U t ψ - ψ)⟫_ℂ) := by
    rw [_root_.sub_apply, inner_sub_right, h3, inner_sub_left, map_sub, inner_sub_right]
    ring
  rw [h4]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans ?_))
  · have h5 := hn (T - flow H t X) ψ
    rwa [hψ, mul_one] at h5
  · have h5 : ‖⟪U t ψ - ψ, X (U t ψ)⟫_ℂ‖ ≤ |t| * δ * ‖X‖ := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul (h2 t) ?_ (norm_nonneg _)
        ((norm_nonneg _).trans (h2 t)))
      have h6 := X.le_opNorm (U t ψ)
      rwa [LinearIsometry.norm_map, hψ, mul_one] at h6
    have h6 := (hn X (U t ψ - ψ)).trans (mul_le_mul_of_nonneg_left (h2 t) (norm_nonneg X))
    linarith

/-- The errors vanish with `δ`. -/
theorem tendsto_integral_min {f : ℝ → ℂ} (hf : Integrable f) {δ : ℕ → ℝ} (hδ0 : ∀ n, 0 ≤ δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ t, ‖f t‖ * min 2 (|t| * δ n)) atTop (𝓝 0) := by
  have h1 := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun n t ↦ ‖f t‖ * min 2 (|t| * δ n)) (f := fun _ ↦ 0) (fun t ↦ ‖f t‖ * 2)
    (fun n ↦ hf.aestronglyMeasurable.norm.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (hf.norm.mul_const _) (fun n ↦ .of_forall fun t ↦ by
      have h2 : 0 ≤ min 2 (|t| * δ n) :=
        le_min zero_le_two (mul_nonneg (abs_nonneg t) (hδ0 n))
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _))
    (.of_forall fun t ↦ by
      have h2 := (tendsto_const_nhds (x := (2 : ℝ))).min (hδ.const_mul |t|)
      rw [mul_zero, min_eq_right zero_le_two] at h2
      simpa using h2.const_mul ‖f t‖)
  simpa using h1

end UnitaryFlow

/-! ### Means of vector states -/

/-- The norm of a mean. -/
theorem norm_mean_le {ν : Type*} [Fintype ν] [Nonempty ν] {a : ν → ℂ} {c : ℝ}
    (h : ∀ k, ‖a k‖ ≤ c) : ‖(Fintype.card ν : ℂ)⁻¹ * ∑ k, a k‖ ≤ c := by
  have h1 : (0 : ℝ) < Fintype.card ν := Nat.cast_pos.2 Fintype.card_pos
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ h1]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ h k).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

section Mean

variable {𝔼 κ ν : Type*} [Fintype ν]

/-- **The mean of vector states** on the quasi-local operators. -/
def meanState (ψ : ν → ConfigL2 𝔼 κ) : quasiLocalStarAlgebra 𝔼 κ →L[ℂ] ℂ :=
  (Fintype.card ν : ℂ)⁻¹ • ∑ k, vectorState (quasiLocalStarAlgebra 𝔼 κ) (ψ k)

theorem meanState_apply (ψ : ν → ConfigL2 𝔼 κ) (X : quasiLocalStarAlgebra 𝔼 κ) :
    meanState ψ X = (Fintype.card ν : ℂ)⁻¹ * ∑ k, ⟪ψ k, X.val (ψ k)⟫_ℂ := by
  rw [meanState, smul_apply, sum_apply, smul_eq_mul]
  rfl

variable [Nonempty ν] {ψ : ν → ConfigL2 𝔼 κ} (hψ : ∀ k, ‖ψ k‖ = 1)
include hψ

theorem norm_meanState_le : ‖meanState ψ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦ ?_
  rw [meanState_apply, one_mul]
  refine norm_mean_le fun k ↦ ?_
  have h1 := norm_vectorFunctional_apply_le (ψ k) X.val
  rw [hψ, one_pow, mul_one] at h1
  exact h1

theorem isState_meanState : IsState (meanState ψ) where
  map_one := by
    have h1 : (Fintype.card ν : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have h2 : ∀ k, ⟪ψ k, (1 : quasiLocalStarAlgebra 𝔼 κ).val (ψ k)⟫_ℂ = 1 := fun k ↦
      (isState_vectorState (𝒬 := quasiLocalStarAlgebra 𝔼 κ) (hψ k)).map_one
    rw [meanState_apply, Finset.sum_congr rfl fun k _ ↦ h2 k, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, inv_mul_cancel₀ h1]
  nonneg X := by
    have h1 : (0 : ℂ) ≤ (Fintype.card ν : ℂ)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
      exact Complex.zero_le_real.2 (by positivity)
    rw [meanState_apply]
    exact mul_nonneg h1 (Finset.sum_nonneg fun k _ ↦
      (isState_vectorState (𝒬 := quasiLocalStarAlgebra 𝔼 κ) (hψ k)).nonneg X)

end Mean

/-! ### Finite systems -/

namespace ConvergesTermwise

variable {𝔼 κ : Type*} [DecidableEq 𝔼] {Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  {r : 𝔼 → ℕ} {s q : ℕ} {χ K : ℝ} {Λ : ℕ → Finset 𝔼}
  {Φ' : ℕ → Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  (h : ConvergesTermwise atTop Φ' Λ Φ r s q χ K) {ν : ℕ → Type*} [∀ n, Fintype (ν n)]
  [∀ n, Nonempty (ν n)] {ψ : ∀ n, ν n → ConfigL2 𝔼 κ} {e δ : ℕ → ℝ}
  {F : ℕ → Submodule ℂ (ConfigL2 𝔼 κ)} [∀ n, (F n).HasOrthogonalProjection]
include h

/-- The evolutions converge, without on-site energies. -/
theorem tendsto_flow_totalOn (t : ℝ) (X : quasiLocalStarAlgebra 𝔼 κ) :
    Tendsto (fun n ↦ flow (Potential.totalOn (Λ n) (Φ' n)) t X.val) atTop
      (𝓝 (h.limit.isDecayingPotential.starDynamics (fun _ _ ↦ 0) t X).val) := by
  have h1 := h.tendsto_conj t X
  simp only [conj_onSiteFlow_zero] at h1
  exact h1

/-- The condition at positive energies, for local operators. -/
theorem tendsto_integral_meanState (hψ : ∀ n k, ‖ψ n k‖ = 1)
    (hF : ∀ n, ∀ x ∈ F n, Potential.totalOn (Λ n) (Φ' n) x ∈ F n)
    (hlow : ∀ n, ∀ x ∈ F n, e n * ‖x‖ ^ 2 ≤ (⟪x, Potential.totalOn (Λ n) (Φ' n) x⟫_ℂ).re)
    (hres : ∀ n k, ‖Potential.totalOn (Λ n) (Φ' n) (ψ n k) - (e n : ℂ) • ψ n k‖ ≤ δ n)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hloc : ∀ S₀, ∀ᶠ n in atTop, ∀ X ∈ (configNet 𝔼 κ).region S₀, ∀ k, X (ψ n k) ∈ F n)
    {f : ℝ → ℂ} (hf : Integrable f)
    (hf0 : ∀ a : ℝ, 0 ≤ a → ∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) = 0)
    {S₀ : Finset 𝔼} {Y : quasiLocalStarAlgebra 𝔼 κ} (hY : Y.val ∈ (configNet 𝔼 κ).region S₀) :
    Tendsto (fun n ↦ ∫ t, f t * meanState (ψ n)
      (star Y * h.limit.isDecayingPotential.starDynamics (fun _ _ ↦ 0) t Y)) atTop (𝓝 0) := by
  have hHs : ∀ n, IsSelfAdjoint (Potential.totalOn (Λ n) (Φ' n)) := fun n ↦
    Potential.isSelfAdjoint_totalOn (h.finite n).star_eq (Λ n)
  have hδ0 : ∀ n, 0 ≤ δ n := fun n ↦
    (norm_nonneg _).trans (hres n (Classical.arbitrary _))
  set T : ℝ → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := fun t ↦
    (h.limit.isDecayingPotential.starDynamics (fun _ _ ↦ 0) t Y).val with hT
  have hTc : Continuous T :=
    continuous_subtypeVal.comp (h.limit.continuous_starDynamics Y)
  have hTn : ∀ t, ‖T t‖ ≤ ‖Y.val‖ := fun t ↦
    (h.limit.isDecayingPotential.norm_dynamics (fun _ _ ↦ 0) t ⟨Y.val, Y.property⟩).le
  have hsum := ((UnitaryFlow.tendsto_integral_min hf hδ0 hδ).const_mul (‖Y.val‖ ^ 2)).add
    ((UnitaryFlow.tendsto_integral_norm_sub hf hTc
      (fun n ↦ LGT.PeriodicAverage.continuous_flow (Potential.totalOn (Λ n) (Φ' n)) Y.val) hTn
      (fun n t ↦ (norm_flow_eq (hHs n) t Y.val).le)
      fun t ↦ h.tendsto_flow_totalOn t Y).const_mul ‖Y.val‖)
  rw [mul_zero, mul_zero, add_zero] at hsum
  refine squeeze_zero_norm' ?_ hsum
  filter_upwards [hloc S₀] with n hn'
  have hin : ∀ k t, ⟪ψ n k, (star Y *
      h.limit.isDecayingPotential.starDynamics (fun _ _ ↦ 0) t Y).val (ψ n k)⟫_ℂ =
        ⟪Y.val (ψ n k), T t (ψ n k)⟫_ℂ := fun k t ↦ by
    change ⟪ψ n k, (star Y.val * T t) (ψ n k)⟫_ℂ = _
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have i1 : ∀ k, Integrable fun t ↦ f t * ⟪Y.val (ψ n k), T t (ψ n k)⟫_ℂ := fun k ↦
    hf.mul_bdd (c := ‖Y.val (ψ n k)‖ * ‖Y.val‖)
      (continuous_const.inner (hTc.clm_apply continuous_const)).aestronglyMeasurable
      (.of_forall fun t ↦ (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (by
          have h1 := (T t).le_opNorm (ψ n k)
          rw [hψ, mul_one] at h1
          exact h1.trans (hTn t)) (norm_nonneg _)))
  have h1 : ∫ t, f t * meanState (ψ n) (star Y *
      h.limit.isDecayingPotential.starDynamics (fun _ _ ↦ 0) t Y) = (Fintype.card (ν n) : ℂ)⁻¹ *
        ∑ k, ∫ t, f t * ⟪Y.val (ψ n k), T t (ψ n k)⟫_ℂ := by
    rw [← integral_finsetSum _ fun k _ ↦ i1 k, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [meanState_apply, hin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1]
  exact norm_mean_le fun k ↦ UnitaryFlow.norm_integral_inner_le_add (hHs n) (hF n) (hlow n) hf hf0
    (hψ n k) (hres n k) (hn' _ hY k) hTc hTn

/-- **Nearly lowest vectors give states that are nearly ground states.** See the module
docstring. -/
theorem isApproximateGroundState (hψ : ∀ n k, ‖ψ n k‖ = 1)
    (hF : ∀ n, ∀ x ∈ F n, Potential.totalOn (Λ n) (Φ' n) x ∈ F n)
    (hlow : ∀ n, ∀ x ∈ F n, e n * ‖x‖ ^ 2 ≤ (⟪x, Potential.totalOn (Λ n) (Φ' n) x⟫_ℂ).re)
    (hres : ∀ n k, ‖Potential.totalOn (Λ n) (Φ' n) (ψ n k) - (e n : ℂ) • ψ n k‖ ≤ δ n)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hloc : ∀ S₀, ∀ᶠ n in atTop, ∀ X ∈ (configNet 𝔼 κ).region S₀, ∀ k, X (ψ n k) ∈ F n) :
    IsApproximateGroundState
      (fun t X ↦ h.limit.isDecayingPotential.starDynamics (fun _ _ ↦ 0) t X)
      fun n ↦ meanState (ψ n) where
  isState n := isState_meanState (hψ n)
  norm_le n := norm_meanState_le (hψ n)
  invariant t X := by
    have hHs : ∀ n, IsSelfAdjoint (Potential.totalOn (Λ n) (Φ' n)) := fun n ↦
      Potential.isSelfAdjoint_totalOn (h.finite n).star_eq (Λ n)
    set T := (h.limit.isDecayingPotential.starDynamics (fun _ _ ↦ 0) t X).val with hT
    have h1 := ((h.tendsto_flow_totalOn t X).const_sub T).norm
    rw [sub_self, norm_zero] at h1
    have h2 := h1.add ((hδ.const_mul |t|).const_mul (2 * ‖X.val‖))
    rw [mul_zero, mul_zero, add_zero] at h2
    refine squeeze_zero_norm (fun n ↦ ?_) h2
    rw [meanState_apply, meanState_apply, ← mul_sub, ← Finset.sum_sub_distrib]
    refine norm_mean_le fun k ↦ ?_
    exact UnitaryFlow.norm_inner_evolution_sub_le (hHs n) (hψ n k) (hres n k) T X.val t
  integral X f hf hf0 := by
    set τ := fun t ↦ h.limit.isDecayingPotential.starDynamics (fun _ _ ↦ 0) t with hτ
    have hτn : ∀ t X, ‖τ t X‖ = ‖X‖ := fun t X ↦
      h.limit.isDecayingPotential.norm_dynamics (fun _ _ ↦ 0) t ⟨X.val, X.property⟩
    have hint : ∀ n Z, Integrable fun t ↦ f t * meanState (ψ n) (star Z * τ t Z) := fun n Z ↦
      hf.mul_bdd (c := ‖Z‖ * ‖Z‖) ((meanState (ψ n)).continuous.comp
        (continuous_const.mul (h.limit.continuous_starDynamics Z))).aestronglyMeasurable
        (.of_forall fun t ↦ by
          refine ((meanState (ψ n)).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
            (norm_meanState_le (hψ n))).trans ((norm_mul_le _ _).trans ?_))
          rw [norm_star, hτn])
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    set N := ∫ t, ‖f t‖ with hN
    have hN0 : 0 ≤ N := integral_nonneg fun t ↦ norm_nonneg _
    obtain ⟨S₀, Y, hY, hXY⟩ := exists_local_near X
      (ε := min 1 (ε / (2 * (N * (2 * ‖X‖ + 1) + 1)))) (lt_min one_pos (by positivity))
    have hXY1 : ‖X - Y‖ ≤ 1 := hXY.le.trans (min_le_left _ _)
    have hXY2 := (lt_div_iff₀ (by positivity)).1 (hXY.trans_le (min_le_right _ _))
    have hYn : ‖Y‖ ≤ ‖X‖ + 1 := by
      have h4 := norm_sub_norm_le Y X
      rw [norm_sub_rev] at h4
      linarith
    filter_upwards [Metric.tendsto_nhds.1 (h.tendsto_integral_meanState hψ hF hlow hres hδ hloc hf
      hf0 hY) (ε / 2) (half_pos hε)] with n hn
    have h4 : ∀ t, ‖f t * meanState (ψ n) (star X * τ t X) -
        f t * meanState (ψ n) (star Y * τ t Y)‖ ≤ ‖f t‖ * (‖X - Y‖ * (2 * ‖X‖ + 1)) := fun t ↦ by
      rw [← mul_sub, norm_mul, ← map_sub]
      refine mul_le_mul_of_nonneg_left (((meanState (ψ n)).le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (norm_meanState_le (hψ n))).trans ?_))
          (norm_nonneg _)
      have h5 : star X * τ t X - star Y * τ t Y =
          star (X - Y) * τ t X + star Y * τ t (X - Y) := by
        rw [star_sub, map_sub]
        noncomm_ring
      rw [h5]
      refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
      rw [norm_star, norm_star, hτn, hτn]
      nlinarith [norm_nonneg X, norm_nonneg Y, norm_nonneg (X - Y)]
    have h5 := norm_integral_le_of_norm_le (hf.norm.mul_const (‖X - Y‖ * (2 * ‖X‖ + 1)))
      (.of_forall h4)
    rw [integral_sub (hint n X) (hint n Y), integral_mul_const] at h5
    rw [dist_zero_right] at hn ⊢
    have h7 : ‖X - Y‖ * (2 * (N * (2 * ‖X‖ + 1) + 1)) =
        2 * (N * (‖X - Y‖ * (2 * ‖X‖ + 1))) + 2 * ‖X - Y‖ := by ring
    have h8 : N * (‖X - Y‖ * (2 * ‖X‖ + 1)) ≤ ε / 2 := by linarith [norm_nonneg (X - Y)]
    exact ((norm_le_norm_add_norm_sub' _ _).trans_lt
      (add_lt_add_of_lt_of_le hn (h5.trans h8))).trans_eq (add_halves ε)

end ConvergesTermwise

end ManyBody

end
